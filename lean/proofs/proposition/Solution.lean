import Target
import Mathlib

open Finset

theorem prefix_stable (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed (n+1) i = subsetPrefix seed n i := by
  rw [subsetPrefix]
  simp [show i ≠ n+1 by omega]

theorem prefix_eq_of_le (seed n i : ℕ) (hi : i ≤ n) :
    subsetPrefix seed n i = subsetPrefix seed i i := by
  induction n with
  | zero =>
    have h0 : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i = n+1
    · subst i; rfl
    · have : i ≤ n := by omega
      rw [prefix_stable _ _ _ this, ih this]

theorem shentu_recurrence (n : ℕ) (hn : 3 < n) :
    shentu n = ((Finset.range (n-1)).powerset.filter
      (fun s => (∑ j ∈ s, shentu (j+1)) = n)).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : shentu (m+1) =
      ((Finset.range m).powerset.filter (fun s => (∑ j ∈ s, subsetPrefix 3 m (j+1)) = m+1)).card := by
    change subsetPrefix 3 (m+1) (m+1) = _
    rw [subsetPrefix]
    simp only [ite_true, show ¬m+1 ≤ 3 by omega, ite_false]
  rw [he, show m.succ-1=m by omega]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    change ∑ j ∈ s, shentu (j+1) = m+1
    rw [← h.2]
    apply Finset.sum_congr rfl
    intro j hj
    symm
    exact prefix_eq_of_le 3 m (j+1) (by have := mem_range.mp (h.1 hj); omega)
  · intro h
    refine ⟨h.1, ?_⟩
    have ht : ∑ j ∈ s, shentu (j+1) = m+1 := h.2
    rw [← ht]
    apply Finset.sum_congr rfl
    intro j hj
    exact prefix_eq_of_le 3 m (j+1) (by have := mem_range.mp (h.1 hj); omega)

def subsetsWithSum (a : ℕ → ℕ) (n t : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powerset.filter (fun s => (∑ j ∈ s, a (j+1)) = t))

theorem shentu_eq_subsets (n : ℕ) (hn : 3 < n) :
    shentu n = (subsetsWithSum shentu (n-1) n).card :=
  shentu_recurrence n hn

theorem mem_subsetsWithSum {a : ℕ → ℕ} {n t : ℕ} {s : Finset ℕ} :
    s ∈ subsetsWithSum a n t ↔ s ⊆ Finset.range n ∧ ∑ j ∈ s, a (j+1) = t := by
  simp [subsetsWithSum]

theorem count_split (a : ℕ → ℕ) (n t : ℕ) :
    (subsetsWithSum a (n+1) t).card =
      (subsetsWithSum a n t).card +
        if a (n+1) ≤ t then
          (subsetsWithSum a n (t-a (n+1))).card else 0 := by
  classical
  let first := subsetsWithSum a n t
  let second := if a (n+1) ≤ t then
      (subsetsWithSum a n (t-a (n+1))).image (insert n) else ∅
  have hsplit : subsetsWithSum a (n+1) t = first ∪ second := by
    ext s
    rw [mem_subsetsWithSum]
    by_cases h : a (n+1) ≤ t
    · simp only [mem_union, second, ite_eq_left h, first, mem_subsetsWithSum, mem_image]
      constructor
      · intro hs
        by_cases hn : n ∈ s
        · right
          refine ⟨s.erase n, ⟨?_,?_⟩, insert_erase hn⟩
          · intro j hj
            have hjn := (mem_erase.mp hj).1
            have hlt := mem_range.mp (hs.1 (mem_of_mem_erase hj))
            exact mem_range.mpr (by omega)
          · have hsum := Finset.sum_erase_add (f := fun j => a (j+1)) s hn
            rw [hs.2] at hsum
            omega
        · left
          refine ⟨?_,hs.2⟩
          intro j hj
          have hlt := mem_range.mp (hs.1 hj)
          have hne : j ≠ n := fun he => hn (he ▸ hj)
          exact mem_range.mpr (by omega)
      · rintro (⟨hs,ht⟩|⟨s',⟨hs',ht⟩,rfl⟩)
        · exact ⟨hs.trans (range_mono (by omega)),ht⟩
        · have hn : n ∉ s' := fun hh => (by simpa using hs' hh)
          refine ⟨?_,?_⟩
          · intro j hj
            rcases mem_insert.mp hj with rfl|hj
            · simp
            · exact range_mono (by omega) (hs' hj)
          · rw [sum_insert hn,ht]
            omega
    · simp only [second, ite_eq_right h, union_empty, first, mem_subsetsWithSum]
      constructor
      · intro hs
        refine ⟨?_,hs.2⟩
        intro j hj
        have hlt := mem_range.mp (hs.1 hj)
        have jne : j ≠ n := by
          intro he
          have hab := single_le_sum (f := fun j => a (j+1)) (fun _ _ => Nat.zero_le _) (he ▸ hj)
          rw [hs.2] at hab
          exact h hab
        exact mem_range.mpr (by omega)
      · exact fun hs => ⟨hs.1.trans (range_mono (by omega)),hs.2⟩
  have hdis : Disjoint first second := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hnot : n ∉ s := fun h => by
      have hs' := (mem_subsetsWithSum.mp hs).1 h
      simp at hs'
    by_cases h : a (n+1) ≤ t
    · unfold second at ht
      rw [ite_eq_left h] at ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact hnot (mem_insert_self _ _)
    · simp [second,h] at ht
  have hcard : second.card =
      if a (n+1) ≤ t then (subsetsWithSum a n (t-a (n+1))).card else 0 := by
    by_cases h : a (n+1) ≤ t
    · simp only [second, ite_eq_left h]
      apply Finset.card_image_of_injOn
      intro s hs u hu he
      have hns : n ∉ s := fun hh => by have := (mem_subsetsWithSum.mp hs).1 hh; simp at this
      have hnu : n ∉ u := fun hh => by have := (mem_subsetsWithSum.mp hu).1 hh; simp at this
      have hh := congrArg (fun x => x.erase n) he
      simpa [hns,hnu] using hh
    · simp [second,h]
  rw [hsplit, card_union_of_disjoint hdis, hcard]

-- Four distinct earlier terms above half the index give disjoint families of subsets.
theorem shentu_iterate_bound
    (h : ∀ k : ℕ, 78 ≤ k → 2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8)
    (j r : ℕ) (hj : 78 ≤ j) :
    2 ^ r * shentu (j+r) ^ 8 ≤ 3 ^ r * shentu j ^ 8 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := h (j+r) (by omega)
    calc
      2 ^ (r+1) * shentu (j+(r+1)) ^ 8 =
          2 ^ r * (2 * shentu ((j+r)+1) ^ 8) := by rw [pow_succ, Nat.add_assoc, Nat.mul_assoc]
      _ ≤ 2 ^ r * (3 * shentu (j+r) ^ 8) := Nat.mul_le_mul_left _ hr
      _ = 3 * (2 ^ r * shentu (j+r) ^ 8) := by ring
      _ ≤ 3 * (3 ^ r * shentu j ^ 8) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (r+1) * shentu j ^ 8 := by rw [pow_succ]; ring

theorem shentu_short_bound
    (h : ∀ k : ℕ, 78 ≤ k → 2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8)
    {n j r : ℕ} (hn : 0 < n) (hj : 78 ≤ j)
    (hsmall : 2 * shentu j ≤ n) (hr : r ≤ 4) :
    4 * shentu (j+r) < 3 * n := by
  have hi := shentu_iterate_bound h j r hj
  have h16 : 16 * shentu (j+r) ^ 8 ≤ 81 * shentu j ^ 8 := by
    interval_cases r <;> norm_num at hi ⊢ <;> omega
  have h256 := Nat.pow_le_pow_left hsmall 8
  rw [mul_pow] at h256
  norm_num at h256
  by_contra! hc
  have h6561 := Nat.pow_le_pow_left hc 8
  rw [mul_pow, mul_pow] at h6561
  norm_num at h6561
  have hpos : 0 < n ^ 8 := Nat.pow_pos hn
  omega

theorem shentu_four_families {n j : ℕ} (hn : 32 ≤ n)
    (hind : ∀ m < n, 8 ≤ m → m < shentu m)
    (hj : j + 4 < n)
    (hweights : ∀ i ∈ Icc j (j+3), n < 2 * shentu (i+1) ∧ 4 * shentu (i+1) < 3*n) :
    n < shentu n := by
  classical
  let window := Icc j (j+3)
  let remainder (i : ℕ) := n - shentu (i+1)
  let batch (i : ℕ) := (subsetsWithSum shentu (remainder i-1) (remainder i)).image (insert i)
  have bounds (i) (hi : i ∈ window) :
      8 ≤ remainder i ∧ remainder i < n ∧ remainder i < shentu (i+1) ∧ n < 4 * remainder i := by
    obtain ⟨hl,hu⟩ := hweights i hi
    dsimp [remainder]
    omega
  have no_self (i : ℕ) (hi : i ∈ window) (s : Finset ℕ)
      (hs : s ∈ subsetsWithSum shentu (remainder i-1) (remainder i)) :
      i ∉ s := by
    intro his
    have hsum := single_le_sum (f := fun k => shentu (k+1)) (fun _ _ => Nat.zero_le _) his
    rw [(mem_subsetsWithSum.mp hs).2] at hsum
    exact (not_le_of_gt (bounds i hi).2.2.1) hsum
  have sub : window.biUnion batch ⊆ subsetsWithSum shentu (n-1) n := by
    intro s hs
    obtain ⟨i,hi,hbatch⟩ := mem_biUnion.mp hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hbatch
    rw [mem_subsetsWithSum]
    refine ⟨?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · have hu := (mem_Icc.mp hi).2
        exact mem_range.mpr (by omega)
      · have hkr := mem_range.mp ((mem_subsetsWithSum.mp hu).1 hk)
        have hm := (bounds i hi).2.1
        exact mem_range.mpr (by omega)
    · rw [sum_insert (no_self i hi u hu), (mem_subsetsWithSum.mp hu).2]
      have hwt := (hweights i hi).2
      dsimp [remainder]
      omega
  have pairwise : (↑window : Set ℕ).PairwiseDisjoint batch := by
    intro i hi k hk hne
    apply Finset.disjoint_left.mpr
    intro s hsi hsk
    have him : i ∈ s := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hsi
      exact mem_insert_self _ _
    have hkm : k ∈ s := by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hsk
      exact mem_insert_self _ _
    have hs := (mem_subsetsWithSum.mp
      (sub (mem_biUnion.mpr ⟨i,hi,hsi⟩))).2
    have hsum := sum_le_sum_of_subset (f := fun k => shentu (k+1))
      (show ({i,k} : Finset ℕ) ⊆ s from insert_subset him (singleton_subset_iff.mpr hkm))
    rw [sum_insert (by simpa using hne), sum_singleton, hs] at hsum
    have hwi := (hweights i hi).1
    have hwk := (hweights k hk).1
    omega
  have card_batch (i : ℕ) (hi : i ∈ window) : (batch i).card = shentu (remainder i) := by
    rw [shentu_eq_subsets _ (by have := (bounds i hi).1; omega)]
    apply card_image_of_injOn
    intro s hs t ht he
    have hh := congrArg (fun u => u.erase i) he
    simpa [no_self i hi s hs,no_self i hi t ht] using hh
  have hc := card_le_card sub
  rw [card_biUnion pairwise, ← shentu_eq_subsets _ (by omega : 3 < n)] at hc
  have hsum : ∑ i ∈ window, n < ∑ i ∈ window, 4 * (batch i).card := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨j,mem_Icc.mpr (by omega)⟩
    · intro i hi
      rw [card_batch i hi]
      have hb := bounds i hi
      have hm := hind _ hb.2.1 hb.1
      omega
  rw [sum_const, smul_eq_mul, ← mul_sum,
    show window.card = 4 by change (Icc j (j+3)).card = 4; rw [Nat.card_Icc]; omega] at hsum
  omega

theorem shentu_growth_step
    (h : ∀ k : ℕ, 78 ≤ k → 2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8)
    {n : ℕ} (hn : 80 ≤ n) (h78 : 2 * shentu 78 ≤ n)
    (hind : ∀ m < n, 8 ≤ m → m < shentu m) :
    n < shentu n := by
  let good := (Icc 78 (n-2)).filter (fun i => 2 * shentu i ≤ n)
  have hne : good.Nonempty := ⟨78,mem_filter.mpr ⟨mem_Icc.mpr (by omega),h78⟩⟩
  let j := good.max' hne
  have hj := mem_filter.mp (good.max'_mem hne)
  have hjlo := (mem_Icc.mp hj.1).1
  have hjhi := (mem_Icc.mp hj.1).2
  have hlast : n ≤ shentu (n-1) := by have := hind (n-1) (by omega) (by omega); omega
  have hj4 : j + 4 < n-1 := by
    by_contra! hc
    have hx := shentu_short_bound h (by omega : 0 < n) hjlo hj.2
      (show n-1-j ≤ 4 by omega)
    rw [show j+(n-1-j)=n-1 by omega] at hx
    omega
  apply shentu_four_families (by omega) hind (by omega : j+4<n)
  intro i hi
  obtain ⟨hil,hir⟩ := mem_Icc.mp hi
  have hupper := shentu_short_bound h (by omega : 0 < n) hjlo hj.2
    (show i+1-j ≤ 4 by omega)
  rw [show j+(i+1-j)=i+1 by omega] at hupper
  refine ⟨?_,hupper⟩
  by_contra! hlo
  have hm : i+1 ∈ good := mem_filter.mpr ⟨mem_Icc.mpr (by omega),hlo⟩
  have hle : i+1 ≤ j := good.le_max' _ hm
  omega

-- Each table stores the coefficients of the product of the earlier subset factors.
def shentuStep (weight : ℕ) (table : List ℕ) : List ℕ :=
  List.zipWith (· + ·) table (List.replicate weight 0 ++ table)

def shentuTable (limit : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate limit 0
  | n+1 =>
    let table := shentuTable limit n
    let weight := if n+1 ≤ 3 then n+1 else table.getD (n+1) 0
    shentuStep weight table

def shentuFast (limit n : ℕ) : ℕ :=
  if n ≤ 3 then n else (shentuTable limit (n-1)).getD n 0

theorem shentuStep_length (weight : ℕ) (table : List ℕ) :
    (shentuStep weight table).length = table.length := by
  simp [shentuStep]

theorem shentuTable_length (limit n : ℕ) :
    (shentuTable limit n).length = limit+1 := by
  induction n with
  | zero => simp [shentuTable]
  | succ n ih => rw [shentuTable, shentuStep_length, ih]

theorem shentuStep_getD {weight i : ℕ} {table : List ℕ} (hi : i < table.length) :
    (shentuStep weight table).getD i 0 =
      table.getD i 0 + if weight ≤ i then table.getD (i-weight) 0 else 0 := by
  simp only [shentuStep, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_append, List.length_replicate]
  by_cases h : i < weight
  · rw [ite_eq_left h, List.getElem?_replicate, ite_eq_left h, List.getElem?_eq_getElem hi,
      ite_eq_right (show ¬ weight ≤ i by omega)]
    rfl
  · rw [ite_eq_right h, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i-weight < table.length by omega),
      ite_eq_left (show weight ≤ i by omega)]
    rfl

theorem shentu_seed {n : ℕ} (hn : n ≤ 3) : shentu n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold shentu
    rw [subsetPrefix]
    simp [show n+1 ≤ 3 by omega]

theorem shentuTable_spec {limit n : ℕ} (hn : n ≤ limit) {i : ℕ} (hi : i ≤ limit) :
    (shentuTable limit n).getD i 0 = (subsetsWithSum shentu n i).card := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [shentuTable, subsetsWithSum, Finset.filter_singleton]
    | succ i =>
      have hik : i < limit := by omega
      simp [shentuTable, subsetsWithSum, List.getD_eq_getElem?_getD, Finset.filter_singleton, hik]
  | succ n ih =>
    rw [shentuTable, shentuStep_getD (by rw [shentuTable_length]; omega), count_split]
    have hnl : n ≤ limit := by omega
    have hweight : (if n+1 ≤ 3 then n+1 else (shentuTable limit n).getD (n+1) 0) =
        shentu (n+1) := by
      split_ifs with h
      · exact (shentu_seed h).symm
      · rw [ih hnl hn, shentu_eq_subsets _ (by omega)]
        rfl
    rw [hweight, ih hnl hi]
    split_ifs
    · rw [ih hnl (by omega)]
    · rfl

theorem shentuFast_spec {limit n : ℕ} (hn : n ≤ limit) : shentuFast limit n = shentu n := by
  unfold shentuFast
  split_ifs with h
  · exact (shentu_seed h).symm
  · rw [shentuTable_spec (by omega) hn, shentu_eq_subsets _ (by omega)]

def shentuKnown (i : ℕ) : ℕ :=
  ([0,1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27,33,36,42,46,49,56,61,66,72,
        78,86,96,106,114,123,132,143,157,170,184,198,211,229,244,259,277,293,
        317,342,362,387,407,431,464,489,521,554,583,621,657,688,728,768,
        809,859,908,954,1006,1054,1104,1166,1224,1288,1355,1416,1490,1564,
        1631,1713,1786,1872,1972,2058,2155,2251] : List ℕ).getD i 0

theorem shentu_prefix_certificate :
    ∀ i : Fin 82, shentuFast 81 i = shentuKnown i := by
  decide

theorem shentu_eq_known {i : ℕ} (hi : i ≤ 81) : shentu i = shentuKnown i := by
  rw [← shentuFast_spec hi]
  exact shentu_prefix_certificate ⟨i, by omega⟩

theorem shentu_small_growth : ∀ i : Fin 75, 8 ≤ i.val → i.val < shentu i.val := by
  have hcheck : ∀ i : Fin 75, 8 ≤ i.val → i.val < shentuKnown i.val := by decide
  intro i hi
  rw [shentu_eq_known (by have := i.isLt; omega)]
  exact hcheck i hi

-- Each row supplies four consecutive usable weights throughout its interval.
structure ShentuInterval where
  lo : ℕ
  hi : ℕ
  first : ℕ

def shentuIntervals : List ShentuInterval :=
  [⟨75,83,18⟩, ⟨84,91,19⟩, ⟨92,97,20⟩, ⟨98,111,21⟩, ⟨112,121,22⟩,
   ⟨122,131,23⟩, ⟨132,143,24⟩, ⟨144,155,25⟩, ⟨156,171,26⟩, ⟨172,191,27⟩,
   ⟨192,227,29⟩, ⟨228,263,31⟩, ⟨264,285,32⟩, ⟨286,339,34⟩, ⟨340,395,36⟩,
   ⟨396,487,39⟩, ⟨488,585,42⟩, ⟨586,723,45⟩, ⟨724,861,48⟩, ⟨862,1041,51⟩,
   ⟨1042,1313,55⟩, ⟨1314,1617,59⟩, ⟨1618,2011,63⟩, ⟨2012,2575,68⟩,
   ⟨2576,3261,73⟩, ⟨3262,3943,77⟩]

def shentuChain (upper : ℕ) : ℕ → List ShentuInterval → Bool
  | lower, [] => decide (upper < lower)
  | lower, row :: rest => decide (row.lo ≤ lower) && shentuChain upper (row.hi+1) rest

theorem shentu_chain_cover {upper lower n : ℕ} {rows : List ShentuInterval}
    (h : shentuChain upper lower rows = true) (hl : lower ≤ n) (hu : n ≤ upper) :
    ∃ row ∈ rows, row.lo ≤ n ∧ n ≤ row.hi := by
  induction rows generalizing lower with
  | nil =>
    have hgap : upper < lower := of_decide_eq_true h
    omega
  | cons row rest ih =>
    have hc := Bool.and_eq_true_iff.mp h
    by_cases hrow : n ≤ row.hi
    · have hlo : row.lo ≤ lower := of_decide_eq_true hc.1
      exact ⟨row,List.mem_cons_self,le_trans hlo hl,hrow⟩
    · obtain ⟨r,hr,hlo,hhi⟩ := ih hc.2 (by omega)
      exact ⟨r,List.mem_cons_of_mem _ hr,hlo,hhi⟩

def ShentuInterval.valid (row : ShentuInterval) : Bool :=
  decide (row.first+4 ≤ 81 ∧ row.first+4 < row.lo ∧
    ∀ d : Fin 4, row.hi < 2 * shentuKnown (row.first+d.val+1) ∧
      4 * shentuKnown (row.first+d.val+1) < 3 * row.lo)

theorem shentu_middle_step {n : ℕ} (hlo : 75 ≤ n) (hhi : n ≤ 3943)
    (hind : ∀ m < n, 8 ≤ m → m < shentu m) : n < shentu n := by
  have hchain : shentuChain 3943 75 shentuIntervals = true := by decide
  have hrows : shentuIntervals.all ShentuInterval.valid = true := by decide
  obtain ⟨row,hr,hl,hu⟩ := shentu_chain_cover hchain hlo hhi
  have hb := List.all_eq_true.mp hrows row hr
  have hv := of_decide_eq_true (show decide _ = true from hb)
  obtain ⟨hindex,hindex',hwindow⟩ := hv
  refine shentu_four_families (by omega) hind (show row.first+4<n by omega) ?_
  intro i hi
  obtain ⟨hil,hir⟩ := mem_Icc.mp hi
  let d : Fin 4 := ⟨i-row.first,by omega⟩
  have heq : row.first+d.val+1=i+1 := by dsimp [d]; omega
  have hpair := hwindow d
  rw [heq] at hpair
  rw [shentu_eq_known (by omega)]
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro h n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 75
    · exact shentu_small_growth ⟨n,hsmall⟩ hn
    · by_cases hmid : n ≤ 3943
      · exact shentu_middle_step (by omega) hmid ih
      · have h78 : shentu 78 = 1972 := by
          rw [shentu_eq_known (by omega)]
          decide
        exact shentu_growth_step h (by omega) (by omega) ih
