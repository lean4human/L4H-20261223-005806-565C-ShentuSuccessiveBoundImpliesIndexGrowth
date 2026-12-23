import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def subsetPrefix (seed : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun n old i =>
    if i = n + 1 then
      if n + 1 ≤ seed then n + 1
      else ((Finset.range n).powerset.filter
        (fun s => (∑ j ∈ s, old (j + 1)) = n + 1)).card
    else old i)

def shentu (n : ℕ) : ℕ := subsetPrefix 3 n n

def wishpool_target_prop : Prop :=
  (∀ k : ℕ, 78 ≤ k → 2 * shentu (k + 1) ^ 8 ≤ 3 * shentu k ^ 8) →
    ∀ n : ℕ, 8 ≤ n → n < shentu n
