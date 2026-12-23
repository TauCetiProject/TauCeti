/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.End.Fitting.Recurrence

/-!
# The logarithmic Frobenius recursion at a resonant exponent

Let `A₀, A₁, …` be endomorphisms of a finite-dimensional vector space `V`. Substituting
`f = z ^ a ∑ₙ ∑ⱼ (log z) ^ j / j! • zⁿ pₙⱼ` into `z f' = (∑ₙ zⁿ Aₙ) f` gives the recursion

`n pₙⱼ = ∑_{i ≤ n} A_{n-i} pᵢⱼ - a pₙⱼ - p_{n,j+1}`.

At fixed `n` this reads `p_{n,j+1} = (A₀ - (a + n)) pₙⱼ + rⱼ`, with `r` determined by the earlier
rows. If `a + n` is not an eigenvalue of `A₀`, the row `pₙ` is no longer than `r`. If `a + n` is an
eigenvalue (a *resonance*), the row still has finite length, by Fitting's lemma, but may be longer.
Since there are finitely many resonances, one bound on the length serves for all rows.

No condition is imposed on the eigenvalues of `A₀`, and `A₀` need not be diagonalizable.

## Main results

* `TauCeti.exists_logFrobenius_recursion`: every generalized eigenvector `x` of `A₀` for `a` is the
  leading coefficient `p₀₀` of a solution of the recursion with uniformly bounded log degree.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, 1955, Ch. 4,
  §§1–4.
* Adapted from Kim Morrison's unpublished Lean project `fusion-implies-pivotal`, where it was
  proved for a system on the unit disc.
-/

public section

open Filter Finset Module

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- One row of the recursion, given all the earlier rows. -/
private theorem exists_row (A : ℕ → End K V) {a : K} {x : V}
    (hx : x ∈ (A 0).maxGenEigenspace a) (n : ℕ)
    (p : ∀ m < n, {q : ℕ → V // ∀ᶠ j in atTop, q j = 0}) :
    ∃ q : {q : ℕ → V // ∀ᶠ j in atTop, q j = 0}, (n = 0 → q.val 0 = x) ∧
      ∀ j, q.val (j + 1) = (A 0 - (a + n) • (1 : End K V)) (q.val j) +
        ∑ i : Fin n, A (n - i) ((p i i.isLt).val j) := by
  rcases n with _ | n
  · obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
    refine ⟨⟨fun j ↦ ((A 0 - a • (1 : End K V)) ^ j) x,
      eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩⟩, by simp, fun j ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      beta_reduce
      rw [pow_add, mul_apply_eq_comp, hk, map_zero]
    · simp [pow_succ']
  · obtain ⟨q, hq, h⟩ :=
      (A 0 - (a + (n + 1 : ℕ)) • (1 : End K V)).exists_eventually_eq_zero_forall_succ_eq
      (r := fun j ↦ ∑ i : Fin (n + 1), A (n + 1 - i) ((p i i.isLt).val j)) (by
        filter_upwards [eventually_all.mpr fun i : Fin (n + 1) ↦ (p i i.isLt).property] with j hj
        simp [hj])
    exact ⟨⟨q, hq⟩, by simp, h⟩

/-- **The logarithmic Frobenius recursion is solvable at every exponent.** Let `x` be a generalized
eigenvector of `A 0` for `a`. Then there are coefficients `p n j`, of log degree `j < k` with `k`
independent of `n`, such that `p 0 0 = x` and

`n • p n j = ∑ i ≤ n, A (n - i) (p i j) - a • p n j - p n (j + 1)`.

These say that `z ^ a ∑ₙ ∑ⱼ (log z) ^ j / j! • zⁿ • p n j` is a formal solution of
`z f' = (∑ₙ zⁿ A n) f`. The eigenvalues of `A 0` may differ by integers, and `A 0` need not be
diagonalizable. -/
theorem exists_logFrobenius_recursion [CharZero K] (A : ℕ → End K V) {a : K} {x : V}
    (hx : x ∈ (A 0).maxGenEigenspace a) :
    ∃ (k : ℕ) (p : ℕ → ℕ → V), p 0 0 = x ∧ (∀ n j, k ≤ j → p n j = 0) ∧
      ∀ n j : ℕ, (n : K) • p n j =
        ∑ i ∈ range (n + 1), A (n - i) (p i j) - a • p n j - p n (j + 1) := by
  choose F hF₀ hF using fun n p ↦ exists_row A hx n p
  let P (n : ℕ) : {q : ℕ → V // ∀ᶠ j in atTop, q j = 0} := Nat.strongRecOn n F
  have hP (n : ℕ) : P n = F n fun m _ ↦ P m := Nat.strongRecOn_eq F n
  have hstep (n j : ℕ) : (P n).val (j + 1) = (A 0 - (a + n) • (1 : End K V)) ((P n).val j) +
      ∑ i ∈ range n, A (n - i) ((P i).val j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ A (n - i) ((P i).val j)), hP n]
    exact hF n _ j
  -- Past the last resonance the rows do not get longer.
  have hinj : Function.Injective fun n : ℕ ↦ a + (n : K) :=
    (add_right_injective a).comp Nat.cast_injective
  obtain ⟨m, hm⟩ := eventually_atTop.mp (by
    rw [← Nat.cofinite_eq_atTop]
    exact (A 0).eventually_cofinite_injective_sub_smul_one hinj)
  choose N hN using fun n ↦ eventually_atTop.mp (P n).property
  have hk (n j : ℕ) (hj : (range m).sup N ≤ j) : (P n).val j = 0 := by
    induction n using Nat.strong_induction_on generalizing j with
    | ind n ih =>
      rcases lt_or_ge n m with hn | hn
      · exact hN n j ((Finset.le_sup (mem_range.mpr hn)).trans hj)
      · refine End.eq_zero_of_injective_of_forall_succ_eq (hm n hn) (k := (range m).sup N)
          (fun i hi ↦ sum_eq_zero fun l hl ↦ ?_) (hstep n) (P n).property hj
        rw [ih l (mem_range.mp hl) i hi, map_zero]
  refine ⟨(range m).sup N, fun n ↦ (P n).val, ?_, hk, fun n j ↦ ?_⟩
  · simpa only [hP 0] using hF₀ 0 _ rfl
  · beta_reduce
    rw [hstep, sum_range_succ]
    simp [add_smul]
    abel

end TauCeti
