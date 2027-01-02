/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Statistics.Samples.EmpiricalMean

/-!
# Permutation sampling of the Shapley value

A sample of `m` orders of the players is a map `s : Fin m → ι ≃ Fin (Fintype.card ι)`. The
permutation-sampling estimator of the Shapley value of a player `i` is the mean of the marginal
contributions `marginalVector v (s k) i` of `i` over the `m` orders of the sample. For `m ≥ 1`,
the mean of the estimator over all samples of `m` orders is the Shapley value: the estimator is
unbiased.

## Main definitions

* `TauCeti.permutationEstimator v s i`: the permutation-sampling estimator.

## Main statements

* `TauCeti.sum_permutationEstimator`: for `0 < m`, the sum of the estimator over all samples of
  `m` orders is `(Fintype.card ι)! ^ m * shapleyValue v i`.
* `TauCeti.sum_permutationEstimator_div`: for `0 < m`, the sum of the estimator over all samples
  of `m` orders, divided by the number `(Fintype.card ι)! ^ m` of samples, is `shapleyValue v i`.

## References

* E. Štrumbelj and I. Kononenko, *An efficient explanation of individual classifications using
  game theory*, J. Mach. Learn. Res. **11** (2010), 1-18.
-/

public noncomputable section

open Finset
open scoped Nat

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutation-sampling estimator of the Shapley value: the mean, over a sample `s` of `m`
orders, of the marginal contributions of the player `i`, as a `TauCeti.empiricalMean`. For `m = 0`
it is `0`. -/
def permutationEstimator (v : Finset ι → ℝ) {m : ℕ} (s : Fin m → ι ≃ Fin (Fintype.card ι))
    (i : ι) : ℝ :=
  empiricalMean (fun σ ↦ marginalVector v σ i) s

/-- The defining formula of the permutation-sampling estimator. -/
theorem permutationEstimator_def (v : Finset ι → ℝ) {m : ℕ}
    (s : Fin m → ι ≃ Fin (Fintype.card ι)) (i : ι) :
    permutationEstimator v s i = (∑ k, marginalVector v (s k) i) / m :=
  empiricalMean_def _ s

/-- For the empty sample, the estimator is `0`. -/
@[simp]
theorem permutationEstimator_fin_zero (v : Finset ι → ℝ) (s : Fin 0 → ι ≃ Fin (Fintype.card ι))
    (i : ι) : permutationEstimator v s i = 0 :=
  empiricalMean_fin_zero _ s

/-- For a sample of one order, the estimator is the marginal contribution in that order. -/
@[simp]
theorem permutationEstimator_fin_one (v : Finset ι → ℝ) (s : Fin 1 → ι ≃ Fin (Fintype.card ι))
    (i : ι) : permutationEstimator v s i = marginalVector v (s 0) i := by
  rw [permutationEstimator_def, Fin.sum_univ_one, Nat.cast_one, div_one]

/-- The estimator of the zero worth function is zero. -/
@[simp]
theorem permutationEstimator_zero {m : ℕ} (s : Fin m → ι ≃ Fin (Fintype.card ι)) :
    permutationEstimator (0 : Finset ι → ℝ) s = 0 := by
  ext i
  simp only [permutationEstimator_def, marginalVector_zero, Pi.zero_apply, sum_const_zero,
    zero_div]

/-- The estimator preserves addition of worth functions. -/
@[simp]
theorem permutationEstimator_add (v w : Finset ι → ℝ) {m : ℕ}
    (s : Fin m → ι ≃ Fin (Fintype.card ι)) :
    permutationEstimator (v + w) s = permutationEstimator v s + permutationEstimator w s := by
  ext i
  simp only [permutationEstimator_def, marginalVector_add, Pi.add_apply, sum_add_distrib, add_div]

/-- The estimator preserves scalar multiplication of worth functions. -/
@[simp]
theorem permutationEstimator_smul (c : ℝ) (v : Finset ι → ℝ) {m : ℕ}
    (s : Fin m → ι ≃ Fin (Fintype.card ι)) :
    permutationEstimator (c • v) s = c • permutationEstimator v s := by
  ext i
  simp only [permutationEstimator_def, marginalVector_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_sum, mul_div_assoc]

/-- The estimator preserves negation of worth functions. -/
@[simp]
theorem permutationEstimator_neg (v : Finset ι → ℝ) {m : ℕ}
    (s : Fin m → ι ≃ Fin (Fintype.card ι)) :
    permutationEstimator (-v) s = -permutationEstimator v s := by
  simpa only [neg_one_smul] using permutationEstimator_smul (-1) v s

/-- For `0 < m`, the sum of the permutation-sampling estimator over all
`(Fintype.card ι)! ^ m` samples of `m` orders is `(Fintype.card ι)! ^ m` times the Shapley
value. -/
theorem sum_permutationEstimator (v : Finset ι → ℝ) {m : ℕ} (hm : 0 < m) (i : ι) :
    ∑ s : Fin m → ι ≃ Fin (Fintype.card ι), permutationEstimator v s i =
      ((Fintype.card ι)! : ℝ) ^ m * shapleyValue v i := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hcard : Fintype.card (ι ≃ Fin (Fintype.card ι)) = (Fintype.card ι)! :=
    Fintype.card_equiv (Fintype.equivFin ι)
  -- Each coordinate of a sample runs over every order, `(Fintype.card ι)! ^ n` times.
  have hcoord (k : Fin (n + 1)) :
      ∑ s : Fin (n + 1) → ι ≃ Fin (Fintype.card ι), marginalVector v (s k) i =
        ((Fintype.card ι)! : ℝ) ^ n * ∑ σ, marginalVector v σ i := by
    rw [← Fintype.piFinset_univ,
      Fintype.sum_piFinset_apply (fun σ ↦ marginalVector v σ i) univ k, card_univ, hcard,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  simp_rw [permutationEstimator_def]
  rw [← sum_div, sum_comm, sum_congr rfl fun k _ ↦ hcoord k, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, shapleyValue_eq_sum_marginalVector]
  field_simp
  ring

/-- The permutation-sampling estimator is unbiased: for `0 < m`, its mean over all
`(Fintype.card ι)! ^ m` samples of `m` orders is the Shapley value. -/
theorem sum_permutationEstimator_div (v : Finset ι → ℝ) {m : ℕ} (hm : 0 < m) (i : ι) :
    (∑ s : Fin m → ι ≃ Fin (Fintype.card ι), permutationEstimator v s i) /
        ((Fintype.card ι)! : ℝ) ^ m =
      shapleyValue v i := by
  rw [sum_permutationEstimator v hm, mul_div_cancel_left₀ _ (by positivity)]

end TauCeti
