/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.MeanInequalities.Expect
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Dual pairings of Rademacher sums

Averaging matching signs recovers the sum of the coordinate pairings. Hölder's inequality
therefore bounds this pairing by the conjugate Rademacher moments. At exponent one, a uniform
bound on the dual signed sums replaces the conjugate moment. These estimates apply to finite
adjoint projection sums without assuming reflexivity.

In particular the diagonal pairing of two finite families is bounded by the product of their
Rademacher second moments. For the corresponding type and cotype inequalities, see
`TauCeti.Analysis.Normed.Module.RademacherSum.Dual.Cotype`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 4.1, pp. 277–280, and §4.3, the dual type argument for finite
  cotype.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The diagonal dual pairing is bounded by the average product of the signed-sum norms. -/
theorem norm_sum_apply_le_expect_norm_mul (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ ≤
      𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ * ‖∑ i, ε i • x i‖ := by
  have h := sum_bilinear_rademacherCoeff (ContinuousLinearMap.coeLM 𝕜)
    (fun ε : ι → ℤˣ ↦ ∑ i, ε i • f i) x
  have heq : ∑ i, f i (x i) =
      𝔼 ε : ι → ℤˣ, (∑ i, ε i • f i) (∑ i, ε i • x i) := by
    simpa [rademacherCoeff_sum_units_smul, expect_eq_sum_div_card,
      RCLike.real_smul_eq_coe_mul, div_eq_inv_mul] using h
  rw [heq]
  exact (RCLike.norm_expect_le (K := 𝕜)).trans (expect_le_expect fun ε _ ↦
    (∑ i, ε i • f i).le_opNorm _)

/-- The sum of dual pairings is controlled by conjugate Rademacher moments, with constant one. -/
theorem norm_sum_apply_le_rademacherMoment_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ ≤ rademacherMoment q f * rademacherMoment p x := by
  rw [rademacherMoment_def, rademacherMoment_def]
  exact (norm_sum_apply_le_expect_norm_mul f x).trans
    (Real.expect_mul_le_rpow_mul_rpow univ hpq.symm
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))

/-- At exponent one a uniform bound on the dual signed sums replaces the conjugate moment.
On the finite sign cube its least such bound is the maximum of those norms. -/
theorem norm_sum_apply_le_mul_rademacherMoment_one (f : ι → StrongDual 𝕜 E) (x : ι → E)
    {M : ℝ} (hM : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • f i‖ ≤ M) :
    ‖∑ i, f i (x i)‖ ≤ M * rademacherMoment 1 x := by
  rw [rademacherMoment_one, mul_expect]
  exact (norm_sum_apply_le_expect_norm_mul f x).trans (expect_le_expect fun ε _ ↦
    mul_le_mul_of_nonneg_right (hM ε) (norm_nonneg _))

/-- The diagonal dual pairing is bounded by the product of the Rademacher second moments
of the two families. -/
theorem norm_sum_apply_le_rademacherSecondMoment_mul
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ ≤ rademacherSecondMoment f * rademacherSecondMoment x := by
  refine (norm_sum_apply_le_expect_norm_mul f x).trans ?_
  have hcs := expect_mul_sq_le_sq_mul_sq univ
    (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • f i‖) (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • x i‖)
  have hf := rademacherSecondMoment_nonneg f
  have hx := rademacherSecondMoment_nonneg x
  rw [← rademacherSecondMoment_sq f, ← rademacherSecondMoment_sq x] at hcs
  exact le_of_sq_le_sq (by simpa only [mul_pow] using hcs) (mul_nonneg hf hx)

end TauCeti
