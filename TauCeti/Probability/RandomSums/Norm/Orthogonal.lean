/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Second moments of random sums by orthogonality

Independent coefficients with a common centered law `ν` of finite second moment are orthogonal
in `L²`. Consequently a random sum in an inner product space has second moment
`‖ξ‖₂² ∑ᵢ ‖xᵢ‖²`, where `‖ξ‖₂ = eLpNorm id 2 ν` is the scalar second moment of the law:
`MeasureTheory.Measure.lawNorm_two_eq` states this as the identity
`lawNorm ν 2 x = ‖ξ‖₂ ‖x‖_ℓ²` of the random norm, and `MeasureTheory.integral_norm_sum_smul_sq`
gives the underlying integral identity. A repeated vector spans a single line, so the
same identity holds for repeated vectors in every normed space
(`MeasureTheory.Measure.lawNorm_two_const`).

The coefficient field is `ℝ` or `ℂ`, the law is any centered probability measure with finite
second moment, and no completeness of the target is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 21–22, and §7.1, pp. 54–55.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜]
  {ι : Type*} [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- Distinct independent coordinates of a centered law are orthogonal. -/
private theorem integral_conj_mul_eval_of_ne (h0 : ∫ z, z ∂ν = 0) {i j : ι} (hij : i ≠ j) :
    ∫ z : ι → 𝕜, conj (z i) * z j ∂(Measure.pi fun _ ↦ ν) = 0 := by
  have hind : IndepFun (fun z : ι → 𝕜 ↦ conj (z i)) (fun z ↦ z j) (Measure.pi fun _ ↦ ν) :=
    ((iIndepFun_pi (X := fun _ : ι ↦ (id : 𝕜 → 𝕜)) fun _ ↦ aemeasurable_id).indepFun
      hij).comp RCLike.continuous_conj.measurable measurable_id
  rw [hind.integral_fun_mul_eq_mul_integral
    (RCLike.continuous_conj.comp (continuous_apply i)).aestronglyMeasurable
    (continuous_apply j).aestronglyMeasurable, integral_conj, integral_eval, h0, map_zero,
    zero_mul]

/-- **Orthogonality of random sums.** For independent coefficients of a centered law with finite
second moment, the second moment of a random sum in an inner product space is the scalar second
moment times the sum of the squared norms of the vectors. -/
theorem integral_norm_sum_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : ι → H) :
    ∫ z, ‖∑ i, z i • x i‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
      (∫ z, ‖z‖ ^ 2 ∂ν) * ∑ i, ‖x i‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have hinner (z : ι → 𝕜) (i j : ι) : ⟪z i • x i, z j • x j⟫_ℝ =
      RCLike.re (conj (z i) * z j * ⟪x i, x j⟫_𝕜) := by
    rw [real_inner_eq_re_inner 𝕜, inner_smul_left, inner_smul_right, mul_assoc]
  have hint (i j : ι) : Integrable (fun z : ι → 𝕜 ↦ conj (z i) * z j * ⟪x i, x j⟫_𝕜)
      (Measure.pi fun _ ↦ ν) := by
    have hmem (k : ι) : MemLp (fun z : ι → 𝕜 ↦ z k) 2 (Measure.pi fun _ ↦ ν) :=
      hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) k)
    exact ((hmem i).star.integrable_mul (hmem j)).mul_const _
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (fun i _ j _ ↦ by simpa only [hinner] using (hint i j).re), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [norm_smul, mul_pow, integral_mul_const]
    exact congrArg (· * ‖x i‖ ^ 2)
      (integral_comp_eval (continuous_norm.pow 2).aestronglyMeasurable)
  · intro i _ j _ hij
    simp_rw [hinner]
    rw [integral_re (hint i j), integral_mul_const, integral_conj_mul_eval_of_ne h0 hij,
      zero_mul, map_zero]

namespace Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Orthogonality of random sums**, in random-norm form. For a centered coefficient law with
finite second moment, the random norm at moment two of a tuple in an inner product space is the
scalar second moment times the Euclidean norm of the tuple. -/
theorem lawNorm_two_eq (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : ι → H) :
    lawNorm ν 2 x = eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  rw [lawNorm_def, (hν.sum_smul_pi x).eLpNorm_two_eq_ofReal_sqrt_integral,
    hν.eLpNorm_two_eq_ofReal_sqrt_integral, integral_norm_sum_smul_sq hν h0, PiLp.norm_eq_of_L2,
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rfl

/-- A repeated vector in any normed space has random norm at moment two equal to the scalar
second moment times the Euclidean norm of the repeated tuple. -/
theorem lawNorm_two_const {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (x : E) :
    lawNorm ν 2 (fun _ : ι ↦ x) =
      eLpNorm id 2 ν * ENNReal.ofReal ‖WithLp.toLp 2 (fun _ : ι ↦ x)‖ := by
  have hsum : (fun z : ι → 𝕜 ↦ ∑ i, z i • x) = fun z ↦ (∑ i, z i • (1 : 𝕜)) • x := by
    simp [Finset.sum_smul]
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • (1 : 𝕜))
      (Measure.pi fun _ : ι ↦ ν) :=
    (hν.sum_smul_pi fun _ ↦ (1 : 𝕜)).aestronglyMeasurable
  rw [lawNorm_def, hsum, hm.eLpNorm_smul_const, ← lawNorm_def, lawNorm_two_eq hν h0, mul_assoc,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 2
  have h1 := PiLp.norm_toLp_const (ι := ι) (p := 2) ENNReal.ofNat_ne_top (1 : 𝕜)
  have hx := PiLp.norm_toLp_const (ι := ι) (p := 2) ENNReal.ofNat_ne_top x
  rw [norm_one, mul_one, ← Function.const_def] at h1
  rw [← Function.const_def] at hx
  rw [h1, hx]

end Measure

end MeasureTheory
