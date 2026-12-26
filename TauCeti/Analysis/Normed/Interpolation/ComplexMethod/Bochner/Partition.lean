/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Basic

/-!
# Finite partitions in complex interpolation of Bochner spaces

Spreading coordinates over disjoint measurable cells of positive finite measure embeds
`[ℓ^{p₀}(X₀), ℓ^{p₁}(X₁)]_θ` isometrically into `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ`. The coordinate on
the cell `A i` is scaled by `μ(A i) ^ (-((1 - θ) / p₀ + θ / p₁))`. Weighted cell integration is a
contractive left inverse. Both endpoint exponents may be infinite. When `p₁ = ∞`, the upper
endpoint of the Bochner couple (`TauCeti.CompatibleCouple.bochnerCouple`) consists only of the
classes of `L^∞(X₁)` of σ-finite support (`TauCeti.bochnerUpperEndpoint`). The image of the
embedding, the normalized cell-wise constant elements, is not characterized here.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  §5.1, Theorem 5.1.2.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [CompleteSpace X₀] [CompleteSpace X₁]
  (C : CompatibleCouple ℂ X₀ X₁ V) {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Set α}
  (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
  (hd : Pairwise (Function.onFun Disjoint A)) (hpos : ∀ i, μ (A i) ≠ 0)

include hd hpos in
/-- Weighted cell integration is left inverse to spreading coordinates over disjoint cells of
positive finite measure. -/
@[simp]
theorem bochnerToPiLpComplexMethod_piLpToBochnerComplexMethod
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace θ) :
    C.bochnerToPiLpComplexMethod p₀ p₁ hμA
      (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v) = v := by
  apply ComplexMethodSpace.toSum_injective
  rw [C.toSum_bochnerToPiLpComplexMethod]
  have hv : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
      (ComplexMethodSpace.toSum (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v)) =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp 1 (hA i).nullMeasurableSet (hμA i)
        (((μ.real (A i) ^ (-((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)) : ℝ) : ℂ) •
          C.sumProj p₀ p₁ i (ComplexMethodSpace.toSum v))) := by
    simp only [toSum_piLpToBochnerComplexMethod, map_sum,
      C.sumSpaceEmbed_bochnerIndicator 1]
  rw [← C.sum_sumSingle_sumProj (ComplexMethodSpace.toSum v)]
  refine Finset.sum_congr rfl fun i _ => congrArg (C.sumSingle p₀ p₁ i) ?_
  have hm : 0 < μ.real (A i) := ENNReal.toReal_pos (hpos i) (hμA i)
  rw [C.bochnerSetIntegral_eq_measureReal_smul hA hd _ hv i, ← Complex.coe_smul,
    smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Real.rpow_sub_one hm.ne', div_mul_cancel₀ _ hm.ne', Real.rpow_neg hm.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hm ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹)).ne',
    Complex.ofReal_one, one_smul]

omit [DecidableEq ι] in
include hd hpos in
/-- The interpolation norm of a finite family is exactly the norm of its normalized spreading
over disjoint cells of positive finite measure. -/
@[simp]
theorem norm_piLpToBochnerComplexMethod
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace θ) :
    ‖C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v‖ = ‖v‖ := by
  classical
  apply le_antisymm (C.norm_piLpToBochnerComplexMethod_le hA hμA hd v)
  simpa only [C.bochnerToPiLpComplexMethod_piLpToBochnerComplexMethod hA hμA hd hpos] using
    C.norm_bochnerToPiLpComplexMethod_le (hμA := hμA) hA hd
      (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v)

/-- Normalized spreading over disjoint cells of positive finite measure, as a complex linear
isometry between the interpolation of finite sums and the interpolation of Bochner spaces. -/
def piLpToBochnerComplexMethodₗᵢ :
    (C.piLp ι p₀ p₁).ComplexMethodSpace θ →ₗᵢ[ℂ]
      (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ where
  toLinearMap := (C.piLpToBochnerComplexMethod p₀ p₁ hA hμA).toLinearMap
  norm_map' := C.norm_piLpToBochnerComplexMethod hA hμA hd hpos

omit [DecidableEq ι] in
/-- The finite partition isometry has the same underlying map as normalized spreading. -/
@[simp]
theorem piLpToBochnerComplexMethodₗᵢ_apply
    (v : (C.piLp ι p₀ p₁).ComplexMethodSpace θ) :
    C.piLpToBochnerComplexMethodₗᵢ hA hμA hd hpos v =
      C.piLpToBochnerComplexMethod p₀ p₁ hA hμA v :=
  (rfl)

end TauCeti.CompatibleCouple
