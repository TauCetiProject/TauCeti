/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic

/-!
# Reversing the endpoints of the Lions–Peetre second mean

The second mean is unchanged when the two endpoints and their exponents are exchanged and
`θ` is replaced by `1 - θ`. The corresponding mean representation is obtained by inverting
the positive integration variable and exchanging the two coordinates of the intersection.
Invariance of `dt / t` under inversion exchanges the weighted norms exactly.

This symmetry lets interpolation estimates stated with ordered endpoint exponents be used
in either order, in particular when interpolating Fourier bounds.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-- Inverting the variable and exchanging coordinates turns the first weighted norm at
`1 - θ` into the second weighted norm at `θ`. -/
theorem meanENormFst_interSwap_comp_inv (θ : ℝ) (p : ℝ≥0∞) (u : ℝ → C.inter) :
    C.swap.meanENormFst (1 - θ) p (fun t ↦ C.interSwap (u t⁻¹)) = C.meanENormSnd θ p u := by
  simp only [meanENormFst_def, meanENormSnd_def, interFst_interSwap]
  rw [eLpNorm_rpow_mul_comp_inv_multHaar (fun t ↦ ‖C.interSnd (u t)‖), neg_neg]

/-- Inverting the variable and exchanging coordinates turns the second weighted norm at
`1 - θ` into the first weighted norm at `θ`. -/
theorem meanENormSnd_interSwap_comp_inv (θ : ℝ) (p : ℝ≥0∞) (u : ℝ → C.inter) :
    C.swap.meanENormSnd (1 - θ) p (fun t ↦ C.interSwap (u t⁻¹)) = C.meanENormFst θ p u := by
  simp only [meanENormFst_def, meanENormSnd_def, interSnd_interSwap]
  rw [eLpNorm_rpow_mul_comp_inv_multHaar (fun t ↦ ‖C.interFst (u t)‖), sub_sub_cancel]

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V]
  {C} {u : ℝ → C.inter} {x : C.SumSpace}

/-- Reversing endpoints and inverting the variable carries a mean representation of `x`
to a mean representation of the same ambient element in the reversed sum space. -/
theorem IsMeanRepresentation.interSwap_comp_inv (hu : C.IsMeanRepresentation u x) :
    C.swap.IsMeanRepresentation (fun t ↦ C.interSwap (u t⁻¹)) (C.sumSwap x) := by
  have hmp : MeasurePreserving (Inv.inv : ℝ → ℝ) multHaar multHaar :=
    ⟨measurable_inv, map_multHaar_inv⟩
  -- Bochner integration uses real scalars; retain the inverse to handle incomplete sums too.
  let e : C.SumSpace ≃L[ℝ] C.swap.SumSpace :=
    { C.sumSwap.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := C.sumSwap.continuous
      continuous_invFun := C.sumSwap.symm.continuous }
  have heq (t : ℝ) : C.swap.fstToSum (C.swap.interFst (C.interSwap (u t⁻¹))) =
      C.sumSwap (C.fstToSum (C.interFst (u t⁻¹))) := by
    simpa only [interFst_interSwap, interSnd_interSwap, sumSwap_fstToSum] using
      C.swap.fstToSum_interFst (C.interSwap (u t⁻¹))
  refine isMeanRepresentation_iff.2 ⟨C.interSwap.continuous.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.comp_measurePreserving hmp), ?_, ?_⟩
  · simp_rw [heq]
    exact e.integrable_comp_iff.2
      ((hmp.integrable_comp_emb measurableEmbedding_inv).2 hu.integrable)
  · simp_rw [heq]
    calc ∫ t, C.sumSwap (C.fstToSum (C.interFst (u t⁻¹))) ∂multHaar
        = e (∫ t, C.fstToSum (C.interFst (u t⁻¹)) ∂multHaar) := e.integral_comp_comm _
      _ = C.sumSwap x := by
        rw [hmp.integral_comp measurableEmbedding_inv (fun t ↦ C.fstToSum (C.interFst (u t))),
          hu.integral_eq]
        rfl

private theorem secondMean_swap_le (θ : ℝ) (p₀ p₁ : ℝ≥0∞) (x : C.SumSpace) :
    C.swap.secondMean (1 - θ) p₁ p₀ (C.sumSwap x) ≤ C.secondMean θ p₀ p₁ x := by
  refine le_secondMean fun u hu ↦ ?_
  simpa only [meanENormFst_interSwap_comp_inv, meanENormSnd_interSwap_comp_inv, max_comm] using
    secondMean_le (θ := 1 - θ) (p₀ := p₁) (p₁ := p₀) hu.interSwap_comp_inv

/-- Reversing the endpoints, exchanging the two exponents and replacing `θ` by `1 - θ`
preserves the second mean exactly. No restriction on the parameters is needed. -/
@[simp]
theorem secondMean_swap (θ : ℝ) (p₀ p₁ : ℝ≥0∞) (x : C.SumSpace) :
    C.swap.secondMean (1 - θ) p₁ p₀ (C.sumSwap x) = C.secondMean θ p₀ p₁ x := by
  refine le_antisymm (secondMean_swap_le θ p₀ p₁ x) ?_
  -- Apply the same inequality to the reversed couple; both reversals are involutions.
  simpa only [sub_sub_cancel, swap_swap, swap_sumSwap_sumSwap] using
    secondMean_swap_le (C := C.swap) (1 - θ) p₁ p₀ (C.sumSwap x)

end TauCeti.CompatibleCouple
