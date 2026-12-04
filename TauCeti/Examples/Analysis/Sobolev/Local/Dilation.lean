/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Check: change of variables along the dilation `Φ(x) = 2x`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure.
For the change of variables `Φ(x) = 2x`:

* `‖u ∘ Φ‖_{Lᵖ(K)} = 2^{-n/p} ‖u‖_{Lᵖ(2K)}` for every set `K`
  (`TauCeti.Examples.eLpNorm_comp_two_smul_restrict`);
* if `Du` is a weak derivative of `u` on `Ω`, then `x ↦ 2 Du(2x)` is a weak derivative of `u ∘ Φ`
  on `Φ⁻¹(Ω)` (`TauCeti.Examples.HasWeakFDerivOn.comp_two_smul`), and `u ∘ Φ` is in
  `W^{1,p}_loc(Φ⁻¹(Ω))` when `u` is in `W^{1,p}_loc(Ω)`
  (`TauCeti.Examples.MemW1pLoc.comp_two_smul`).

These are the dilation case of `TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`, where
`D(u ∘ Φ)(x) = Du(Φ x) ∘ dΦ(x)` with `dΦ(x) = 2 • id`.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Pointwise

namespace TauCeti.Examples

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dilation `x ↦ 2x` as a continuous linear equivalence. -/
noncomputable abbrev twoSmul : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

@[simp]
theorem twoSmul_apply (x : E) : twoSmul x = (2 : ℝ) • x := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

/-- **`‖u ∘ Φ‖_{Lᵖ(K)} = 2^{-n/p} ‖u‖_{Lᵖ(2K)}`** for the dilation `Φ(x) = 2x`. -/
theorem eLpNorm_comp_two_smul_restrict (u : E → F) (p : ℝ≥0∞) (K : Set E) :
    eLpNorm (fun x ↦ u ((2 : ℝ) • x)) p (μ.restrict K) =
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ *
        eLpNorm u p (μ.restrict ((2 : ℝ) • K)) := by
  have hK : ((2 : ℝ) • ·) ⁻¹' ((2 : ℝ) • K) = K := by
    rw [preimage_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
  have h := Measure.eLpNorm_comp_smul_restrict_preimage μ u two_ne_zero p ((2 : ℝ) • K)
  rwa [hK, abs_two] at h

/-- **`D(u ∘ Φ)(x) = 2 Du(2x)`.** If `Du` is a weak derivative of `u` on `Ω`, then
`x ↦ 2 Du(2x)` is a weak derivative of `x ↦ u(2x)` on the preimage of `Ω`. -/
theorem HasWeakFDerivOn.comp_two_smul [NormedSpace ℝ F] {Ω : Opens E} {u : E → F}
    {Du : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u Du) :
    HasWeakFDerivOn μ (Ω.comap twoSmul.toHomeomorph.toContinuousMap) (fun x ↦ u ((2 : ℝ) • x))
      fun x ↦ (2 : ℝ) • Du ((2 : ℝ) • x) := by
  have h := hu.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ)
    (U := Ω.comap twoSmul.toHomeomorph.toContinuousMap) twoSmul fun _ hx ↦ hx
  have hD : (fun x ↦ (Du (twoSmul x)).comp ((twoSmul : E ≃L[ℝ] E) : E →L[ℝ] E)) =
      fun x ↦ (2 : ℝ) • Du ((2 : ℝ) • x) := by
    funext x
    ext v
    simp
  exact hD ▸ h

/-- If `u` is in `W^{1,p}_loc(Ω)`, then `x ↦ u(2x)` is in `W^{1,p}_loc` of the preimage of `Ω`. -/
theorem MemW1pLoc.comp_two_smul [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E} {u : E → F}
    (hu : MemW1pLoc p Ω u μ) :
    MemW1pLoc p (Ω.comap twoSmul.toHomeomorph.toContinuousMap) (fun x ↦ u ((2 : ℝ) • x)) μ :=
  hu.comp_continuousLinearEquiv twoSmul fun _ hx ↦ hx

end TauCeti.Examples
