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
* if `Du` is a weak derivative of `u` on `V` and `Φ` maps `U` into `V`, then `x ↦ 2 Du(2x)` is a
  weak derivative of `u ∘ Φ` on `U` (`TauCeti.Examples.HasWeakFDerivOn.comp_two_smul`), and
  `u ∘ Φ` is in `W^{1,p}_loc(U)` when `u` is in `W^{1,p}_loc(V)`
  (`TauCeti.Examples.MemW1pLoc.comp_two_smul`).

The `Lᵖ` identity is the scaling law of the Haar measure under `x ↦ 2x`. The derivative formula
is the dilation case of `TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`, where
`D(u ∘ Φ)(x) = Du(Φ x) ∘ dΦ(x)` with `dΦ(x) = 2 • id`, and the membership result is the dilation
case of `TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Pointwise

namespace TauCeti.Examples

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

/-- **`‖u ∘ Φ‖_{Lᵖ(K)} = 2^{-n/p} ‖u‖_{Lᵖ(2K)}`** for the dilation `Φ(x) = 2x`. -/
theorem eLpNorm_comp_two_smul_restrict (u : E → F) (p : ℝ≥0∞) (K : Set E) :
    eLpNorm (fun x ↦ u ((2 : ℝ) • x)) p (μ.restrict K) =
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ *
        eLpNorm u p (μ.restrict ((2 : ℝ) • K)) := by
  have hK : ((2 : ℝ) • ·) ⁻¹' ((2 : ℝ) • K) = K := by
    rw [preimage_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
  have h := Measure.eLpNorm_comp_smul_restrict_preimage μ u two_ne_zero p ((2 : ℝ) • K)
  rwa [hK, abs_two] at h

/-- **`D(u ∘ Φ)(x) = 2 Du(2x)`.** If `Du` is a weak derivative of `u` on `V`, then
`x ↦ 2 Du(2x)` is a weak derivative of `x ↦ u(2x)` on every open set mapped into `V` by
`x ↦ 2x`. -/
theorem HasWeakFDerivOn.comp_two_smul [NormedSpace ℝ F] {U V : Opens E} {u : E → F}
    {Du : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ V u Du)
    (hUV : MapsTo ((2 : ℝ) • ·) (U : Set E) V) :
    HasWeakFDerivOn μ U (fun x ↦ u ((2 : ℝ) • x)) fun x ↦ (2 : ℝ) • Du ((2 : ℝ) • x) := by
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have he (x : E) : e x = (2 : ℝ) • x := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have h := hu.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e fun x hx ↦ by
    simpa only [he] using hUV hx
  convert h using 2 with x
  · simp only [Function.comp_apply, he]
  · ext v
    simp [he]

/-- If `u` is in `W^{1,p}_loc(V)`, then `x ↦ u(2x)` is in `W^{1,p}_loc` of every open set mapped
into `V` by `x ↦ 2x`. -/
theorem MemW1pLoc.comp_two_smul [NormedSpace ℝ F] {p : ℝ≥0∞} {U V : Opens E} {u : E → F}
    (hu : MemW1pLoc p V u μ) (hUV : MapsTo ((2 : ℝ) • ·) (U : Set E) V) :
    MemW1pLoc p U (fun x ↦ u ((2 : ℝ) • x)) μ := by
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have he (x : E) : e x = (2 : ℝ) • x := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  simpa only [Function.comp_def, he] using
    hu.comp_continuousLinearEquiv (μ := μ) e fun x hx ↦ by simpa only [he] using hUV hx

end TauCeti.Examples
