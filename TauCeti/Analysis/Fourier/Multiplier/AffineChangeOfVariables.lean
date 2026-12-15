/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Affine invariance of the full Fourier multiplier norm

An invertible affine change of frequency coordinates preserves `FourierMultiplierBound` and
the optimal norm `fourierMultiplierNorm`. This includes frequency translations, nonzero
dilations and changes of lattice coordinates. The result retains both the symbol's
almost-everywhere strong measurability on each vector and the output's membership in `Lᵖ`.
Operator-norm Bochner measurability is unnecessary.

The underlying inverse Fourier seminorm estimates already account for modulation and the
Jacobian of the linear change. Here they give invariance of the complete multiplier condition,
including at the extended endpoints and when the optimal multiplier norm is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- Composing a symbol with an invertible affine map of frequency space preserves every
full-core multiplier bound. This holds for arbitrary complex Banach fibres and all exponents,
including zero and infinity. -/
theorem FourierMultiplierBound.comp_affine (h : FourierMultiplierBound p m C)
    (A : V ≃L[ℝ] V) (b : V) :
    FourierMultiplierBound p (fun ξ ↦ m (A ξ + b)) C := by
  have hA := MeasureTheory.Measure.LinearMap.quasiMeasurePreserving volume
    (A : V →ₗ[ℝ] V) A.toLinearEquiv.isUnit_det'.ne_zero
  have hq := (measurePreserving_add_right (volume : Measure V) b).quasiMeasurePreserving.comp hA
  have ht : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m (ξ + b) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
    intro g hg hgp
    simpa only [sub_neg_eq_add] using eLpNorm_fourierInv_symbol_comp_sub_const_le
      (fun _ hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) (-b) hg hgp
  refine ⟨h.isFourierSymbol.comp_quasiMeasurePreserving hq, fun {g} hg hgp ↦ ?_⟩
  have hb := eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le ht A hg hgp
  let v : V → X := fun ξ ↦ g (A.symm (ξ - b))
  have hv : Integrable v := (memLp_one_iff_integrable.1
    ((memLp_one_iff_integrable.2 hg).comp_continuousLinearEquiv A.symm)).comp_sub_right b
  have hvp : MemLp (𝓕⁻ v) p volume := by
    simpa only [v, sub_eq_add_neg, map_add, map_neg] using
      hgp.fourierInv_comp_affine A.symm (-A.symm b)
  have hout := (h.memLp_and_eLpNorm_le hv hvp).1.fourierInv_comp_affine A b
  exact ⟨by simpa only [v, add_sub_cancel_right, A.symm_apply_apply] using hout, hb⟩

/-- An invertible affine change of frequency coordinates preserves exactly the finite
admissible multiplier constants. -/
@[simp]
theorem fourierMultiplierBound_comp_affine_iff (m : V → X →L[ℂ] Y)
    (A : V ≃L[ℝ] V) (b : V) :
    FourierMultiplierBound p (fun ξ ↦ m (A ξ + b)) C ↔ FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_affine A b⟩
  simpa only [map_add, map_neg, A.apply_symm_apply, neg_add_cancel_right] using
    h.comp_affine A.symm (-A.symm b)

/-- The optimal Fourier multiplier norm is invariant under invertible affine changes of
frequency coordinates, whether or not a finite bound exists. -/
@[simp]
theorem fourierMultiplierNorm_comp_affine (m : V → X →L[ℂ] Y)
    (A : V ≃L[ℝ] V) (b : V) :
    fourierMultiplierNorm p (fun ξ ↦ m (A ξ + b)) = fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype, fourierMultiplierBound_comp_affine_iff]

/-- Reflecting the frequency variable preserves every full-core multiplier bound. -/
theorem FourierMultiplierBound.comp_neg (h : FourierMultiplierBound p m C) :
    FourierMultiplierBound p (fun ξ ↦ m (-ξ)) C := by
  simpa using h.comp_affine (ContinuousLinearEquiv.neg ℝ) 0

/-- Frequency reflection preserves the optimal multiplier norm at every exponent. -/
@[simp]
theorem fourierMultiplierNorm_comp_neg (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ ↦ m (-ξ)) = fourierMultiplierNorm p m := by
  simpa using fourierMultiplierNorm_comp_affine (p := p) m (ContinuousLinearEquiv.neg ℝ) 0

end TauCeti
