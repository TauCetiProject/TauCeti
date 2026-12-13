/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Linear coordinate invariance of Banach-valued Fourier multiplier bounds

An invertible real linear change of frequency coordinates preserves every admissible constant
in a Fourier multiplier estimate. Both input and output inverse Fourier seminorms acquire the
same determinant factor, so this applies to arbitrary complex Banach fibres, including
discontinuous symbols. In particular the change of coordinates can mix directions, as needed
when transporting Euclidean multipliers to the dual of an arbitrary full-rank lattice.

The estimates use the full inverse Fourier core: all integrable frequency data whose inverse
transform belongs to `Lᵖ`. They therefore apply before constructing a bounded extension and
impose no spatial `L¹` assumption. The covariance itself requires no regularity of the symbol;
uniform essential boundedness and strong measurability on each vector ensure that the
multiplied frequency data are integrable when the estimates are used for bounded multipliers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Sections 5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p C : ℝ≥0∞} {m : V → X →L[ℂ] Y}

/-- A bound on the full inverse Fourier core passes, with the same constant, to composition
of the symbol with any invertible real linear change of frequency coordinates. -/
theorem eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le
    (hm : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (A : V ≃L[ℝ] V) {g : V → X} (hg : Integrable g)
    (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (𝓕⁻ fun ξ ↦ m (A ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
  let v : V → X := g ∘ A.symm
  have hv : Integrable v := memLp_one_iff_integrable.1
    ((memLp_one_iff_integrable.2 hg).comp_continuousLinearEquiv A.symm)
  have hvp : MemLp (𝓕⁻ v) p volume := by
    have hv_eq : 𝓕⁻ v = |LinearMap.det (A.symm : V →ₗ[ℝ] V)|⁻¹ •
        (𝓕⁻ g ∘ A.adjointEquiv) := by
      ext x
      simp only [v, A.symm.fourierInv_comp, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.adjointEquiv_apply, Pi.smul_apply, Function.comp_apply]
    rw [hv_eq]
    exact (hgp.comp_continuousLinearEquiv A.adjointEquiv).const_smul _
  have h := hm v hv hvp
  have hout : (fun ξ ↦ m ξ (v ξ)) = (fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm := by
    ext ξ
    simp [v]
  rw [hout, A.symm.eLpNorm_fourierInv_comp, A.symm.eLpNorm_fourierInv_comp g] at h
  have hdet : LinearMap.det (A.symm : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.symm.toLinearEquiv).ne_zero
  have hK := Real.rpow_pos_of_pos (abs_pos.2 hdet) ((1 / p).toReal - 1)
  rw [mul_left_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.2 hK))
    ENNReal.ofReal_ne_top).1 h

/-- Invertible real linear changes of frequency coordinates preserve exactly the admissible
constants in the full-core `Lᵖ` multiplier estimate, including both extended endpoints. -/
theorem eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le_iff
    (m : V → X →L[ℂ] Y) (A : V ≃L[ℝ] V) :
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m (A ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) ↔
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) := by
  constructor
  · intro hm g hg hgp
    simpa using eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le hm A.symm hg hgp
  · intro hm g hg hgp
    exact eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le hm A hg hgp

end TauCeti
