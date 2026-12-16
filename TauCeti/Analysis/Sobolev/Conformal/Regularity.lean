/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.RealCoordinates

/-!
# Regularity of weak solutions of Cauchy–Riemann equations in `W^{1,2}`

Let `ρ` be a conformal weight on an open set `U ⊆ ℝ²` and `x = (√ρ ξ, ξ_s, ξ_t)` an element of the
Sobolev space `W^{1,2}_0(U, V)` of `TauCeti.ConformalSobolev.H1`. Its derivative components are the
weak derivatives of `ξ` on `U` (`TauCeti.ConformalSobolev.hasWeakFDerivOn_of_mem_H1`). This file
shows that if `x` solves a real Cauchy–Riemann equation `ξ_s + J ξ_t + S ξ = 0` almost everywhere
on `U`, for a `C^(ℓ+1)` field of complex structures `J` and a `C^ℓ` field of endomorphisms `S` on
`U` with `ℓ ≥ 1`, then `ξ` has a representative that is `C^ℓ` on `U` and solves the equation
classically at every point of `U`
(`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`). This is the regularity
of the elements of the kernel of the realization on `W^{1,2}` of a linearized Floer operator, which
lets the kernel be computed from classical solutions.

The proof applies the regularity theorem for weak solutions of real Cauchy–Riemann equations in
the real coordinates of the plane,
`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_of_ae_add_eq_zero`. The classical derivative
of the regular representative is then its weak derivative, which is unique almost everywhere
(`TauCeti.HasWeakFDerivOn.ae_eq`), so the equation holds almost everywhere on `U`, hence
everywhere on `U` by continuity.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Weak solutions in `W^{1,2}` of a Cauchy–Riemann equation are classical.** Let
`x = (√ρ ξ, ξ_s, ξ_t) ∈ W^{1,2}_0(U, V)` solve `ξ_s + J ξ_t + S ξ = 0` almost everywhere on `U`,
for a field `J` of complex structures that is `C^(ℓ+1)` on `U` and a field `S` of endomorphisms
that is `C^ℓ` on `U`, `ℓ ≥ 1`. Then `ξ = x₁ / √ρ` agrees almost everywhere on `U` with a map that
is `C^ℓ` on `U` and solves the equation at every point of `U`. -/
theorem exists_contDiffOn_ae_eq_of_ae_cauchyRiemann (hρ : IsWeight U ρ)
    {x : Lp (V × V × V) 2 (volume.restrict U)} (hx : x ∈ H1 V U ρ) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    {J S : ℝ × ℝ → V →L[ℝ] V} (hJ : ContDiffOn ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J U)
    (hS : ContDiffOn ℝ (ℓ : WithTop ℕ∞) S U) (hJ2 : ∀ z ∈ U, J z * J z = -1)
    (h : ∀ᵐ z ∂(volume.restrict U),
      (x z).2.1 + J z (x z).2.2 + S z ((√(ρ z))⁻¹ • (x z).1) = 0) :
    ∃ ξ : ℝ × ℝ → V, ContDiffOn ℝ ℓ ξ U ∧
      (fun z ↦ (√(ρ z))⁻¹ • (x z).1) =ᵐ[volume.restrict U] ξ ∧
      ∀ z ∈ U, fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z) = 0 := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set Ω : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hρ.isOpen⟩
  set ξ₀ : ℝ × ℝ → V := fun z ↦ (√(ρ z))⁻¹ • (x z).1
  set D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (x z).2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (x z).2.2
  have hW : HasWeakFDerivOn volume Ω ξ₀ D := hasWeakFDerivOn_of_mem_H1 hρ hx
  have hCR : ∀ᵐ z ∂(volume.restrict U), D z (1, 0) + J z (D z (0, 1)) + S z (ξ₀ z) = 0 := by
    filter_upwards [h] with z hz
    simpa [D, ξ₀] using hz
  obtain ⟨ξ, hξ, hξae⟩ := exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_of_ae_add_eq_zero (Ω := Ω)
    hJ hS hJ2 ENNReal.one_lt_two (memLpLoc_inv_sqrt_smul_fst hρ x) hW hCR
  have hξ1 : ContDiffOn ℝ 1 ξ U := hξ.of_le (by exact_mod_cast hℓ)
  refine ⟨ξ, hξ, hξae, ?_⟩
  -- The classical derivative of `ξ` is the weak derivative `D` almost everywhere on `U`, so the
  -- equation holds almost everywhere on `U`, hence on `U` by continuity.
  have hfd : fderiv ℝ ξ =ᵐ[volume.restrict U] D :=
    (hξ1.hasWeakFDerivOn_fderiv (Ω := Ω) (μ := volume)).ae_eq (hW.congr_ae hξae)
  have hdξ : ContinuousOn (fderiv ℝ ξ) U := hξ1.continuousOn_fderiv_of_isOpen hρ.isOpen le_rfl
  have hcont : ContinuousOn
      (fun z ↦ fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z)) U :=
    ((hdξ.clm_apply continuousOn_const).add (hJ.continuousOn.clm_apply
      (hdξ.clm_apply continuousOn_const))).add (hS.continuousOn.clm_apply hξ1.continuousOn)
  have hae : (fun z ↦ fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z)) =ᵐ[
      volume.restrict U] fun _ ↦ 0 := by
    filter_upwards [hfd, hξae, hCR] with z h₁ h₂ h₃
    rw [h₁, ← h₂]
    exact h₃
  exact Measure.eqOn_open_of_ae_eq hae hρ.isOpen hcont continuousOn_const

end TauCeti.ConformalSobolev
