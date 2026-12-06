/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Regularity of weak solutions of Cauchy–Riemann equations in `W^{1,2}` of the plane

Let `ρ` be a conformal weight on the plane and `x = (√ρ ξ, ξ_s, ξ_t)` an element of the Sobolev
space `W^{1,2}(ℝ², V)` of `TauCeti.ConformalSobolev.H1`. Its derivative components are the weak
derivatives of `ξ` (`TauCeti.ConformalSobolev.hasWeakFDerivOn_of_mem_H1`). This file shows that if
`x` solves a real Cauchy–Riemann equation `ξ_s + J ξ_t + S ξ = 0` almost everywhere, for a `C^(ℓ+1)`
field of complex structures `J` and a `C^ℓ` field of endomorphisms `S` with `ℓ ≥ 1`, then `ξ` has a
`C^ℓ` representative, which solves the equation classically at every point
(`TauCeti.ConformalSobolev.exists_contDiff_ae_eq_of_ae_cauchyRiemann`). This is the regularity of
the elements of the kernel of the realization on `W^{1,2}` of a linearized Floer operator, which
lets the kernel be computed from classical solutions.

The proof reads `ξ` in the complex coordinate of the plane and applies the regularity theorem for
weak solutions of real Cauchy–Riemann equations,
`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann`. The classical derivative of
the regular representative is then its weak derivative, which is unique almost everywhere
(`TauCeti.HasWeakFDerivOn.ae_eq`), so the equation holds almost everywhere, hence everywhere by
continuity.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : ℝ × ℝ → ℝ}

/-- A locally square integrable map of the plane with a weak derivative `D`, solving
`D(1, 0) + J D(0, 1) + S u = 0` almost everywhere for a `C^(ℓ+1)` field of complex structures `J`
and a `C^ℓ` field `S`, agrees almost everywhere with a `C^ℓ` map. This is
`TauCeti.exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann` read in the real coordinates
`ℝ × ℝ` of `ℂ`. -/
private theorem exists_contDiff_ae_eq_of_hasWeakFDerivOn {u : ℝ × ℝ → V}
    (hu : MemLpLoc 2 univ u) {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} (hD : HasWeakFDerivOn volume ⊤ u D)
    {ℓ : ℕ∞} {J S : ℝ × ℝ → V →L[ℝ] V} (hJ : ContDiff ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J)
    (hS : ContDiff ℝ (ℓ : WithTop ℕ∞) S) (hJ2 : ∀ z, J z * J z = -1)
    (h : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), D z (1, 0) + J z (D z (0, 1)) + S z (u z) = 0) :
    ∃ ξ : ℝ × ℝ → V, ContDiff ℝ ℓ ξ ∧ u =ᵐ[volume] ξ := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set e := Complex.equivRealProdCLM
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hfe : ⇑Complex.measurableEquivRealProd = ⇑e := by
    funext z
    simp [e, Complex.measurableEquivRealProd]
  have hue : MemLpLoc 2 ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) (u ∘ e) :=
      memLpLoc_iff.2 fun K _ hK ↦ by
    have h := (memLpLoc_iff.1 hu (e '' K) (subset_univ _)
      (hK.image e.continuous)).comp_measurePreserving
      (hmp.restrict_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding (e '' K))
    rw [hfe, Set.preimage_image_eq _ e.injective] at h
    exact h
  have hDe : HasWeakFDerivOn volume ⊤ (u ∘ e) (fun z ↦ (D (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)) := by
    have h := hD.comp_surjective (μ := volume) (A := (e : ℂ →L[ℝ] ℝ × ℝ)) e.surjective
    rwa [TopHomClass.map_top] at h
  have he : ∀ᵐ z ∂(volume.restrict ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ)),
      (D (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ) 1 + J (e z) ((D (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)
        Complex.I) + S (e z) ((u ∘ e) z) = 0 := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with z hz
    simpa [e] using hz
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann (V := V)
    (Ω := ⊤) (J := fun z ↦ J (e z)) (S := fun z ↦ S (e z)) (ℓ := ℓ) (hJ.comp e.contDiff).contDiffOn
    (hS.comp e.contDiff).contDiffOn (fun z _ ↦ hJ2 (e z)) (q := 2) (by norm_num) hue hDe he
  refine ⟨g ∘ e.symm, (contDiffOn_univ.1 (by simpa using hg)).comp e.symm.contDiff, ?_⟩
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ (μ := (volume : Measure ℂ))] at hug
  filter_upwards [hmp.symm.quasiMeasurePreserving.ae hug] with w hw
  have hsymm : e.symm w = Complex.measurableEquivRealProd.symm w := by
    apply Complex.ext <;> simp [e, Complex.measurableEquivRealProd]
  simp only [Function.comp_apply] at hw ⊢
  rw [hsymm, ← hw]
  simp [e, Complex.measurableEquivRealProd]

/-- **Weak solutions in `W^{1,2}` of a Cauchy–Riemann equation are classical.** Let
`x = (√ρ ξ, ξ_s, ξ_t) ∈ W^{1,2}(ℝ², V)` solve `ξ_s + J ξ_t + S ξ = 0` almost everywhere, for a
`C^(ℓ+1)` field `J` of complex structures and a `C^ℓ` field `S` of endomorphisms, `ℓ ≥ 1`. Then
`ξ = x₁ / √ρ` agrees almost everywhere with a `C^ℓ` map, which solves the equation at every
point. -/
theorem exists_contDiff_ae_eq_of_ae_cauchyRiemann (hρ : IsWeight univ ρ)
    {x : Lp (V × V × V) 2 (volume.restrict univ)} (hx : x ∈ H1 V univ ρ) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    {J S : ℝ × ℝ → V →L[ℝ] V} (hJ : ContDiff ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J)
    (hS : ContDiff ℝ (ℓ : WithTop ℕ∞) S) (hJ2 : ∀ z, J z * J z = -1)
    (h : ∀ᵐ z ∂(volume.restrict univ),
      (x z).2.1 + J z (x z).2.2 + S z ((√(ρ z))⁻¹ • (x z).1) = 0) :
    ∃ ξ : ℝ × ℝ → V, ContDiff ℝ ℓ ξ ∧ (fun z ↦ (√(ρ z))⁻¹ • (x z).1) =ᵐ[volume] ξ ∧
      ∀ z, fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z) = 0 := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set ξ₀ : ℝ × ℝ → V := fun z ↦ (√(ρ z))⁻¹ • (x z).1
  set D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (x z).2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (x z).2.2
  have hW : HasWeakFDerivOn volume ⊤ ξ₀ D := hasWeakFDerivOn_of_mem_H1 hρ hx
  have hCR : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), D z (1, 0) + J z (D z (0, 1)) + S z (ξ₀ z) = 0 := by
    filter_upwards [(ae_restrict_iff' MeasurableSet.univ).1 h] with z hz
    simpa [D, ξ₀] using hz (mem_univ z)
  -- `ξ₀` is locally square integrable: `x₁` is square integrable and `1 / √ρ` is continuous.
  have hu : MemLpLoc 2 univ ξ₀ :=
    ((((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' (Lp.memLp x)).memLpLoc).continuousOn_smul
      ((continuousOn_univ.1 hρ.continuousOn).sqrt.inv₀ fun z ↦
        (Real.sqrt_pos.2 (hρ.pos z (mem_univ z))).ne').continuousOn).mono_measure le_rfl |>.congr
      fun _ _ ↦ rfl
  obtain ⟨ξ, hξ, hξae⟩ := exists_contDiff_ae_eq_of_hasWeakFDerivOn hu hW hJ hS hJ2 hCR
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le (by exact_mod_cast hℓ)
  refine ⟨ξ, hξ, hξae, ?_⟩
  -- The classical derivative of `ξ` is the weak derivative `D` almost everywhere, so the
  -- equation holds almost everywhere, hence everywhere by continuity.
  have hfd : fderiv ℝ ξ =ᵐ[volume] D := by
    have h₂ : HasWeakFDerivOn volume ⊤ ξ D := hW.congr_ae (by
      rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      exact hξae)
    have h := hξ1.contDiffOn.hasWeakFDerivOn_fderiv.ae_eq h₂
    rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  have hcont : Continuous fun z ↦ fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z) :=
    (((hξ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (hJ.continuous.clm_apply ((hξ1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).add (hS.continuous.clm_apply hξ1.continuous)
  have hae : (fun z ↦ fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z)) =ᵐ[volume]
      fun _ ↦ 0 := by
    filter_upwards [hfd, hξae, hCR] with z h₁ h₂ h₃
    rw [h₁, ← h₂]
    exact h₃
  exact fun z ↦ congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae) z

end TauCeti.ConformalSobolev
