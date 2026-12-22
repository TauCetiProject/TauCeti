/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic

/-!
# Regularity for an inhomogeneous real Cauchy–Riemann equation

A smooth forcing term is absorbed into a homogeneous equation for the pair `(u, 1)`.
The regularity of weak solutions of the resulting equation gives the regularity of `u`.
-/

public noncomputable section

open Complex ContinuousLinearMap MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti

/-- A locally `L^q` weak solution of a real Cauchy–Riemann equation with a `C^ℓ` forcing term
agrees almost everywhere with a `C^ℓ` function for every `q > 1`. -/
theorem exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J Ω)
    (hS : ContDiffOn ℝ (ℓ : WithTop ℕ∞) S Ω) (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    {u f : ℂ → V} {Du : ℂ → ℂ →L[ℝ] V} {q : ℝ≥0∞} (hq : 1 < q)
    (hu : MemLpLoc q Ω u) (hDu : HasWeakFDerivOn volume Ω u Du)
    (hf : ContDiffOn ℝ (ℓ : WithTop ℕ∞) f Ω)
    (h : ∀ᵐ z ∂volume.restrict Ω, Du z 1 + J z (Du z I) + S z (u z) = f z) :
    ∃ g : ℂ → V, ContDiffOn ℝ (ℓ : WithTop ℕ∞) g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  let i : ℂ →L[ℝ] ℂ := lsmul ℝ ℂ I
  let R : V × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (snd ℝ V ℂ)
  let J' (z : ℂ) := (J z).prodMap i
  let S' (z : ℂ) : V × ℂ →L[ℝ] V × ℂ :=
    ((S z).comp (fst ℝ V ℂ) - R.smulRight (f z)).prod 0
  have hJ' : ContDiffOn ℝ ((ℓ + 1 : ℕ∞) : WithTop ℕ∞) J' Ω := by
    simpa only [J', prodMapL_apply] using
      (contDiffOn_const (c := prodMapL ℝ V V ℂ ℂ)).clm_apply (hJ.prodMk contDiffOn_const)
  have hS' : ContDiffOn ℝ (ℓ : WithTop ℕ∞) S' Ω :=
    ((prodₗᵢ ℝ : ((V × ℂ) →L[ℝ] V) × ((V × ℂ) →L[ℝ] ℂ) ≃ₗᵢ[ℝ]
      (V × ℂ) →L[ℝ] V × ℂ).contDiff.comp_contDiffOn
      (((hS.clm_comp contDiffOn_const).sub (contDiffOn_const.smulRight hf)).prodMk
        contDiffOn_const))
  have hJ'2 (z : ℂ) (hz : z ∈ Ω) : J' z * J' z = -1 := by
    apply ContinuousLinearMap.ext
    intro w
    have h₁ := DFunLike.congr_fun (hJ2 z hz) w.1
    have h₂ := DFunLike.congr_fun (lsmul_I_mul_lsmul_I : i * i = -1) w.2
    simp only [J', mul_apply_eq_comp, ContinuousLinearMap.coe_prodMap', Prod.map, neg_apply,
      one_apply_eq_self] at h₁ h₂ ⊢
    exact Prod.ext h₁ h₂
  have hOne : HasWeakFDerivOn volume Ω (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) :=
    hasWeakFDerivOn_const (μ := volume) (Ω := Ω) 1
  have hu' : MemLpLoc q Ω (fun z ↦ (u z, (1 : ℂ))) := by
    have heq : ((fun z ↦ inl ℝ V ℂ (u z)) + fun _ ↦ ((0 : V), (1 : ℂ))) =
        fun z ↦ (u z, (1 : ℂ)) := by
      funext z
      simp
    rw [← heq]
    exact (hu.clm_comp (inl ℝ V ℂ)).add (memLpLoc_const ((0 : V), (1 : ℂ)))
  obtain ⟨g, hg, hae⟩ := exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann
    hJ' hS' hJ'2 hq hu' (hDu.prodMk hOne) (by
      filter_upwards [h] with z hz
      apply Prod.ext
      · simpa [J', S', R, ← add_sub_assoc] using sub_eq_zero.2 hz
      · simp [J', S', i])
  exact ⟨fun z ↦ (g z).1, hg.fst, hae.fun_comp Prod.fst⟩

end TauCeti
