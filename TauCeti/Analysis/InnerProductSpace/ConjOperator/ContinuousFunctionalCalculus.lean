/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.ConjOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Antiunitary conjugation of the continuous functional calculus

Antiunitary conjugation followed by adjunction preserves the spectrum and
intertwines the continuous functional calculus. For a self-adjoint operator
the adjoint on the spectral argument drops out.
-/

open scoped ContinuousFunctionalCalculus

namespace LinearIsometryEquiv

/-- Antiunitary conjugation followed by adjunction preserves the spectrum. -/
public theorem spectrum_star_conjOperator {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (J : E ≃ₗᵢ⋆[𝕜] F) (P : E →L[𝕜] E) :
    spectrum 𝕜 (star (J.conjOperator P)) = spectrum 𝕜 P := by
  let e : (E →L[𝕜] E) ≃* (F →L[𝕜] F) :=
    { J.conjOperator.toEquiv with map_mul' := J.conjOperator_mul }
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff,
    ← MulEquiv.isUnit_map e (x := algebraMap 𝕜 (E →L[𝕜] E) z - P),
    ← isUnit_star (a := e _)]
  simp only [show ⇑e = ⇑J.conjOperator from rfl, map_sub, conjOperator_algebraMap,
    starRingEnd_apply, algebraMap_star_comm, star_sub, star_star]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H ≃ₗᵢ⋆[ℂ] K)

private theorem isStarNormal_star_conjOperator_iff (P : H →L[ℂ] H) :
    IsStarNormal (star (J.conjOperator P)) ↔ IsStarNormal P := by
  rw [isStarNormal_iff, star_star, Commute.symm_iff, ← conjOperator_star,
    commute_conjOperator_iff, isStarNormal_iff]

private theorem conjOperator_cfcHomSuperset {P : H →L[ℂ] H} (hP : IsStarNormal P)
    {s : Set ℂ} [CompactSpace s] (hp : spectrum ℂ P ⊆ s) (f : C(s, ℂ)) :
    J.conjOperator (cfcHomSuperset hP hp f) =
      star (cfcHomSuperset ((J.isStarNormal_star_conjOperator_iff P).mpr hP)
        ((J.spectrum_star_conjOperator P).subset.trans hp) f) := by
  have hQ := (J.isStarNormal_star_conjOperator_iff P).mpr hP
  have hq := (J.spectrum_star_conjOperator P).subset.trans hp
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    have he : ContinuousMap.const s r = algebraMap ℂ C(s, ℂ) r := rfl
    simp only [he, AlgHomClass.commutes, conjOperator_algebraMap, ← algebraMap_star_comm]
    rfl
  | id => rw [cfcHomSuperset_id, cfcHomSuperset_id, star_star]
  | star_id => simp only [map_star, cfcHomSuperset_id, conjOperator_star, star_star]
  | add f g hf hg => simp only [_root_.map_add, star_add, hf, hg]
  | mul f g hf hg =>
    rw [map_mul, conjOperator_mul, hf, hg, ← star_mul, ← map_mul, mul_comm g f]
  | frequently f hf =>
    have hc := isClosed_eq
      (J.conjOperator.continuous.comp (cfcHomSuperset_continuous hP hp))
      (cfcHomSuperset_continuous hQ hq).star
    exact hc.mem_of_frequently_of_tendsto hf Filter.tendsto_id

/-- Antiunitary covariance of the continuous functional calculus. Both sides vanish
when the operator is nonnormal or the multiplier is discontinuous on the spectrum. -/
public theorem conjOperator_cfc (P : H →L[ℂ] H) (f : ℂ → ℂ) :
    J.conjOperator (cfc f P) = star (cfc f (star (J.conjOperator P))) := by
  have hs := J.spectrum_star_conjOperator P
  have hn := J.isStarNormal_star_conjOperator_iff P
  by_cases h : IsStarNormal P ∧ ContinuousOn f (spectrum ℂ P)
  · have hg : ContinuousOn f (spectrum ℂ (star (J.conjOperator P))) := hs.symm ▸ h.2
    rw [cfc_apply f P h.1 h.2, cfc_apply f _ (hn.mpr h.1) hg]
    exact J.conjOperator_cfcHomSuperset h.1 (s := spectrum ℂ P)
      Set.Subset.rfl ⟨_, h.2.domRestrict⟩
  · rw [cfc_apply_of_not_and _ h, cfc_apply_of_not_and _ (by rwa [hn, hs]), map_zero, star_zero]

end LinearIsometryEquiv
