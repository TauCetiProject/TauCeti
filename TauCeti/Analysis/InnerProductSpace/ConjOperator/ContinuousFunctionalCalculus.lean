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

The operation `P ↦ (J P J⁻¹)⋆` preserves the spectrum and commutes with continuous
functional calculus. The two conjugate-linear operations cancel on scalars, so the
same complex multiplier works on both sides. For self-adjoint `P`, conjugating
`f(P)` by `J` gives the adjoint of `f(J P J⁻¹)`.

On the common spectrum, `LinearIsometryEquiv.oppositeRep` transports the calculus.
Mathlib's `ContinuousMap.UniqueHom.eq_of_continuous_of_map_id` identifies the resulting
representation by its value on the coordinate function.
-/

open scoped ContinuousFunctionalCalculus MulOpposite

namespace LinearIsometryEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (J : H ≃ₗᵢ⋆[ℂ] K)

private theorem conjOperator_cfcHomSuperset {P : H →L[ℂ] H} (hP : IsStarNormal P)
    (f : C(spectrum ℂ P, ℂ)) :
    J.conjOperator (cfcHomSuperset hP Set.Subset.rfl f) =
      star (cfcHomSuperset ((J.isStarNormal_star_conjOperator_iff P).mpr hP)
        (J.spectrum_star_conjOperator P).subset f) := by
  have hQ := (J.isStarNormal_star_conjOperator_iff P).mpr hP
  have hq := (J.spectrum_star_conjOperator P).subset
  let s := spectrum ℂ P
  -- Commutativity makes the opposite map multiplicative. Adding the star law to
  -- `toOpposite` leaves its underlying function `MulOpposite.op` unchanged.
  let ι : C(s, ℂ) →⋆ₐ[ℂ] C(s, ℂ)ᵐᵒᵖ :=
    { (AlgEquiv.toOpposite ℂ C(s, ℂ)).toAlgHom with map_star' := MulOpposite.op_star }
  have hι (g : C(s, ℂ)) : ι g = MulOpposite.op g := AlgEquiv.toOpposite_apply ℂ _ g
  let Φ := (J.oppositeRep (cfcHomSuperset hP Set.Subset.rfl)).comp ι
  have hΦ (g : C(s, ℂ)) : Φ g = star (J.conjOperator (cfcHomSuperset hP Set.Subset.rfl g)) := by
    rw [StarAlgHom.comp_apply, oppositeRep_apply, hι, MulOpposite.unop_op, conjOperator_star]
  have he : Φ = cfcHomSuperset hQ hq := by
    refine ContinuousMap.UniqueHom.eq_of_continuous_of_map_id s _ _ ?_
      (cfcHomSuperset_continuous hQ hq) ?_
    · exact (J.conjOperator.continuous.comp
        (cfcHomSuperset_continuous hP Set.Subset.rfl)).star.congr fun g => (hΦ g).symm
    · rw [hΦ, cfcHomSuperset_id, cfcHomSuperset_id]
  rw [← he, hΦ, star_star]

/-- Antiunitary covariance of the continuous functional calculus. Both sides vanish
when the operator is nonnormal or the multiplier is discontinuous on the spectrum. -/
public theorem conjOperator_cfc (P : H →L[ℂ] H) (f : ℂ → ℂ) :
    J.conjOperator (cfc f P) = star (cfc f (star (J.conjOperator P))) := by
  have hs := J.spectrum_star_conjOperator P
  have hn := J.isStarNormal_star_conjOperator_iff P
  by_cases h : IsStarNormal P ∧ ContinuousOn f (spectrum ℂ P)
  · have hg : ContinuousOn f (spectrum ℂ (star (J.conjOperator P))) := hs.symm ▸ h.2
    rw [cfc_apply f P h.1 h.2, cfc_apply f _ (hn.mpr h.1) hg]
    have he := J.conjOperator_cfcHomSuperset h.1 ⟨_, h.2.domRestrict⟩
    rw [cfcHomSuperset_apply, cfcHomSuperset_apply] at he
    -- Restricting along either inclusion leaves the value of f at each spectral point unchanged.
    exact he
  · rw [cfc_apply_of_not_and _ h, cfc_apply_of_not_and _ (by rwa [hn, hs]), map_zero, star_zero]

end LinearIsometryEquiv
