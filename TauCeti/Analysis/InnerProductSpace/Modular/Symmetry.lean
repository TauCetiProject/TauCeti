/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.SpectralGroup
public import TauCeti.Analysis.InnerProductSpace.ConjOperator.ContinuousFunctionalCalculus

/-!
# Reflection symmetries of the Borel phase group

Let `U` be the unitary group acting by the Borel phase `|(1 - s) / s|^(it)` of a normal
operator `P`. Both the reflection `s ↦ 1 - s` and complex conjugation reverse the time of
the phase. Consequently:

* the operator `1 - P` has the time-reversed group `t ↦ U (-t)` as its Borel phase group;
* an antiunitary `J` with `J P J⁻¹ = 1 - P` commutes with every `U t`.

For a standard real subspace `K`, the first statement relates the modular groups of `K`
and of its symplectic complement, and the second gives `J U_t = U_t J` for the modular
conjugation `J`. Both are proved by comparing operators on the range of `P (1 - P)`, where
the regularized identity `U t (P (1 - P) x) = g_t(P) x` applies, and on its kernel, which
`U` fixes pointwise. For normal `P` these two subspaces together span a dense subspace.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §3.
-/

open TauCeti.Modular

namespace ContinuousLinearMap.HasBorelPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : H →L[ℂ] H} [IsStarNormal P] {U : ℝ → H ≃ₗᵢ[ℂ] H}

omit [CompleteSpace H] [IsStarNormal P] in
/-- The regularizer is unchanged by the reflection `P ↦ 1 - P`. -/
private theorem one_sub_apply_sub_one_sub_apply (v : H) :
    (1 - P) (v - (1 - P) v) = P (v - P v) := by
  simp only [sub_apply, one_apply_eq_self, sub_sub_cancel, map_sub]

/-- Reflecting the operator about `1 / 2` reverses time in the regularized multiplier. -/
private theorem cfc_regularizedMultiplier_one_sub (P : H →L[ℂ] H) [IsStarNormal P] (t : ℝ) :
    cfc (regularizedMultiplier t) (1 - P) = cfc (regularizedMultiplier (-t)) P := by
  have hg : Continuous (regularizedMultiplier t) :=
    continuous_regularizedMultiplier.comp (continuous_const.prodMk continuous_id)
  have h1 : cfc (fun z : ℂ => 1 - z) P = 1 - P := by
    rw [cfc_sub (fun _ => (1 : ℂ)) (fun z => z) P, cfc_const_one ℂ P, cfc_id' ℂ P]
  rw [← h1, ← cfc_comp' _ (fun z => 1 - z) P hg.continuousOn]
  simp only [regularizedMultiplier_one_sub]

/-- Reflecting the operator about `1 / 2` reverses time in its Borel phase group. -/
public theorem one_sub (h : P.HasBorelPhase U) : (1 - P).HasBorelPhase fun t => U (-t) := by
  obtain ⟨W, hW, -⟩ := (1 - P).existsUnique_hasBorelPhase
  refine ⟨fun t x => ?_⟩
  rw [← hW.apply_eq_borelCalculus, ← LinearIsometryEquiv.coe_coe'' (U (-t))]
  refine hW.apply_eq_of_regularized (U (-t) : H →L[ℂ] H) t (fun v => ?_) (fun v hv => ?_) x
  · rw [LinearIsometryEquiv.coe_coe'', cfc_regularizedMultiplier_one_sub,
      one_sub_apply_sub_one_sub_apply]
    exact h.regularized (-t) v
  · rw [one_sub_apply_sub_one_sub_apply] at hv
    rw [LinearIsometryEquiv.coe_coe'']
    exact h.apply_eq_self_of_regularizer_eq_zero hv (-t)

/-- The Borel phase group commutes with an antiunitary conjugating the operator to `1 - P`. -/
public theorem apply_comm_of_conjOperator_eq_one_sub (h : P.HasBorelPhase U)
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : J.conjOperator P = 1 - P) (t : ℝ) (x : H) :
    U t (J x) = J (U t x) := by
  -- Conjugation by `J` carries `U t` to an operator with the same regularized identity.
  have hc : J.conjOperator (cfc (regularizedMultiplier t) P) =
      cfc (regularizedMultiplier t) P := by
    have hg : Continuous (regularizedMultiplier (-t)) :=
      continuous_regularizedMultiplier.comp (continuous_const.prodMk continuous_id)
    rw [J.conjOperator_cfc, hJ, star_sub, star_one, cfc_regularizedMultiplier_one_sub,
      ← cfc_comp_star _ P hg.continuousOn, ← cfc_star]
    simp only [star_regularizedMultiplier, star_star, neg_neg]
  have hJP (y : H) : J.symm (P y) = (1 - P) (J.symm y) := by
    have hy : J (P (J.symm y)) = y - P y := by
      simpa [LinearIsometryEquiv.conjOperator_apply] using congrArg (· y) hJ
    apply J.injective
    simp [hy]
  have hreg (v : H) : J.symm (P (v - P v)) = P (J.symm v - P (J.symm v)) := by
    rw [hJP, map_sub, hJP, one_sub_apply_sub_one_sub_apply]
  have e := h.apply_eq_of_regularized (J.conjOperator (U t : H →L[ℂ] H)) t
    (fun v => ?_) (fun v hv => ?_) (J x)
  · rw [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_coe''] at e
    exact e.symm
  · rw [LinearIsometryEquiv.conjOperator_apply, hreg, ← hc,
      LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.coe_coe'',
      h.regularized t (J.symm v)]
  · have hv' : P (J.symm v - P (J.symm v)) = 0 := by rw [← hreg, hv, map_zero]
    rw [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.coe_coe'',
      h.apply_eq_self_of_regularizer_eq_zero hv' t, LinearIsometryEquiv.apply_symm_apply]

end ContinuousLinearMap.HasBorelPhase
