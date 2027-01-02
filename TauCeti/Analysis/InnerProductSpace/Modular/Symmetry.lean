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

/-- The phase group fixes the kernel of the regularizer pointwise. -/
private theorem apply_eq_self_of_regularizer_eq_zero (h : P.HasBorelPhase U) {x : H}
    (hx : P (x - P x) = 0) (t : ℝ) : U t x = x := by
  -- Split `x` into eigenvectors for the eigenvalues one and zero.
  have h1 : P (P x) = (1 : ℂ) • P x := by
    rw [one_smul]
    exact (sub_eq_zero.mp ((map_sub P x (P x)).symm.trans hx)).symm
  have h0 : P (x - P x) = (0 : ℂ) • (x - P x) := by rw [hx, zero_smul]
  have e1 : U t (P x) = P x := by simpa using h.apply_of_apply_eq_smul h1 t
  have e0 : U t (x - P x) = x - P x := by simpa using h.apply_of_apply_eq_smul h0 t
  rw [← add_sub_cancel (P x) x, map_add, e1, e0]

/-- An operator satisfying the regularized identity and fixing the kernel of the regularizer
pointwise is the phase unitary. -/
private theorem apply_eq_of_regularized (h : P.HasBorelPhase U) (V : H →L[ℂ] H) (t : ℝ)
    (hr : ∀ v, V (P (v - P v)) = cfc (regularizedMultiplier t) P v)
    (hk : ∀ v, P (v - P v) = 0 → V v = v) (x : H) : V x = U t x := by
  let A : H →L[ℂ] H := P * (1 - P)
  have hA (v : H) : A v = P (v - P v) := by
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self]
  have hn : IsStarNormal A := by
    have hs : Commute (star P) P := star_comm_self' P
    have hs' : Commute (star (1 - P)) P := by
      rw [star_sub, star_one]
      exact (Commute.one_left P).sub_left hs
    refine ⟨?_⟩
    have h1 : Commute (star P) A := hs.mul_right ((Commute.one_right _).sub_right hs)
    have h2 : Commute (star (1 - P)) A := hs'.mul_right ((Commute.one_right _).sub_right hs')
    rw [star_mul]
    exact h2.mul_left h1
  let W := (U t).toContinuousLinearEquiv.toContinuousLinearMap
  -- The two operators agree on the range and on the kernel of `A`.
  have hR : A.range ≤ (V - W).ker := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.mpr ((congrArg V (hA v)).trans ((hr v).trans
      ((h.regularized t v).symm.trans (congrArg W (hA v)).symm)))
  have hK : A.rangeᗮ ≤ (V - W).ker := by
    rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hn]
    intro v hv
    have hv' : P (v - P v) = 0 := (hA v).symm.trans hv
    exact sub_eq_zero.mpr ((hk v hv').trans (h.apply_eq_self_of_regularizer_eq_zero hv' t).symm)
  have hT : (V - W).ker = ⊤ := by
    have hc := A.range.topologicalClosure_minimal hR (V - W).isClosed_ker
    rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection
      (K := A.range.topologicalClosure), Submodule.orthogonal_closure]
    exact sup_le hc hK
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hT ▸ Submodule.mem_top : x ∈ (V - W).ker))

/-- Reflecting the operator about `1 / 2` reverses time in its Borel phase group. -/
public theorem one_sub (h : P.HasBorelPhase U) : (1 - P).HasBorelPhase fun t => U (-t) := by
  obtain ⟨W, hW, -⟩ := (1 - P).existsUnique_hasBorelPhase
  refine ⟨fun t x => Eq.trans ?_ (hW.apply_eq_borelCalculus t x)⟩
  refine hW.apply_eq_of_regularized (U (-t)).toContinuousLinearEquiv.toContinuousLinearMap t
    (fun v => ?_) (fun v hv => ?_) x
  · rw [cfc_regularizedMultiplier_one_sub, one_sub_apply_sub_one_sub_apply]
    exact h.regularized (-t) v
  · rw [one_sub_apply_sub_one_sub_apply] at hv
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
    apply J.injective
    rw [LinearIsometryEquiv.apply_symm_apply, sub_apply, one_apply_eq_self, map_sub,
      LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.conjOperator_apply, hJ,
      sub_apply, one_apply_eq_self, sub_sub_cancel]
  have hreg (v : H) : J.symm (P (v - P v)) = P (J.symm v - P (J.symm v)) := by
    rw [hJP, map_sub, hJP, one_sub_apply_sub_one_sub_apply]
  have e := h.apply_eq_of_regularized
    (J.conjOperator (U t).toContinuousLinearEquiv.toContinuousLinearMap) t
    (fun v => ?_) (fun v hv => ?_) (J x)
  · rw [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.symm_apply_apply] at e
    exact e.symm
  · rw [LinearIsometryEquiv.conjOperator_apply, hreg, ← hc,
      LinearIsometryEquiv.conjOperator_apply]
    exact congrArg J (h.regularized t (J.symm v))
  · rw [LinearIsometryEquiv.conjOperator_apply]
    have hv' : P (J.symm v - P (J.symm v)) = 0 := by rw [← hreg, hv, map_zero]
    exact (congrArg J (h.apply_eq_self_of_regularizer_eq_zero hv' t)).trans
      (J.apply_symm_apply v)

end ContinuousLinearMap.HasBorelPhase
