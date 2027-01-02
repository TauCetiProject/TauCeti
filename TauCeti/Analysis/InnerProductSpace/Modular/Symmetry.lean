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

Let `U` be the unitary group acting by the Borel phase `((1 - s) / s)^(it)` of a normal
operator `P`, and suppose that `P (1 - P)` has dense range. The phase is antisymmetric under
the reflection `s ↦ 1 - s` and conjugation reverses its time. Consequently:

* the operator `1 - P` has the time-reversed group `t ↦ U (-t)` as its Borel phase group;
* an antiunitary `J` with `J P J⁻¹ = 1 - P` commutes with every `U t`.

For a standard real subspace `K`, the first statement relates the modular groups of `K`
and of its symplectic complement, and the second gives `J U_t = U_t J` for the modular
conjugation `J`. Both are proved through the regularized identity
`U t (P (1 - P) x) = g_t(P) x`, which determines `U` on a dense range.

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

/-- Reflecting the operator about `1 / 2` reverses time in its Borel phase group. -/
public theorem one_sub (h : P.HasBorelPhase U) (hd : DenseRange fun v : H => P (v - P v)) :
    (1 - P).HasBorelPhase fun t => U (-t) := by
  have hd' : DenseRange fun v : H => (1 - P) (v - (1 - P) v) := by
    simpa only [one_sub_apply_sub_one_sub_apply] using hd
  refine ⟨fun t x => DFunLike.congr_fun ((1 - P).eq_borelCalculus_of_regularized hd'
    (U (-t)).toContinuousLinearEquiv.toContinuousLinearMap t (fun v => ?_)
    ((1 - P).borelPhase t) fun _ _ _ => rfl) x⟩
  have hc : cfc (regularizedMultiplier t) (1 - P) = cfc (regularizedMultiplier (-t)) P := by
    have hg : Continuous (regularizedMultiplier t) :=
      continuous_regularizedMultiplier.comp (continuous_const.prodMk continuous_id)
    have h1 : cfc (fun z : ℂ => 1 - z) P = 1 - P := by
      rw [cfc_sub (fun _ => (1 : ℂ)) (fun z => z) P, cfc_const_one ℂ P, cfc_id' ℂ P]
    rw [← h1, ← cfc_comp' _ (fun z => 1 - z) P hg.continuousOn]
    simp only [regularizedMultiplier_one_sub]
  rw [hc, one_sub_apply_sub_one_sub_apply]
  exact h.regularized (-t) v

/-- An antiunitary conjugating the operator to `1 - P` commutes with its Borel phase group. -/
public theorem conj_apply (h : P.HasBorelPhase U) (hd : DenseRange fun v : H => P (v - P v))
    (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : J.conjOperator P = 1 - P) (t : ℝ) (x : H) :
    J (U t x) = U t (J x) := by
  -- Conjugation by `J` carries `U t` to an operator with the same regularized identity.
  have hc : J.conjOperator (cfc (regularizedMultiplier t) P) =
      cfc (regularizedMultiplier t) P := by
    have hg : Continuous (regularizedMultiplier t) :=
      continuous_regularizedMultiplier.comp (continuous_const.prodMk continuous_id)
    have h1 : cfc (fun z : ℂ => 1 - star z) P = 1 - star P := by
      rw [cfc_sub (fun _ => (1 : ℂ)) (fun z => star z) P, cfc_const_one ℂ P, cfc_star_id P]
    rw [J.conjOperator_cfc, hJ, star_sub, star_one, ← cfc_star, ← h1,
      ← cfc_comp' (fun z => star (regularizedMultiplier t z)) (fun z => 1 - star z) P
        hg.star.continuousOn]
    simp only [star_regularizedMultiplier, star_star,
      regularizedMultiplier_one_sub, neg_neg]
  have hJP (y : H) : J.symm (P y) = (1 - P) (J.symm y) := by
    apply J.injective
    rw [LinearIsometryEquiv.apply_symm_apply, sub_apply, one_apply_eq_self, map_sub,
      LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.conjOperator_apply, hJ,
      sub_apply, one_apply_eq_self, sub_sub_cancel]
  have e := P.eq_borelCalculus_of_regularized hd
    (J.conjOperator (U t).toContinuousLinearEquiv.toContinuousLinearMap) t (fun v => ?_)
    (P.borelPhase t) fun _ _ _ => rfl
  · have e' := DFunLike.congr_fun e (J x)
    rw [← h.apply_eq_borelCalculus, LinearIsometryEquiv.conjOperator_apply,
      LinearIsometryEquiv.symm_apply_apply] at e'
    exact e'
  · rw [LinearIsometryEquiv.conjOperator_apply, hJP, map_sub, hJP,
      one_sub_apply_sub_one_sub_apply, ← hc, LinearIsometryEquiv.conjOperator_apply]
    exact congrArg J (h.regularized t (J.symm v))

end ContinuousLinearMap.HasBorelPhase
