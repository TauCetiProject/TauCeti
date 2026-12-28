/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.SpectralGroup
public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.ModularConjugation

/-!
# Bounded modular data for real subspaces

For a closed real subspace `K`, let `p` and `q` be the real projections onto `K` and `iK`.
The predicate `ClosedSubmodule.IsBoundedModularData` requires that the antiunitary `J` be
the real polar factor of `p - q`, that `P` be the average of the projections and that
the regularized phase specify `U t` on the range of `P * (1 - P)`.

An antiunitary polar factor forces `K` to be standard. The range of the regularizer is then
dense, so the three identities determine the entire family. Conversely every standard subspace
admits such a triple. The conjugation is `StandardSubspace.modularConjugation`.
The strongly continuous unitary group `StandardSubspace.modularGroup` is the spectral
group of `ContinuousLinearMap.existsUnique_hasBorelPhase`. Both operators fix
the intersection of the real subspace and its symplectic complement pointwise.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§2–3.
-/

open ClosedSubmodule TauCeti.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ClosedSubmodule

/-- The polar, projection and regularized phase identities for bounded modular data.
The sign of time corresponds to the phase `((1 - s) / s)^(it)` on the open unit interval. -/
public def IsBoundedModularData (K : ClosedSubmodule ℝ H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (P : H →L[ℂ] H) (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  let p := K.toSubmodule.starProjection
  let q := K.mulI.toSubmodule.starProjection
  (∀ v, J v = (p - q).polarFactor v) ∧
    (∀ v, P v = (2 : ℝ)⁻¹ • (p v + q v)) ∧
    (let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
     ∀ t v, U t (P (v - P v)) = cfc (regularizedMultiplier t) P v)

variable {K : ClosedSubmodule ℝ H} {J : H ≃ₗᵢ⋆[ℂ] H} {P : H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-- The three defining identities in terms of the two real orthogonal projections. -/
public theorem isBoundedModularData_iff :
    K.IsBoundedModularData J P U ↔
      (∀ v, J v =
        (K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection).polarFactor v) ∧
      (∀ v, P v = (2 : ℝ)⁻¹ • (K.toSubmodule.starProjection v +
        K.mulI.toSubmodule.starProjection v)) ∧
      (let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
       ∀ t v, U t (P (v - P v)) = cfc (regularizedMultiplier t) P v) :=
  Iff.rfl

/-- The polar identity forces standardness. In that case the first two operators are
the modular conjugation and the half-sum of projections of the resulting standard subspace. -/
public theorem isBoundedModularData_iff_exists_standardSubspace :
    K.IsBoundedModularData J P U ↔
      ∃ S : StandardSubspace H, S.toClosedSubmodule = K ∧ J = S.modularConjugation ∧
        P = S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart ∧
        (let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
         ∀ t v, U t (P (v - P v)) = cfc (regularizedMultiplier t) P v) := by
  rw [isBoundedModularData_iff]
  constructor
  · rintro ⟨hj, hp, hu⟩
    have hi := J.injective
    rw [funext hj, ← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
      ContinuousLinearMap.ker_polarFactor] at hi
    obtain ⟨hs, hc⟩ := K.injective_starProjection_sub_starProjection_mulI_iff.mp
      (LinearMap.ker_eq_bot.mp hi)
    let S : StandardSubspace H := ⟨K, hs, hc⟩
    have e : J = S.modularConjugation :=
      DFunLike.coe_injective ((funext hj).trans S.coe_modularConjugation.symm)
    refine ⟨S, rfl, e, ?_, hu⟩
    ext v
    rw [hp, complexLinearPart_starProjection_apply]
  · rintro ⟨S, rfl, rfl, rfl, hu⟩
    exact ⟨congrFun S.coe_modularConjugation,
      S.toClosedSubmodule.complexLinearPart_starProjection_apply, hu⟩

namespace IsBoundedModularData

variable (h : K.IsBoundedModularData J P U)
include h

/-- The bounded resolvent is self-adjoint. -/
public theorem isSelfAdjoint : IsSelfAdjoint P := by
  obtain ⟨S, _, _, rfl, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  exact S.toClosedSubmodule.isSelfAdjoint_complexLinearPart_starProjection

/-- The regularized identity recovers the Borel phase on the whole Hilbert space. -/
public theorem hasBorelPhase [IsStarNormal P] : P.HasBorelPhase U := by
  obtain ⟨S, _, _, he, hu⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  have hd : DenseRange (fun x : H => P (x - P x)) := by
    rw [he]
    exact S.denseRange_complexLinearPart_starProjection_mul_one_sub
  refine ⟨fun t v => ?_⟩
  exact DFunLike.congr_fun (P.eq_borelCalculus_of_regularized hd
    (U t).toContinuousLinearEquiv.toContinuousLinearMap t (hu t) _ (fun _ _ _ => rfl)) v

/-- The three identities determine the conjugation, the resolvent and every modular unitary. -/
public theorem unique {J' : H ≃ₗᵢ⋆[ℂ] H} {P' : H →L[ℂ] H} {U' : ℝ → H ≃ₗᵢ[ℂ] H}
    (h' : K.IsBoundedModularData J' P' U') : J = J' ∧ P = P' ∧ U = U' := by
  obtain ⟨hj, hp, _⟩ := isBoundedModularData_iff.mp h
  obtain ⟨hj', hp', _⟩ := isBoundedModularData_iff.mp h'
  have e : P = P' := ContinuousLinearMap.ext fun v => (hp v).trans (hp' v).symm
  refine ⟨LinearIsometryEquiv.ext fun v => (hj v).trans (hj' v).symm, e, ?_⟩
  subst P'
  let := h.isSelfAdjoint.isStarNormal
  exact h.hasBorelPhase.unique h'.hasBorelPhase

/-- The conjugation fixes the intersection of the subspace and its symplectic complement. -/
public theorem conj_apply_eq_self_of_mem_symplComp {x : H}
    (hx : x ∈ K) (hy : x ∈ K.symplComp) : J x = x := by
  obtain ⟨S, rfl, rfl, _, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  exact S.modularConjugation_eq_self_of_mem_symplComp hx hy

/-- The modular unitaries fix the intersection of the subspace and its symplectic complement. -/
public theorem apply_eq_self_of_mem_symplComp {x : H}
    (hx : x ∈ K) (hy : x ∈ K.symplComp) (t : ℝ) : U t x = x := by
  obtain ⟨S, rfl, _, he, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  let := h.isSelfAdjoint.isStarNormal
  refine h.hasBorelPhase.apply_eq_self_of_eq_sub ?_ t
  rw [he, complexLinearPart_starProjection_apply, ← projectionSum_apply,
    S.toClosedSubmodule.projectionSum_eq_self_of_mem_symplComp hx hy]
  rw [eq_sub_iff_add_eq, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero]

end IsBoundedModularData
end ClosedSubmodule

namespace StandardSubspace

variable (S : StandardSubspace H)

local notation "P" => S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart

/-- The modular unitary group of a standard real subspace, with the phase
`((1 - s) / s)^(it)` for the spectral parameter of the projection average. -/
public noncomputable def modularGroup : ℝ → H ≃ₗᵢ[ℂ] H :=
  (P).existsUnique_hasBorelPhase.exists.choose

/-- The modular group realizes the Borel phase of the projection average. -/
public theorem hasBorelPhase_modularGroup : (P).HasBorelPhase S.modularGroup :=
  (P).existsUnique_hasBorelPhase.exists.choose_spec

/-- The modular conjugation, projection average and modular group realize the three identities. -/
public theorem isBoundedModularData :
    S.toClosedSubmodule.IsBoundedModularData S.modularConjugation P S.modularGroup := by
  refine isBoundedModularData_iff_exists_standardSubspace.mpr ⟨S, rfl, rfl, rfl, ?_⟩
  exact S.hasBorelPhase_modularGroup.regularized

/-- The modular group acts by the Borel phase of the projection average. -/
public theorem modularGroup_apply (t : ℝ) (v : H) :
    S.modularGroup t v = (P).borelCalculus ((P).borelPhase t) v :=
  S.hasBorelPhase_modularGroup.apply_eq_borelCalculus t v

/-- On an eigenvector of the sum of the projections onto the subspace and its multiple
by `i`, the modular group acts by the spectral phase at half the eigenvalue. -/
public theorem modularGroup_apply_of_projectionSum_eq_smul {x : H} {r : ℂ}
    (hx : S.toClosedSubmodule.projectionSum x = r • x) (t : ℝ) :
    S.modularGroup t x =
      Complex.exp ((Real.log ‖(1 - r / 2) / (r / 2)‖ : ℂ) * (t * Complex.I)) • x := by
  have h : P x = (r / 2) • x := by
    rw [ClosedSubmodule.complexLinearPart_starProjection_apply,
      ← ClosedSubmodule.projectionSum_apply, hx, ← Complex.coe_smul, smul_smul]
    simp [div_eq_mul_inv, mul_comm]
  rw [S.hasBorelPhase_modularGroup.apply_of_apply_eq_smul h t, Complex.ofReal_mul,
    mul_comm (t : ℂ), mul_assoc]

/-- A bounded Borel symbol agreeing with the modular phase off zero and one
gives the same unitary, regardless of its values at those two points. -/
public theorem modularGroup_eq_borelCalculus (t : ℝ)
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ P))
    (hf : ∀ z : spectrum ℂ P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 → f z = (P).borelPhase t z) :
    (S.modularGroup t).toContinuousLinearEquiv.toContinuousLinearMap = (P).borelCalculus f := by
  refine S.hasBorelPhase_modularGroup.eq_borelCalculus_of_denseRange ?_ t f hf
  simpa only [FunLike.coe_mul_eq_comp, Function.comp_def, sub_apply, one_apply_eq_self] using
    S.denseRange_complexLinearPart_starProjection_mul_one_sub

/-- The time-zero modular unitary acts as the identity. -/
@[simp] public theorem modularGroup_zero_apply (v : H) : S.modularGroup 0 v = v :=
  S.hasBorelPhase_modularGroup.map_zero_apply v

/-- Addition of times corresponds to composition of the modular unitaries. -/
@[simp] public theorem modularGroup_add_apply (s t : ℝ) (v : H) :
    S.modularGroup (s + t) v = S.modularGroup s (S.modularGroup t v) :=
  S.hasBorelPhase_modularGroup.map_add_apply s t v

/-- The modular group as a unitary representation of additive real time. -/
public noncomputable def modularGroupHom : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H) :=
  MonoidHom.mk' (fun t : Multiplicative ℝ => S.modularGroup t.toAdd)
    fun s t => LinearIsometryEquiv.ext (S.modularGroup_add_apply s.toAdd t.toAdd)

/-- Evaluating the representation gives the modular unitary at the corresponding time. -/
@[simp] public theorem modularGroupHom_apply (t : Multiplicative ℝ) :
    S.modularGroupHom t = S.modularGroup t.toAdd :=
  (rfl)

/-- The inverse of the modular unitary at time `t` is the unitary at time `-t`. -/
@[simp] public theorem modularGroup_symm (t : ℝ) :
    (S.modularGroup t).symm = S.modularGroup (-t) :=
  S.hasBorelPhase_modularGroup.symm_eq t

/-- Modular evolution for time `-t` undoes evolution for time `t`. -/
@[simp] public theorem modularGroup_neg_apply_modularGroup (t : ℝ) (v : H) :
    S.modularGroup (-t) (S.modularGroup t v) = v := by
  rw [← S.modularGroup_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Modular evolution for time `t` undoes evolution for time `-t`. -/
@[simp] public theorem modularGroup_apply_modularGroup_neg (t : ℝ) (v : H) :
    S.modularGroup t (S.modularGroup (-t) v) = v := by
  rw [← S.modularGroup_symm, LinearIsometryEquiv.apply_symm_apply]

/-- The modular group is strongly continuous. -/
public theorem continuous_modularGroup_apply (v : H) : Continuous (fun t => S.modularGroup t v) :=
  S.hasBorelPhase_modularGroup.continuous_apply v

/-- The modular group fixes the intersection with the symplectic complement pointwise. -/
public theorem modularGroup_apply_eq_self_of_mem_symplComp {x : H} (hx : x ∈ S.toClosedSubmodule)
    (hy : x ∈ S.toClosedSubmodule.symplComp) (t : ℝ) : S.modularGroup t x = x :=
  S.isBoundedModularData.apply_eq_self_of_mem_symplComp hx hy t

/-- Every standard real subspace has a unique triple of bounded modular data. -/
public theorem existsUnique_isBoundedModularData :
    ∃! d : (H ≃ₗᵢ⋆[ℂ] H) × (H →L[ℂ] H) × (ℝ → H ≃ₗᵢ[ℂ] H),
      S.toClosedSubmodule.IsBoundedModularData d.1 d.2.1 d.2.2 := by
  refine ⟨⟨S.modularConjugation, P, S.modularGroup⟩, S.isBoundedModularData, ?_⟩
  rintro ⟨J', P', U'⟩ h'
  obtain ⟨hj, hp, hu⟩ := h'.unique S.isBoundedModularData
  exact Prod.ext hj (Prod.ext hp hu)

end StandardSubspace

/-- Any unitary family satisfying the modular identities for a standard subspace is
its modular group. -/
public theorem ClosedSubmodule.IsBoundedModularData.eq_modularGroup
    {S : StandardSubspace H} {J : H ≃ₗᵢ⋆[ℂ] H} {P : H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (h : S.toClosedSubmodule.IsBoundedModularData J P U) : U = S.modularGroup :=
  (h.unique S.isBoundedModularData).2.2
