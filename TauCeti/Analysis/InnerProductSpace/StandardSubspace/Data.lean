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
admits such a triple, given by `StandardSubspace.modularConjugation` and the spectral group
of `ContinuousLinearMap.exists_unitaryGroup_regularized`.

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
        P = (2 : ℝ)⁻¹ • S.toClosedSubmodule.projectionSum ∧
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
    rw [hp, smul_apply, projectionSum_apply]
  · rintro ⟨S, rfl, rfl, rfl, hu⟩
    refine ⟨congrFun S.coe_modularConjugation, ?_, hu⟩
    intro v
    rw [smul_apply, projectionSum_apply]

namespace IsBoundedModularData

/-- The three identities determine the conjugation, the resolvent and every modular unitary. -/
public theorem unique {J' : H ≃ₗᵢ⋆[ℂ] H} {P' : H →L[ℂ] H} {U' : ℝ → H ≃ₗᵢ[ℂ] H}
    (h : K.IsBoundedModularData J P U) (h' : K.IsBoundedModularData J' P' U') :
    J = J' ∧ P = P' ∧ U = U' := by
  obtain ⟨S, rfl, rfl, rfl, hu⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  obtain ⟨T, e, rfl, rfl, hu'⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h'
  obtain rfl := StandardSubspace.toClosedSubmodule_inj.mp e
  refine ⟨rfl, rfl, ?_⟩
  funext t
  apply DFunLike.coe_injective
  apply T.denseRange_half_projectionSum_mul_one_sub.equalizer (U t).continuous (U' t).continuous
  funext v
  simp only [Function.comp_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hu, hu']

/-- The regularized family is a strongly continuous unitary group given by the Borel phase. -/
public theorem unitaryGroup (h : K.IsBoundedModularData J P U) :
    (∀ v, U 0 v = v) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (∀ v, Continuous (fun t => U t v)) ∧
      ∃ hp : IsSelfAdjoint P,
        let : IsStarNormal P := hp.isStarNormal
        ∀ t v, U t v = P.borelCalculus (P.borelPhase t) v := by
  obtain ⟨S, hs, hj, he, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  have hp : IsSelfAdjoint P := by
    rw [he]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      S.toClosedSubmodule.projectionSum_nonneg.isSelfAdjoint
  let := hp.isStarNormal
  obtain ⟨V, zero, add, cont, reg, phase⟩ := P.exists_unitaryGroup_regularized
  have hv : K.IsBoundedModularData J P V :=
    isBoundedModularData_iff_exists_standardSubspace.mpr ⟨S, hs, hj, he, reg⟩
  rw [(h.unique hv).2.2]
  exact ⟨zero, add, cont, hp, phase⟩

/-- Both the conjugation and the modular unitaries fix the intersection of the subspace
and its symplectic complement pointwise. -/
public theorem fixed_of_mem_symplComp (h : K.IsBoundedModularData J P U) {x : H}
    (hx : x ∈ K) (hy : x ∈ K.symplComp) : J x = x ∧ ∀ t, U t x = x := by
  obtain ⟨S, rfl, rfl, he, _⟩ := isBoundedModularData_iff_exists_standardSubspace.mp h
  refine ⟨S.modularConjugation_eq_self_of_mem_symplComp hx hy, ?_⟩
  intro t
  obtain ⟨_, _, _, hp, phase⟩ := h.unitaryGroup
  let := hp.isStarNormal
  have half : P x = (2 : ℂ)⁻¹ • x := by
    rw [he, smul_apply, S.toClosedSubmodule.projectionSum_eq_self_of_mem_symplComp hx hy]
    rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [phase]
  refine Eq.trans (P.borelCalculus_apply_of_apply_eq_smul half _ ?_) (one_smul ℂ x)
  intro z hz
  rw [ContinuousLinearMap.borelPhase_apply, hz]
  norm_num

end IsBoundedModularData
end ClosedSubmodule

/-- Every standard real subspace has a unique triple of bounded modular data. -/
public theorem StandardSubspace.existsUnique_boundedModularData (S : StandardSubspace H) :
    ∃! d : (H ≃ₗᵢ⋆[ℂ] H) × (H →L[ℂ] H) × (ℝ → H ≃ₗᵢ[ℂ] H),
      S.toClosedSubmodule.IsBoundedModularData d.1 d.2.1 d.2.2 := by
  let K := S.toClosedSubmodule
  let P := (2 : ℝ)⁻¹ • K.projectionSum
  have hp : IsSelfAdjoint P :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) K.projectionSum_nonneg.isSelfAdjoint
  let := hp.isStarNormal
  obtain ⟨U, _, _, _, hu, _⟩ := P.exists_unitaryGroup_regularized
  have h : K.IsBoundedModularData S.modularConjugation P U :=
    isBoundedModularData_iff_exists_standardSubspace.mpr ⟨S, rfl, rfl, rfl, hu⟩
  refine ⟨⟨S.modularConjugation, P, U⟩, h, ?_⟩
  rintro ⟨J', P', U'⟩ h'
  obtain ⟨hj, hp', hu'⟩ := h'.unique h
  exact Prod.ext hj (Prod.ext hp' hu')
