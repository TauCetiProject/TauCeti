/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.Global.InfinityType.EmbeddingCharacter
import TauCeti.NumberTheory.NumberField.Global.RayClass.WeakApproximation

/-!
# Recovering the infinity type from ray-principal ideals

A formula for the ideal character on generators congruent to one modulo the finite
conductor determines the full infinity type, including the real sign parities.
This gives a converse to
`HeckeCharacter.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv`.
The inverse appears because the product of the finite and infinite components on a
principal idele is one. We use density at infinity, then test one infinite place at a time.
-/

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

namespace HeckeCharacter

/-- Equality of the products on the conductor ray determines each local component. -/
private theorem infiniteComponent_eq_of_prod_eq (χ : HeckeCharacter K)
    (d : ∀ w : InfinitePlace K, w.Completionˣ →ₜ* ℂˣ)
    (h : ∀ (x : Kˣ), IsCongrOne χ.conductorModulus x →
      (∏ w, χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x)) =
        ∏ w, d w (Units.map (algebraMap K w.Completion).toMonoidHom x))
    (w : InfinitePlace K) : χ.infiniteComponent w = d w := by
  classical
  have heq : (fun z : ∀ v : InfinitePlace K, v.Completionˣ ↦ ∏ v, χ.infiniteComponent v (z v)) =
      (fun z : ∀ v : InfinitePlace K, v.Completionˣ ↦ ∏ v, d v (z v)) :=
    (χ.conductorModulus.denseRange_embedding_isCongrOne χ.conductorModulus_infinitePart).equalizer
      (continuous_finsetProd _ fun v _ ↦
        (χ.infiniteComponent v).continuous.comp (continuous_apply v))
      (continuous_finsetProd _ fun v _ ↦ (d v).continuous.comp (continuous_apply v))
      (funext fun x ↦ h x.val (mem_congruenceSubgroup.mp x.property))
  apply ContinuousMonoidHom.ext
  intro z
  have hz := congrFun heq (Pi.mulSingle w z)
  rw [Finset.prod_eq_single_of_mem w (Finset.mem_univ _),
    Finset.prod_eq_single_of_mem w (Finset.mem_univ _), Pi.mulSingle_eq_same] at hz
  · exact hz
  all_goals
    intro v _ hv
    rw [Pi.mulSingle_eq_of_ne hv, map_one]

/-- The values on ray-principal ideals characterize an algebraic infinity type.
The embedding exponents in the ideal values are the negatives of those in the archimedean
character. -/
public theorem infinityType_eq_toContinuous_iff_idealCharacter {χ : HeckeCharacter K}
    {n : AlgebraicInfinityType K} :
    χ.infinityType = n.toContinuous ↔
      ∀ (x : Kˣ) (hx : IsCongrOne χ.conductorModulus x),
        χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
          (n.embeddingCharacter x)⁻¹ := by
  classical
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · apply χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv n _ x hx
    · exact fun w hw ↦ (hw (by rw [h])).elim
    · simp [h, ContinuousInfinityType.agreesOnIdentityComponent_iff]
  let d (w : InfinitePlace K) : w.Completionˣ →ₜ* ℂˣ :=
    if hw : w.IsReal then
      (realUnitsCharacter (n.toContinuous.realExponent ⟨w, hw⟩)
        (n.toContinuous.realParity ⟨w, hw⟩)).comp
          (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hw)).toContinuousMonoidHom
    else
      let v := (⟨w, not_isReal_iff_isComplex.mp hw⟩ : {v : InfinitePlace K // v.IsComplex})
      (complexUnitsCharacter (n.toContinuous.complexExponent v)
        (n.toContinuous.complexAngularFrequency v)).comp
          (Units.mapContinuousMulEquiv
            (continuousMulEquivComplexOfIsComplex v.property)).toContinuousMonoidHom
  have hd : ∀ w, χ.infiniteComponent w = d w := by
    apply χ.infiniteComponent_eq_of_prod_eq d
    intro x hx
    have he := h x hx
    rw [idealCharacter_apply_toPrincipalIdeal χ x hx, inv_inj,
      n.embeddingCharacter_eq_prod_real_mul_prod_complex] at he
    rw [he, prod_eq_prod_mul_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ ?_)
      (Finset.prod_congr rfl fun w _ ↦ ?_)
    · simp only [d, dite_eq_left w.property, ContinuousMonoidHom.coe_comp, Function.comp_apply]
      congr 1
      exact Units.ext (by simp [algebraMap_apply_eq_coe])
    · simp only [d, dite_eq_right (not_isReal_iff_isComplex.mpr w.property),
        ContinuousMonoidHom.coe_comp, Function.comp_apply]
      congr 1
      exact Units.ext (by simp [algebraMap_apply_eq_coe])
  refine infinityType_eq_iff.mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · ext z : 1
    rw [realComponent_apply, hd]
    simp only [d, dite_eq_left w.property, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.apply_symm_apply]
  · ext z : 1
    rw [complexComponent_apply, hd]
    simp only [d, dite_eq_right (not_isReal_iff_isComplex.mpr w.property),
      ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMulEquiv.apply_symm_apply]

end HeckeCharacter
end TauCeti.GlobalNumberFields
