/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.Global.InfinityType.Complex
import TauCeti.NumberTheory.NumberField.Global.RayClass.WeakApproximation

/-!
# Recovering the infinity type from ray-principal ideals

Over a totally complex field, a formula for the ideal character on generators congruent
to one determines the full infinity type. This gives a converse to
`HeckeCharacter.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv`.
The inverse appears because the product of the finite and infinite components on a
principal idele is one. We use density at infinity, then test one complex place at a time.
-/

open NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

namespace HeckeCharacter

/-- On a totally complex field, the values on ray-principal ideals characterize an
algebraic infinity type. The embedding exponents in the ideal values are the negatives
of those in the archimedean character. -/
public theorem infinityType_eq_toContinuous_iff_idealCharacter {χ : HeckeCharacter K}
    {n : AlgebraicInfinityType K} :
    χ.infinityType = n.toContinuous ↔
      ∀ (x : Kˣ) (hx : IsCongrOne χ.conductorModulus x),
        χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
          (n.embeddingCharacter x)⁻¹ := by
  classical
  constructor
  · intro h x hx
    apply χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv n _ x hx
    · exact fun w hw ↦ (hw (by rw [h])).elim
    · simp [h, ContinuousInfinityType.agreesOnIdentityComponent_iff]
  intro h
  let c (w : InfinitePlace K) := χ.complexComponent ⟨w, IsTotallyComplex.isComplex w⟩
  let d (w : InfinitePlace K) :=
    complexUnitsCharacter (n.toContinuous.complexExponent ⟨w, IsTotallyComplex.isComplex w⟩)
      (n.toContinuous.complexAngularFrequency ⟨w, IsTotallyComplex.isComplex w⟩)
  have heq : (fun z : InfinitePlace K → ℂˣ ↦ ∏ w, c w (z w)) =
      (fun z : InfinitePlace K → ℂˣ ↦ ∏ w, d w (z w)) := by
    refine χ.conductorModulus.denseRange_embedding_isCongrOne.equalizer
      (continuous_finsetProd _ fun w _ ↦ (c w).continuous.comp (continuous_apply w))
      (continuous_finsetProd _ fun w _ ↦ (d w).continuous.comp (continuous_apply w)) ?_
    funext x
    have hx := h x.val (mem_congruenceSubgroup.mp x.property)
    rw [idealCharacter_apply_toPrincipalIdeal χ x.val (mem_congruenceSubgroup.mp x.property),
      inv_inj, AlgebraicInfinityType.embeddingCharacter_eq_prod_complexUnitsCharacter] at hx
    refine Eq.trans (Finset.prod_congr rfl fun w _ ↦ ?_) hx
    exact (χ.infiniteComponent_map_algebraMap_eq_complexComponent
      ⟨w, IsTotallyComplex.isComplex w⟩ x.val).symm
  refine infinityType_eq_iff.mpr ⟨fun w ↦
    (not_isReal_of_isTotallyComplex w.val w.property).elim, fun w ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro z
  have hz := congrFun heq (Pi.mulSingle w.val z)
  rw [Finset.prod_eq_single_of_mem w.val (Finset.mem_univ _),
    Finset.prod_eq_single_of_mem w.val (Finset.mem_univ _), Pi.mulSingle_eq_same] at hz
  · exact hz
  all_goals
    intro v _ hv
    rw [Pi.mulSingle_eq_of_ne hv, map_one]

end HeckeCharacter
end TauCeti.GlobalNumberFields
