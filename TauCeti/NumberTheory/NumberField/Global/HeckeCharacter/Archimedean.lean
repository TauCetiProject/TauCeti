/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.Global.RayClass.Approximation
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Recovering the infinity type from principal ray ideals

For a totally imaginary field, the embedding monomial describing the ideal character
on principal ray ideals determines the entire infinity type. Its exponents have the opposite
sign to the idelic exponents. This gives a converse to
`idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv` without assuming algebraicity.

The comparison groups conjugate embeddings by place as in
`coe_prod_infiniteComponent_eq_embeddingCharacter_mul_sign`. Weak approximation allows each
complex component to vary independently while the generator stays congruent to one at
the conductor primes.
-/

public section

open NumberField InfinitePlace InfinitePlace.Completion

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

private theorem prod_complexUnitsCharacter_eq_embeddingCharacter (n : AlgebraicInfinityType K)
    (x : Kˣ) :
    ∏ w : InfinitePlace K, complexUnitsCharacter
      ((AlgebraicInfinityType.toContinuous n).complexExponent ⟨w, IsTotallyComplex.isComplex w⟩)
      ((AlgebraicInfinityType.toContinuous n).complexAngularFrequency
        ⟨w, IsTotallyComplex.isComplex w⟩)
      (Units.map w.embedding.toMonoidHom x) = n.embeddingCharacter x := by
  classical
  apply Units.ext
  rw [Units.coe_prod, AlgebraicInfinityType.coe_embeddingCharacter_apply,
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hf : (Finset.univ.filter fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_insert,
      Finset.coe_singleton] using w.setOf_mk_eq
  have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h ↦
    IsTotallyComplex.complexEmbedding_not_isReal _ (ComplexEmbedding.isReal_iff.mpr h.symm)
  rw [hf, Finset.prod_pair hne]
  simpa [ComplexEmbedding.conjugate_coe_eq] using
    coe_complexUnitsCharacter_intCast (n w.embedding)
      (n (ComplexEmbedding.conjugate w.embedding)) (Units.map w.embedding.toMonoidHom x)

/-- **The principal ray law determines the infinity type.** Over a totally imaginary
field a Hecke character has idelic infinity type `n` exactly when its ideal character
on generators congruent to one is the inverse of the monomial of `n`. -/
theorem infinityType_eq_toContinuous_iff_idealCharacter {χ : HeckeCharacter K}
    (n : AlgebraicInfinityType K) :
    χ.infinityType = AlgebraicInfinityType.toContinuous n ↔
      ∀ (x : Kˣ) (hx : IsCongrOne χ.conductorModulus x),
        χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
          (n.embeddingCharacter x)⁻¹ := by
  classical
  refine ⟨fun h x hx ↦ χ.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv n
    (by rw [ContinuousInfinityType.agreesOnIdentityComponent_iff, h]; simp) x hx
    (fun w ↦ (not_isReal_of_isTotallyComplex _ w.property).elim), fun h ↦ ?_⟩
  let t := AlgebraicInfinityType.toContinuous n
  let e (w : InfinitePlace K) := Units.mapContinuousMulEquiv
    (continuousMulEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
  let ψ (w : InfinitePlace K) : w.Completionˣ →ₜ* ℂˣ :=
    (complexUnitsCharacter (t.complexExponent ⟨w, IsTotallyComplex.isComplex w⟩)
      (t.complexAngularFrequency ⟨w, IsTotallyComplex.isComplex w⟩)).comp
        (e w).toContinuousMonoidHom
  have he (x : Kˣ) (w : InfinitePlace K) :
      e w (Units.map (algebraMap K w.Completion).toMonoidHom x) =
        Units.map w.embedding.toMonoidHom x :=
    Units.ext (by simp [e, algebraMap_apply_eq_coe])
  -- The principal ray law compares the two products on a dense subgroup.
  have hprod : (fun a : ∀ w : InfinitePlace K, w.Completionˣ ↦
      ∏ w, χ.infiniteComponent w (a w)) = fun a ↦ ∏ w, ψ w (a w) := by
    apply (denseRange_congruenceSubgroup χ.conductorModulus_infinitePart).equalizer
      (by fun_prop) (by fun_prop)
    funext x
    have hx := h x (mem_congruenceSubgroup.mp x.property)
    rw [χ.idealCharacter_apply_toPrincipalIdeal x (mem_congruenceSubgroup.mp x.property),
      inv_inj, ← prod_complexUnitsCharacter_eq_embeddingCharacter] at hx
    simpa only [Function.comp_apply, ψ, ContinuousMonoidHom.coe_comp,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, he, t] using hx
  refine infinityType_eq_iff.mpr
    ⟨fun w ↦ (not_isReal_of_isTotallyComplex _ w.property).elim, fun w ↦ ?_⟩
  apply ContinuousMonoidHom.ext
  intro z
  -- Evaluate at a tuple supported at a single place to recover its local character.
  have hs (f : ∀ v : InfinitePlace K, v.Completionˣ →ₜ* ℂˣ) (u : w.val.Completionˣ) :
      ∏ v, f v (Pi.mulSingle (M := fun i : InfinitePlace K ↦ i.Completionˣ) w.val u v) =
        f w.val u := by
    rw [Finset.prod_eq_single_of_mem w.val (Finset.mem_univ _) fun v _ hv ↦
      by rw [Pi.mulSingle_eq_of_ne hv, map_one], Pi.mulSingle_eq_same]
  have hp := congrFun hprod (Pi.mulSingle w.val ((e w.val).symm z))
  rw [hs, hs] at hp
  simp only [ψ, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom,
    ContinuousMulEquiv.apply_symm_apply] at hp
  rw [complexComponent_apply]
  exact hp

open scoped Classical in
/-- Over a totally imaginary field the principal ray law for an embedding is equivalent
to the idelic exponent `-1` at that embedding and zero elsewhere. -/
theorem infinityType_eq_neg_single_iff (ι : K →+* ℂ) (φ : HeckeCharacter K) :
    φ.infinityType = AlgebraicInfinityType.toContinuous (-Pi.single ι 1) ↔
      ∀ (x : Kˣ) (hx : IsCongrOne φ.conductorModulus x),
        (φ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ : ℂ) =
          ι x := by
  rw [infinityType_eq_toContinuous_iff_idealCharacter]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [AlgebraicInfinityType.embeddingCharacter_neg, inv_apply, inv_inv, Units.ext_iff,
    AlgebraicInfinityType.coe_embeddingCharacter_apply, Finset.prod_eq_single_of_mem ι
      (Finset.mem_univ _)]
  · simp
  · intro σ _ hσ
    simp [Pi.single_eq_of_ne hσ]

end TauCeti.GlobalNumberFields.HeckeCharacter
