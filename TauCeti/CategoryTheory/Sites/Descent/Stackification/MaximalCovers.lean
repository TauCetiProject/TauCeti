/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor

/-!
# Stackification over an object covered only by its maximal sieve

Let `U` be an object of a site `(C, J)` whose only covering sieve is the maximal one. Then
sheafification of presheaves of types does not change the sections over `U`
(`TauCeti.Stack.bijective_toSheafify_app_of_forall_eq_top`), and the unit of the associated
stack `toStackificationOfPseudofunctor J F` of an arbitrary category-valued pseudofunctor `F` is
an equivalence on the fibres over `U`
(`TauCeti.Stack.isEquivalence_toStackificationOfPseudofunctor_app`).
No prestack or groupoid hypothesis is imposed on `F`: the fibre of the associated stack over `U`
is the original fibre `F(U)`, even when `F(U)` is not a groupoid. On a one-point space, the whole
space is such an object of the site of open subsets.

## References

* [Stacks Project, Lemma 8.8.1 (02ZN)](https://stacks.math.columbia.edu/tag/02ZN)
-/

public section

noncomputable section

universe w v' u' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack

section Sheafify

variable {D : Type*} [Category* D] (K : GrothendieckTopology D)

/-- If every covering sieve of `X` is maximal, sheafification does not change the sections of a
presheaf of types over `X`. -/
theorem bijective_toSheafify_app_of_forall_eq_top [HasSheafify K (Type w)]
    [K.WEqualsLocallyBijective (Type w)] (P : Dᵒᵖ ⥤ Type w) {X : D} (hX : ∀ S ∈ K X, S = ⊤) :
    Function.Bijective ((toSheafify K P).app (op X)) := by
  obtain ⟨hinj, hsurj⟩ := (K.W_iff_isLocallyBijective _).1 (K.W_toSheafify P)
  refine ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
  · have hmem : Presheaf.equalizerSieve (F := P) (X := op X) x y (𝟙 X) := by
      rw [hX _ (Presheaf.equalizerSieve_mem K (toSheafify K P) x y h)]
      trivial
    simpa using hmem
  · have hmem : Presheaf.imageSieve (toSheafify K P) s (𝟙 X) := by
      rw [hX _ (Presheaf.imageSieve_mem K (toSheafify K P) s)]
      trivial
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, by simpa using ht⟩

end Sheafify

/-- If every covering sieve of `U` is maximal, so is every covering sieve of `Over.mk (𝟙 U)` for
the topology `J.over U`. -/
theorem over_forall_eq_top {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}
    (hU : ∀ S ∈ J U, S = ⊤) : ∀ S ∈ (J.over U) (Over.mk (𝟙 U)), S = ⊤ := fun _ hS ↦
  (Sieve.overEquiv _).injective
    ((hU _ hS).trans (Sieve.overEquiv (Over.mk (𝟙 U))).map_top.symm)

section Stackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w v', max (w + 1) u v v' u'})
  [∀ U : C, HasSheafify (J.over U) (Type (max w v'))]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type (max w v'))]
  {U : C}

/-- The unit of the associated stack on the fibres over `U` sends `(𝟙 U)^* φ` to `(𝟙 U)^*` of
its image. -/
private lemma mapPullHom_map_id {M N : F.obj (.mk (op U))} (φ : M ⟶ N) :
    (toStackificationOfPseudofunctor.{w, v', u'} J F).mapPullHom
        ((F.map (𝟙 U).op.toLoc).toFunctor.map φ) =
      ((stackificationOfPseudofunctor.{w} J F).map (𝟙 U).op.toLoc).toFunctor.map
        (((toStackificationOfPseudofunctor.{w, v', u'} J F).app (.mk (op U))).toFunctor.map φ) := by
  rw [StrongTrans.mapPullHom_def]
  exact NatIso.naturality_1
    (Cat.Hom.toNatIso ((toStackificationOfPseudofunctor.{w, v', u'} J F).naturality
      (𝟙 U).op.toLoc)) φ

variable (hU : ∀ S ∈ J U, S = ⊤)
include hU

/-- If every covering sieve of `U` is maximal, the unit of the associated stack is bijective on
morphisms between objects over `U`. -/
theorem bijective_toStackificationOfPseudofunctor_app_map (M N : F.obj (.mk (op U))) :
    Function.Bijective (((toStackificationOfPseudofunctor.{w, v', u'} J F).app
      (.mk (op U))).toFunctor.map (X := M) (Y := N)) := by
  let η := toStackificationOfPseudofunctor.{w, v', u'} J F
  let e := stackificationOfPseudofunctorPresheafHomIso.{w, v', u'} J F M N
  let T : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  have hcomp : (stackificationOfPseudofunctor.{w} J F).presheafHomObjHomEquiv ∘
      (η.app (.mk (op U))).toFunctor.map (X := M) (Y := N) =
        e.hom.app T ∘ (toSheafify (J.over U) (F.presheafHom M N)).app T ∘
          F.presheafHomObjHomEquiv := by
    funext φ
    simp only [Function.comp_apply]
    rw [presheafHomObjHomEquiv_eq_map, presheafHomObjHomEquiv_eq_map,
      stackificationOfPseudofunctorPresheafHomIso_toSheafify, mapPullHom_map_id]
  have hbij : Function.Bijective (e.hom.app T ∘ (toSheafify (J.over U) (F.presheafHom M N)).app T ∘
      F.presheafHomObjHomEquiv) :=
    ((isIso_iff_bijective (e.hom.app T)).1 inferInstance).comp
      ((bijective_toSheafify_app_of_forall_eq_top _ _ (over_forall_eq_top hU)).comp
        F.presheafHomObjHomEquiv.bijective)
  rw [← hcomp] at hbij
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1 hbij

/-- If every covering sieve of `U` is maximal, every object of the associated stack over `U` is
isomorphic to the image of an object of `F` over `U`. -/
theorem exists_iso_toStackificationOfPseudofunctor_app_obj
    (A : (stackificationOfPseudofunctor.{w} J F).obj (.mk (op U))) :
    ∃ M : F.obj (.mk (op U)), Nonempty (((toStackificationOfPseudofunctor.{w, v', u'} J F).app
      (.mk (op U))).toFunctor.obj M ≅ A) := by
  obtain ⟨R, hR, h⟩ := StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := toStackificationOfPseudofunctor.{w, v', u'} J F) (J := J) A
  have h1 : R (𝟙 U) := by
    rw [hU R hR]
    trivial
  obtain ⟨M, ⟨e⟩⟩ := h (𝟙 U) h1
  exact ⟨M, ⟨e ≪≫ (Cat.Hom.toNatIso
    ((stackificationOfPseudofunctor.{w} J F).mapId (.mk (op U)))).app A⟩⟩

/-- **Stackification over an object covered only by its maximal sieve.** If every covering
sieve of `U` is maximal, the unit of the associated stack of an arbitrary pseudofunctor `F` is
an equivalence `F(U) ≌ (stackification F)(U)`. -/
theorem isEquivalence_toStackificationOfPseudofunctor_app :
    ((toStackificationOfPseudofunctor.{w, v', u'} J F).app
      (.mk (op U))).toFunctor.IsEquivalence where
  faithful := ⟨fun {M N} ↦
    (bijective_toStackificationOfPseudofunctor_app_map.{w, v', u'} J F hU M N).1⟩
  full := ⟨fun {M N} ↦
    (bijective_toStackificationOfPseudofunctor_app_map.{w, v', u'} J F hU M N).2⟩
  essSurj := ⟨fun A ↦ (exists_iso_toStackificationOfPseudofunctor_app_obj.{w, v', u'} J F hU A).elim
    fun M e ↦ ⟨M, e⟩⟩

end Stackification

end TauCeti.Stack
