/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Stackification over an object covered only by its maximal sieve

Let `U` be an object of a site `(C, J)` whose only covering sieve is the maximal one. Then the
unit `toStackificationOfPseudofunctor J F` of the associated stack of an arbitrary
category-valued pseudofunctor `F` is an equivalence on the fibres over `U`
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

section Stackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w v', max (w + 1) u v v' u'})
  [∀ U : C, HasSheafify (J.over U) (Type (max w v'))]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type (max w v'))]
  {U : C}
  (hU : ∀ S ∈ J U, S = ⊤)

include hU

/-- If every covering sieve of `U` is maximal, the unit of the associated stack is bijective on
morphisms between objects over `U`. -/
theorem toStackificationOfPseudofunctor_app_map_bijective (M N : F.obj (.mk (op U))) :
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
      stackificationOfPseudofunctorPresheafHomIso_toSheafify]
    exact (StrongTrans.mapPullHom_map (η := η) φ (𝟙 U)).symm
  obtain ⟨_, _⟩ := ((J.over U).W_iff_isLocallyBijective _).1
    ((J.over U).W_toSheafify (F.presheafHom M N))
  have hU' := (J.forall_mem_over_mk_id_eq_top_iff U).2 hU
  have hsh : Function.Bijective ((toSheafify (J.over U) (F.presheafHom M N)).app T) :=
    ⟨Presheaf.injective_app_of_isLocallyInjective _ _ hU',
      Presheaf.surjective_app_of_isLocallySurjective _ _ hU'⟩
  have hbij : Function.Bijective (e.hom.app T ∘ (toSheafify (J.over U) (F.presheafHom M N)).app T ∘
      F.presheafHomObjHomEquiv) :=
    ((isIso_iff_bijective (e.hom.app T)).1 inferInstance).comp
      (hsh.comp F.presheafHomObjHomEquiv.bijective)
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
    (toStackificationOfPseudofunctor_app_map_bijective.{w, v', u'} J F hU M N).1⟩
  full := ⟨fun {M N} ↦
    (toStackificationOfPseudofunctor_app_map_bijective.{w, v', u'} J F hU M N).2⟩
  essSurj := ⟨fun A ↦ (exists_iso_toStackificationOfPseudofunctor_app_obj.{w, v', u'} J F hU A).elim
    fun M e ↦ ⟨M, e⟩⟩

end Stackification

end TauCeti.Stack
