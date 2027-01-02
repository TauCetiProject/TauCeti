/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeSheafSections

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.FreeYoneda

/-!
# Free abelian sheaves on universe-lifted representables

Let `C` be a site whose morphisms live in the universe `v`. Sheafification of presheaves of
abelian groups of the universe `v` need not exist on a large site. The constructions here instead
assume sheafification of presheaves of abelian groups of a universe `max w v`; choosing the
coefficient universe large enough (for instance, containing the universe of the objects of `C`)
provides it in the intended applications. Cohomology with coefficients in such universe-lifted
sheaves is computed as `Ext` out of the sheafified free abelian sheaf on the universe lift of a
representable presheaf, `ℤ[ULift (yoneda.obj U)]`.

This file records the universal property of that free sheaf: morphisms out of it into an abelian
sheaf `F` are the sections of `F` over `U`, naturally in `U` and in `F`. In degree zero this
identifies `Ext` from the free sheaf on `U` with the sections over `U`. It is the
universe-lifted counterpart of `TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv` and
`TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv`, which treat values in the morphism
universe `v` of the site. The universal property is the specialisation, to the free-forgetful
adjunction of abelian groups, of `CategoryTheory.Adjunction.uliftFreeYonedaSectionsAddEquiv`,
which composes the sheafification adjunction, the coefficient adjunction, and Mathlib's
`CategoryTheory.uliftYonedaEquiv` in place of the Yoneda equivalence.

## Main declarations

* `TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor J`: the functor `U ↦ ℤ[ULift (yoneda U)]`
  into abelian sheaves of the universe `max w v`;
* `TauCeti.CategoryTheory.uliftFreeYonedaSheafSectionsEquiv`: morphisms out of `ℤ[ULift (yoneda U)]`
  are sections over `U`, with naturality in `U` and in the coefficient sheaf; as a corepresentation
  of the functor of sections this is `uliftFreeYonedaSheafCorepresentableBy`;
* `TauCeti.CategoryTheory.uliftFreeYonedaSheafSections J`: the same equivalences together with their
  naturality as a `TauCeti.CategoryTheory.FreeSheafSections`;
* `TauCeti.CategoryTheory.isZero_uliftFreeYonedaSheaf_of_bot_mem`: the free sheaf on an object
  covered by the empty sieve is zero;
* `TauCeti.CategoryTheory.mono_uliftFreeYonedaSheafFunctor_map`: a monomorphism of site objects
  induces a monomorphism of free sheaves;
* `TauCeti.CategoryTheory.extZeroUliftFreeYonedaSheafEquiv`: degree-zero `Ext` out of
  `ℤ[ULift (yoneda U)]` is the group of sections over `U`, again naturally in both variables;
* `CategoryTheory.Sheaf.uliftCohomologyPresheaf`: the cohomology presheaf
  `V ↦ Extⁿ(ℤ[ULift (yoneda V)], F)`, functorial in `F` as
  `CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor`.
-/

public section

open CategoryTheory Limits Opposite

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

noncomputable section

section Sections

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

/-- The sheafification of the free abelian presheaf on the universe lift of `yoneda.obj U`,
functorial in `U`. Its values are abelian groups of the universe `max w v`.

The body is exposed so that the characteristic lemmas of `uliftFreeYonedaSheafSectionsEquiv`,
which pass through the sheafification adjunction at the presheaf it sheafifies, can be stated. -/
@[expose]
def uliftFreeYonedaSheafFunctor : C ⥤ _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v} :=
  uliftYoneda.{w} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J AddCommGrpCat.{max w v}

/-- Morphisms from the free abelian sheaf on the universe-lifted representable presheaf of `U`
to an abelian sheaf `F` are additively equivalent to the sections of `F` over `U`. This is
`CategoryTheory.Adjunction.uliftFreeYonedaSectionsAddEquiv` for the free-forgetful adjunction of
abelian groups. -/
def uliftFreeYonedaSheafSectionsEquiv (U : C)
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) :
    ((uliftFreeYonedaSheafFunctor.{w} J).obj U ⟶ F) ≃+ F.obj.obj (op U) :=
  AddCommGrpCat.adj.uliftFreeYonedaSectionsAddEquiv (A := 𝟭 AddCommGrpCat) J U F

/-- The equivalence `uliftFreeYonedaSheafSectionsEquiv` evaluates the composite of the
sheafification and free-forgetful adjunctions at the canonical element `ULift.up (𝟙 U)`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_apply (U : C)
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v})
    (f : (uliftFreeYonedaSheafFunctor.{w} J).obj U ⟶ F) :
    uliftFreeYonedaSheafSectionsEquiv J U F f =
      uliftYonedaEquiv (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _)
        ((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv _ _ f)) :=
  (AddCommGrpCat.adj.uliftFreeYonedaSectionsAddEquiv_apply (A := 𝟭 AddCommGrpCat) J U F f).trans
    (AddCommGrpCat.adj.uliftFreeYonedaSectionsEquiv_apply J U F f)

/-- The equivalence `uliftFreeYonedaSheafSectionsEquiv` is natural in the coefficient sheaf. -/
@[simp]
lemma uliftFreeYonedaSheafSectionsEquiv_naturality_right {U : C}
    {F G : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}}
    (f : (uliftFreeYonedaSheafFunctor.{w} J).obj U ⟶ F) (g : F ⟶ G) :
    uliftFreeYonedaSheafSectionsEquiv J U G (f ≫ g) =
      g.hom.app (op U) (uliftFreeYonedaSheafSectionsEquiv J U F f) :=
  AddCommGrpCat.adj.uliftFreeYonedaSectionsAddEquiv_naturality_right
    (A := 𝟭 AddCommGrpCat) J f g

/-- The equivalence `uliftFreeYonedaSheafSectionsEquiv` is natural in the object of the site:
precomposing with the map induced by `i : U ⟶ V` is restricting sections along `i`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_naturality_left {U V : C} (i : U ⟶ V)
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v})
    (f : (uliftFreeYonedaSheafFunctor.{w} J).obj V ⟶ F) :
    uliftFreeYonedaSheafSectionsEquiv J U F ((uliftFreeYonedaSheafFunctor.{w} J).map i ≫ f) =
      F.obj.map i.op (uliftFreeYonedaSheafSectionsEquiv J V F f) :=
  AddCommGrpCat.adj.uliftFreeYonedaSectionsAddEquiv_naturality_left
    (A := 𝟭 AddCommGrpCat) J i F f

/-- Morphisms out of the free abelian sheaves on universe-lifted representable presheaves are
sections, naturally: the equivalences `uliftFreeYonedaSheafSectionsEquiv`. -/
def uliftFreeYonedaSheafSections : FreeSheafSections (uliftFreeYonedaSheafFunctor.{w} J) where
  equiv := uliftFreeYonedaSheafSectionsEquiv J
  equiv_map_comp i _ f := uliftFreeYonedaSheafSectionsEquiv_naturality_left J i _ f
  equiv_comp f g := uliftFreeYonedaSheafSectionsEquiv_naturality_right J f g

@[simp]
lemma uliftFreeYonedaSheafSections_equiv (U : C)
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) :
    (uliftFreeYonedaSheafSections.{w} J).equiv U F = uliftFreeYonedaSheafSectionsEquiv J U F :=
  (rfl)

/-- The inverse of `uliftFreeYonedaSheafSectionsEquiv` is natural in the coefficient sheaf. -/
@[simp]
lemma uliftFreeYonedaSheafSectionsEquiv_symm_naturality_right {U : C}
    {F G : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}} (s : F.obj.obj (op U))
    (g : F ⟶ G) :
    (uliftFreeYonedaSheafSectionsEquiv J U F).symm s ≫ g =
      (uliftFreeYonedaSheafSectionsEquiv J U G).symm (g.hom.app (op U) s) := by
  rw [AddEquiv.eq_symm_apply, uliftFreeYonedaSheafSectionsEquiv_naturality_right,
    AddEquiv.apply_symm_apply]

/-- A morphism sending a section on `U` to the restriction of a section on `V` induces the
same map out of the free sheaf on `U` as precomposition along `i`. -/
lemma uliftFreeYonedaSheafSectionsEquiv_symm_comp_eq_map_comp {U V : C} (i : U ⟶ V)
    {F G : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}} (g : F ⟶ G)
    (q : F.obj.obj (op U)) (p : G.obj.obj (op V))
    (hq : g.hom.app (op U) q = G.obj.map i.op p) :
    (uliftFreeYonedaSheafSectionsEquiv J U F).symm q ≫ g =
      (uliftFreeYonedaSheafFunctor.{w} J).map i ≫
        (uliftFreeYonedaSheafSectionsEquiv J V G).symm p := by
  apply (uliftFreeYonedaSheafSectionsEquiv J U G).injective
  rw [uliftFreeYonedaSheafSectionsEquiv_naturality_left]
  simpa only [uliftFreeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply]
    using hq

/-- The free abelian sheaf on an object `U` corepresents the sections over `U`. -/
def uliftFreeYonedaSheafCorepresentableBy (U : C) :
    ((sheafSections J AddCommGrpCat.{max w v}).obj (op U) ⋙ forget AddCommGrpCat).CorepresentableBy
      ((uliftFreeYonedaSheafFunctor.{w} J).obj U) :=
  (uliftFreeYonedaSheafSections.{w} J).sheafSectionsCorepresentableBy U

/-- The bijection of `uliftFreeYonedaSheafCorepresentableBy` is
`uliftFreeYonedaSheafSectionsEquiv`. -/
lemma uliftFreeYonedaSheafCorepresentableBy_homEquiv (U : C)
    {F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}}
    (f : (uliftFreeYonedaSheafFunctor.{w} J).obj U ⟶ F) :
    (uliftFreeYonedaSheafCorepresentableBy J U).homEquiv f =
      uliftFreeYonedaSheafSectionsEquiv J U F f := by
  rw [uliftFreeYonedaSheafCorepresentableBy,
    FreeSheafSections.sheafSectionsCorepresentableBy_homEquiv_apply,
    uliftFreeYonedaSheafSections_equiv]

/-- The free abelian sheaf on an object `U` covered by the empty sieve is zero: morphisms out of it
are the sections over `U` of a sheaf, and these are trivial. -/
lemma isZero_uliftFreeYonedaSheaf_of_bot_mem {U : C} (hU : ⊥ ∈ J U) :
    IsZero ((uliftFreeYonedaSheafFunctor.{w} J).obj U) := by
  refine (IsZero.iff_id_eq_zero _).2 ((uliftFreeYonedaSheafSectionsEquiv J U _).injective ?_)
  have := AddCommGrpCat.subsingleton_of_isZero
    (Sheaf.isTerminalOfBotCover ((uliftFreeYonedaSheafFunctor.{w} J).obj U) U hU).isZero
  exact Subsingleton.elim _ _

end Sections

section Mono

variable [HasSheafify J AddCommGrpCat.{max w v}]

/-- A monomorphism of site objects induces a monomorphism between the corresponding free abelian
sheaves on universe-lifted representables. -/
instance mono_uliftFreeYonedaSheafFunctor_map {U V : C} (i : U ⟶ V) [Mono i] :
    Mono ((uliftFreeYonedaSheafFunctor.{w} J).map i) := by
  dsimp only [uliftFreeYonedaSheafFunctor, Functor.comp_map]
  infer_instance

end Mono

section Ext

variable {J} [HasSheafify J AddCommGrpCat.{max w v}]
  [HasExt.{w'} (_root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v})]

/-- Degree-zero `Ext` out of the free abelian sheaf on the universe-lifted representable presheaf
of `U` is the group of sections over `U`. -/
def extZeroUliftFreeYonedaSheafEquiv (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v})
    (U : C) :
    Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F 0 ≃+ F.obj.obj (op U) :=
  Abelian.Ext.addEquiv₀.trans (uliftFreeYonedaSheafSectionsEquiv J U F)

/-- The degree-zero identification sends a class to the section corresponding to the morphism
it represents. -/
lemma extZeroUliftFreeYonedaSheafEquiv_apply
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) (U : C)
    (x : Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F 0) :
    extZeroUliftFreeYonedaSheafEquiv F U x =
      uliftFreeYonedaSheafSectionsEquiv J U F (Abelian.Ext.addEquiv₀ x) :=
  (rfl)

/-- The degree-zero class of a section is the `Ext` class of the corresponding morphism. -/
lemma extZeroUliftFreeYonedaSheafEquiv_symm_apply
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) (U : C) (s : F.obj.obj (op U)) :
    (extZeroUliftFreeYonedaSheafEquiv.{w'} F U).symm s =
      Abelian.Ext.mk₀ ((uliftFreeYonedaSheafSectionsEquiv J U F).symm s) :=
  (AddEquiv.symm_trans_apply _ _ s).trans (Abelian.Ext.addEquiv₀_symm_apply _)

/-- The degree-zero identification commutes with restriction along a morphism of the site. -/
@[simp]
lemma extZeroUliftFreeYonedaSheafEquiv_naturality_left
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) {U V : C} (i : U ⟶ V)
    (x : Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F 0) :
    extZeroUliftFreeYonedaSheafEquiv F U
        ((Abelian.Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map i)).comp x (zero_add 0)) =
      F.obj.map i.op (extZeroUliftFreeYonedaSheafEquiv F V x) := by
  rw [extZeroUliftFreeYonedaSheafEquiv_apply, ext_addEquiv₀_mk₀_comp,
    uliftFreeYonedaSheafSectionsEquiv_naturality_left, extZeroUliftFreeYonedaSheafEquiv_apply]

/-- The degree-zero identification commutes with morphisms of coefficient sheaves. -/
@[simp]
lemma extZeroUliftFreeYonedaSheafEquiv_naturality_right
    {F G : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}} (g : F ⟶ G) (U : C)
    (x : Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj U) F 0) :
    extZeroUliftFreeYonedaSheafEquiv G U (x.comp (Abelian.Ext.mk₀ g) (add_zero 0)) =
      g.hom.app (op U) (extZeroUliftFreeYonedaSheafEquiv F U x) := by
  rw [extZeroUliftFreeYonedaSheafEquiv_apply, ext_addEquiv₀_comp_mk₀,
    uliftFreeYonedaSheafSectionsEquiv_naturality_right, extZeroUliftFreeYonedaSheafEquiv_apply]

/-- The cohomology presheaf `V ↦ Hⁿ(V, F) = Extⁿ(ℤ[ULift (yoneda.obj V)], F)` of an abelian sheaf
`F` with values in `AddCommGrpCat.{max w v}`. A morphism `f : U ⟶ V` acts by precomposition with
the map of free sheaves `ℤ[ULift (yoneda.obj U)] ⟶ ℤ[ULift (yoneda.obj V)]`. This is the model of
Mathlib's `CategoryTheory.Sheaf.cohomologyPresheaf` for universe-lifted coefficients.

Its values are `Ext` groups by definition, as for `AlgebraicGeometry.Scheme.fppfCohomology`, so that
classes are elements of the presheaf; the body is exposed for this reason. -/
@[expose]
def _root_.CategoryTheory.Sheaf.uliftCohomologyPresheaf
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  (uliftFreeYonedaSheafFunctor.{w} J).op ⋙ (Abelian.extFunctor.{w'} n).flip.obj F

/-- The value of `CategoryTheory.Sheaf.uliftCohomologyPresheaf` at `V` is
`Extⁿ(ℤ[ULift (yoneda.obj V)], F)`. -/
@[simp]
lemma _root_.CategoryTheory.Sheaf.uliftCohomologyPresheaf_obj
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) (V : Cᵒᵖ) :
    (F.uliftCohomologyPresheaf.{w'} n).obj V =
      AddCommGrpCat.of (Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n) :=
  (rfl)

/-- Restriction in `CategoryTheory.Sheaf.uliftCohomologyPresheaf` along `f : U ⟶ V` is
precomposition with the map of free sheaves induced by `f`. -/
@[simp]
lemma _root_.CategoryTheory.Sheaf.uliftCohomologyPresheaf_map_apply
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) {U V : C} (f : U ⟶ V)
    (x : Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj V) F n) :
    (F.uliftCohomologyPresheaf.{w'} n).map f.op x =
      (Abelian.Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map f)).comp x (zero_add n) :=
  (rfl)

variable (J) in
/-- The cohomology presheaves `F.uliftCohomologyPresheaf n`, functorial in the coefficient sheaf
`F`: a morphism `F ⟶ G` acts by postcomposition. This is the model of Mathlib's
`CategoryTheory.Sheaf.cohomologyPresheafFunctor` for universe-lifted coefficients. -/
@[expose]
def _root_.CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor (n : ℕ) :
    _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v} ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  (Abelian.extFunctor.{w'} n).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (uliftFreeYonedaSheafFunctor.{w} J).op

/-- The value of `CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor` at `F` is
`F.uliftCohomologyPresheaf n`. -/
@[simp]
lemma _root_.CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor_obj (n : ℕ)
    (F : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}) :
    (Sheaf.uliftCohomologyPresheafFunctor.{w'} J n).obj F = F.uliftCohomologyPresheaf.{w'} n :=
  (rfl)

/-- A morphism of coefficient sheaves acts on `CategoryTheory.Sheaf.uliftCohomologyPresheaf` by
postcomposition. -/
@[simp]
lemma _root_.CategoryTheory.Sheaf.uliftCohomologyPresheafFunctor_map_app_apply (n : ℕ)
    {F G : _root_.CategoryTheory.Sheaf J AddCommGrpCat.{max w v}} (φ : F ⟶ G) (V : Cᵒᵖ)
    (x : Abelian.Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.unop) F n) :
    ((Sheaf.uliftCohomologyPresheafFunctor.{w'} J n).map φ).app V x =
      x.comp (Abelian.Ext.mk₀ φ) (add_zero n) :=
  (rfl)

end Ext

end

end CategoryTheory

end TauCeti
