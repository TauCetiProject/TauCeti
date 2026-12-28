/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Logic.Equiv.Option
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Epimorphisms, limits and colimits in indexed product categories

Splitting off a coordinate `i : I` via `Equiv.optionSubtypeNe` and
`CategoryTheory.Pi.optionEquivalence` identifies the evaluation functor
`Pi.eval C i : (∀ j, C j) ⥤ C i` with the composite of equivalences and `Prod.fst`.
Consequently, each `Pi.eval C i` preserves epimorphisms, limits and colimits of arbitrary size
without universe restrictions on the index type or diagram category (complementing
`Mathlib.CategoryTheory.Limits.Pi`), the evaluation functors are jointly faithful
(`CategoryTheory.Pi.jointlyFaithful_eval`), and epimorphisms in `∀ i, C i` are characterized
componentwise (`CategoryTheory.Pi.epi_iff`). The evaluation functors also jointly reflect colimits,
again without universe restrictions (`CategoryTheory.Limits.Cocone.isColimitOfPiEval`). So a diagram
in `∀ i, C i` has a colimit when all its components do
(`CategoryTheory.Pi.hasColimit_of_forall_hasColimit_comp_eval`), and a functor into `∀ i, C i`
preserves the colimits that all its components preserve
(`CategoryTheory.Functor.preservesColimitsOfShape_pi'`); so does a product of functors
(`CategoryTheory.Functor.preservesColimitsOfShape_pi`).
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits

namespace Pi

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

variable (C) in
/-- The evaluation functors out of an indexed product of categories are jointly faithful. -/
theorem jointlyFaithful_eval : JointlyFaithful (Pi.eval C) :=
  ⟨fun h ↦ funext h⟩

/-- Splitting off coordinate `i` writes `Pi.eval C i` as a composite of equivalences and
`Prod.fst`. The natural isomorphism is `CategoryTheory.Pi.evalIso`. -/
theorem optionSubtypeNe_comp_fst_eq_eval (i : I) :
    letI := Classical.decEq I
    ((Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse ⋙
        (Pi.optionEquivalence _).functor ⋙ Prod.fst _ _) ⋙
      (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor = Pi.eval C i := by
  have h {j k : I} (h : j = k) :
      Pi.eval C j ⋙ (Pi.eqToEquivalence C h).functor = Pi.eval C k := by
    subst h
    rfl
  rw [Pi.optionEquivalence_functor, Pi.equivalenceOfEquiv_inverse]
  -- What stands before the last functor is now `Pi.eval C (Equiv.optionSubtypeNe i none)` by
  -- definition of `Functor.pi'` and `Functor.prod'`. The unfolding is needed because Mathlib states
  -- this only up to isomorphism (`Functor.pi'CompEval`, `Functor.prod'CompFst`), while an equality
  -- describes the components of `evalIso` below.
  exact h _

/-- Splitting off coordinate `i` identifies `Pi.eval C i` with a composite of equivalences and
`Prod.fst`. -/
noncomputable def evalIso (i : I) :
    letI := Classical.decEq I
    ((Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse ⋙
        (Pi.optionEquivalence _).functor ⋙ Prod.fst _ _) ⋙
      (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor ≅ Pi.eval C i :=
  eqToIso (optionSubtypeNe_comp_fst_eq_eval i)

@[simp]
lemma evalIso_hom_app (i : I) (X : ∀ i, C i) :
    (evalIso i).hom.app X =
      eqToHom (Functor.congr_obj (optionSubtypeNe_comp_fst_eq_eval i) X) := by
  rw [evalIso, eqToIso.hom, eqToHom_app]

@[simp]
lemma evalIso_inv_app (i : I) (X : ∀ i, C i) :
    (evalIso i).inv.app X =
      eqToHom (Functor.congr_obj (optionSubtypeNe_comp_fst_eq_eval i) X).symm := by
  rw [evalIso, eqToIso.inv, eqToHom_app]

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves epimorphisms. -/
instance preservesEpimorphisms_eval (i : I) : (Pi.eval C i).PreservesEpimorphisms :=
  Functor.PreservesEpimorphisms.of_iso (evalIso i)

/-- A morphism in an indexed product of categories is an epimorphism if and only if each of its
components is an epimorphism. -/
theorem epi_iff {X Y : ∀ i, C i} (f : X ⟶ Y) : Epi f ↔ ∀ i, Epi (f i) :=
  (jointlyFaithful_eval C).jointlyReflectEpimorphisms.epi_iff f

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves limits of any size, with
no assumption that limits exist in the other factors. -/
instance preservesLimitsOfSize_eval (i : I) : PreservesLimitsOfSize.{v', u'} (Pi.eval C i) :=
  preservesLimits_of_natIso (evalIso i)

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves colimits of any size, with
no assumption that colimits exist in the other factors. -/
instance preservesColimitsOfSize_eval (i : I) : PreservesColimitsOfSize.{v', u'} (Pi.eval C i) :=
  preservesColimits_of_natIso (evalIso i)

end Pi

/-- The evaluation functors `Pi.eval C i` jointly reflect colimits: a cocone in an indexed product
of categories is a colimit as soon as each of its components is.

This follows Mathlib's `CategoryTheory.pi.coconeOfCoconeEvalIsColimit`, which assembles a colimit
cocone from a family of colimit cocones and puts the index type, the diagram category and the
morphisms in one universe. Here these universes are independent, and the hypothesis is about the
components `(Pi.eval C i).mapCocone c` of a given cocone `c`. -/
def Limits.Cocone.isColimitOfPiEval {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i} (c : Cocone F)
    (t : ∀ i, IsColimit ((Pi.eval C i).mapCocone c)) : IsColimit c where
  desc s i := (t i).desc ((Pi.eval C i).mapCocone s)
  fac s j := funext fun i ↦ (t i).fac ((Pi.eval C i).mapCocone s) j
  uniq s m w := funext fun i ↦
    (t i).uniq ((Pi.eval C i).mapCocone s) (m i) fun j ↦ congrFun (w j) i

namespace Pi

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i}

/-- Assemble componentwise cocones into a cocone in a product category. This is
`CategoryTheory.pi.coconeOfCoconeCompEval` from `Mathlib.CategoryTheory.Limits.Pi`, with the family
index and the diagram shape in independent universes. -/
@[expose] def coconeOfCoconeCompEval (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).ι.naturality f }

@[simp] lemma coconeOfCoconeCompEval_pt (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (i : I) :
    (coconeOfCoconeCompEval c).pt i = (c i).pt := rfl

@[simp] lemma coconeOfCoconeCompEval_ι_app (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coconeOfCoconeCompEval c).ι.app j i = (c i).ι.app j := rfl

/-- The cocone assembled from colimit cocones of all components is a colimit cocone. -/
def isColimitCoconeOfCoconeCompEval {c : ∀ i, Cocone (F ⋙ Pi.eval C i)}
    (hc : ∀ i, IsColimit (c i)) : IsColimit (coconeOfCoconeCompEval c) :=
  -- The component at `i` of the assembled cocone is by definition `c i`.
  (coconeOfCoconeCompEval c).isColimitOfPiEval hc

/-- A diagram in a product category has a colimit if each of its components does; the colimit is
computed componentwise, see `CategoryTheory.Limits.Cocone.isColimitOfPiEval`. This is
`CategoryTheory.pi.hasColimit_of_hasColimit_comp_eval` from `Mathlib.CategoryTheory.Limits.Pi`, with
the family index and the diagram shape in independent universes. -/
theorem hasColimit_of_forall_hasColimit_comp_eval [∀ i, HasColimit (F ⋙ Pi.eval C i)] :
    HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfCoconeCompEval fun _ => colimit.cocone _
      isColimit := isColimitCoconeOfCoconeCompEval fun _ => colimit.isColimit _ }

/-- A product of categories with colimits of shape `J` has such colimits. -/
instance hasColimitsOfShape {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (J : Type*) [Category* J] [∀ i, HasColimitsOfShape J (C i)] :
    HasColimitsOfShape J (∀ i, C i) :=
  ⟨fun _ => hasColimit_of_forall_hasColimit_comp_eval⟩

end Pi

/-- A functor into a product category preserves colimits of a given shape when every component
does. -/
instance Functor.preservesColimitsOfShape_pi' {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i)
    (J : Type*) [Category* J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi' F) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  -- By definition of `Functor.pi'`, component `i` of `(Functor.pi' F).mapCocone c` is
  -- `(F i).mapCocone c`.
  exact ⟨((Functor.pi' F).mapCocone c).isColimitOfPiEval fun i => isColimitOfPreserves (F i) hc⟩

/-- A product of functors that preserve colimits of a given shape preserves them as well. -/
instance Functor.preservesColimitsOfShape_pi {I : Type w} {C : I → Type u} {D : I → Type u'}
    [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)] (F : ∀ i, C i ⥤ D i)
    (J : Type*) [Category* J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi F) :=
  -- By definition `Functor.pi F` is the functor with components `Pi.eval C i ⋙ F i`.
  inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun i => Pi.eval C i ⋙ F i))

end CategoryTheory
