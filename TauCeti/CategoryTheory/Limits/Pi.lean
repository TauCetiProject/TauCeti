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
(`CategoryTheory.Functor.preservesColimitsOfShape_pi'`).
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

/-- Splitting off coordinate `i` identifies `Pi.eval C i` with a composite of equivalences and
`Prod.fst`. -/
noncomputable def evalIso (i : I) :
    letI := Classical.decEq I
    ((Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse ⋙
        (Pi.optionEquivalence _).functor ⋙ Prod.fst _ _) ⋙
      (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor ≅ Pi.eval C i :=
  letI := Classical.decEq I
  let e := Equiv.optionSubtypeNe i
  let h₁ : (Pi.optionEquivalence (fun k ↦ C (e k))).functor ⋙ Prod.fst _ _ ≅
      Pi.eval (fun k ↦ C (e k)) none :=
    eqToIso (congrArg (· ⋙ Prod.fst _ _) (Pi.optionEquivalence_functor _)) ≪≫
      Functor.prod'CompFst _ _
  let h₂ : (Pi.equivalenceOfEquiv C e).inverse ⋙ Pi.eval (fun k ↦ C (e k)) none ≅
      Pi.eval C (e none) :=
    eqToIso (congrArg (· ⋙ Pi.eval _ none) (Pi.equivalenceOfEquiv_inverse C e)) ≪≫
      Functor.pi'CompEval _ none
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ h₁ ≪≫ h₂) _ ≪≫
    Pi.evalCompEqToEquivalenceFunctor C (Equiv.optionSubtypeNe_none i)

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
@[expose] def coconeOfComponents (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).ι.naturality f }

@[simp] lemma coconeOfComponents_pt (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (i : I) :
    (coconeOfComponents c).pt i = (c i).pt := rfl

@[simp] lemma coconeOfComponents_ι_app (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coconeOfComponents c).ι.app j i = (c i).ι.app j := rfl

/-- A diagram in a product category has a colimit if each of its components does; the colimit is
computed componentwise, see `CategoryTheory.Limits.Cocone.isColimitOfPiEval`. This is
`CategoryTheory.pi.hasColimit_of_hasColimit_comp_eval` from `Mathlib.CategoryTheory.Limits.Pi`, with
the family index and the diagram shape in independent universes. -/
theorem hasColimit_of_forall_hasColimit_comp_eval [∀ i, HasColimit (F ⋙ Pi.eval C i)] :
    HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfComponents fun _ => colimit.cocone _
      -- The component at `i` of the assembled cocone is by definition the chosen cocone at `i`.
      isColimit := (coconeOfComponents _).isColimitOfPiEval fun _ => colimit.isColimit _ }

end Pi

/-- A functor into a product category preserves colimits of a given shape when every component
does. -/
instance Functor.preservesColimitsOfShape_pi' {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i)
    (J : Type*) [Category* J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi' F) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  exact ⟨((Functor.pi' F).mapCocone c).isColimitOfPiEval fun i => isColimitOfPreserves (F i) hc⟩

end CategoryTheory
