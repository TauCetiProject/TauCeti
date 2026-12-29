/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import Mathlib.CategoryTheory.Simple

import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Subquotient reachability in exact module categories

An object `Y` is action-reachable from `X` when it has a chosen subquotient presentation
inside `A ⊙ₗ X` for some acting object `A`. Reachability is reflexive, and over a rigid
monoidal category it is transitive.

Let `M` be an exact module category over a rigid monoidal category `C` with enough projectives,
and suppose that the functor `actionRight C Y` preserves epimorphisms. Then `Y` is reachable from
`X` if and only if `Y` is a quotient of an action object `A ⊙ₗ X`. If moreover `X` is simple and
`Y` is nonzero, then `X` is reachable from `Y`. When `actionRight C m` preserves epimorphisms for
every simple object `m`, reachability is therefore an equivalence relation on simple objects.

## Main definitions and results

* `TauCeti.ActionReachable`: subquotient reachability through the action.
* `TauCeti.ActionReachable.iff_exists_epi`: reachability is being a quotient of an action
  object.
* `TauCeti.ActionReachable.trans` and `TauCeti.ActionReachable.symm`.
* `TauCeti.simpleActionReachabilitySetoid`: the equivalence relation on simple objects.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Lemma 7.6.6, printed page 139.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction C M]

/-- `Y` is reachable from `X` if it has a subquotient presentation in an action object. -/
def ActionReachable (X Y : M) : Prop :=
  ∃ A : C, Nonempty (SubquotientPresentation (A ⊙ₗ X) Y)

variable {C}

/-- The defining characterization of `ActionReachable`. -/
theorem ActionReachable.iff_exists_presentation {X Y : M} :
    ActionReachable C X Y ↔ ∃ A : C, Nonempty (SubquotientPresentation (A ⊙ₗ X) Y) :=
  (Iff.rfl)

/-- An epimorphism from an action object supplies the full subquotient presentation. -/
theorem ActionReachable.of_epi {X Y : M} (A : C) (f : A ⊙ₗ X ⟶ Y) [Epi f] :
    ActionReachable C X Y :=
  ⟨A, ⟨SubquotientPresentation.ofEpiTop f⟩⟩

/-- A monomorphism into an action object supplies a subquotient presentation. -/
theorem ActionReachable.of_mono {X Y : M} (A : C) (f : Y ⟶ A ⊙ₗ X) [Mono f] :
    ActionReachable C X Y :=
  ⟨A, ⟨SubquotientPresentation.ofMono f⟩⟩

/-- Isomorphic objects are reachable from each other. -/
theorem _root_.CategoryTheory.Iso.actionReachable {X Y : M} (e : X ≅ Y) :
    ActionReachable C X Y :=
  ActionReachable.of_epi (𝟙_ C) ((λₗ X).hom ≫ e.hom)

namespace ActionReachable

variable {X Y Z : M}

/-- Every object is reachable from itself. -/
@[simp]
theorem refl (X : M) : ActionReachable C X X := (Iso.refl X).actionReachable

variable [RigidCategory C] [EnoughProjectives C] [IsExactModule C M]
  [(MonoidalLeftAction.actionRight C Y).PreservesEpimorphisms]

/-- In an exact module, an object with a subquotient presentation in `A ⊙ₗ X` is a quotient of
an action object `B ⊙ₗ X`, provided that `actionRight C Y` preserves epimorphisms. -/
theorem exists_epi_of_presentation (A : C) (Q : SubquotientPresentation (A ⊙ₗ X) Y) :
    ∃ (B : C) (f : B ⊙ₗ X ⟶ Y), Epi f := by
  -- `P ⊙ₗ Y ⟶ Y` is an epimorphism from a projective `P`; acting by `P` splits the
  -- inclusion of the presentation.
  obtain ⟨P, p, hP, -, hp⟩ := IsExactModule.exists_epi_actionObj (C := C) Y
  have : IsSplitMono (P ⊴ₗ Q.Z.arrow) :=
    IsExactModule.isSplitMono_actionHomRight P Q.Z.arrow
  have : Epi (P ⊴ₗ Q.π) := (MonoidalLeftAction.actionLeft M P).map_epi Q.π
  exact ⟨P ⊗ A, (αₗ P A X).hom ≫ retraction (P ⊴ₗ Q.Z.arrow) ≫ P ⊴ₗ Q.π ≫ p,
    inferInstance⟩

/-- In an exact module, `Y` is reachable from `X` if and only if it is a quotient of an action
object `A ⊙ₗ X`, provided that `actionRight C Y` preserves epimorphisms. -/
theorem iff_exists_epi : ActionReachable C X Y ↔
    ∃ (A : C) (f : A ⊙ₗ X ⟶ Y), Epi f := by
  constructor
  · rintro ⟨A, ⟨Q⟩⟩
    exact exists_epi_of_presentation A Q
  · rintro ⟨A, f, hf⟩
    exact of_epi A f

/-- Epimorphisms witnessing two reachability steps, together with an epimorphism witnessing the
composite step: the action associator followed by `B ⊴ₗ f` and `g`. -/
theorem exists_epi_comp [(MonoidalLeftAction.actionRight C Z).PreservesEpimorphisms]
    (hXY : ActionReachable C X Y) (hYZ : ActionReachable C Y Z) :
    ∃ (A B : C) (f : A ⊙ₗ X ⟶ Y) (g : B ⊙ₗ Y ⟶ Z),
      Epi f ∧ Epi g ∧ Epi ((αₗ B A X).hom ≫ B ⊴ₗ f ≫ g) := by
  obtain ⟨A, f, hf⟩ := iff_exists_epi.mp hXY
  obtain ⟨B, g, hg⟩ := iff_exists_epi.mp hYZ
  have : Epi (B ⊴ₗ f) := (MonoidalLeftAction.actionLeft M B).map_epi f
  exact ⟨A, B, f, g, hf, hg, inferInstance⟩

omit [EnoughProjectives C] [IsExactModule C M]
  [(MonoidalLeftAction.actionRight C Y).PreservesEpimorphisms] in
/-- Over a rigid monoidal category, reachability is transitive. -/
theorem trans (hXY : ActionReachable C X Y) (hYZ : ActionReachable C Y Z) :
    ActionReachable C X Z := by
  -- Act by `B` on the presentation of `Y` in `A ⊙ₗ X` and compose with the presentation of
  -- `Z` in `B ⊙ₗ Y`, reassociating through the action associator.
  obtain ⟨A, ⟨Q⟩⟩ := hXY
  obtain ⟨B, ⟨R⟩⟩ := hYZ
  have : Mono (B ⊴ₗ Q.Z.arrow) := (MonoidalLeftAction.actionLeft M B).map_mono Q.Z.arrow
  have : Epi (B ⊴ₗ Q.π) := (MonoidalLeftAction.actionLeft M B).map_epi Q.π
  let S : SubquotientPresentation ((B ⊗ A) ⊙ₗ X) (B ⊙ₗ Y) :=
    (SubquotientPresentation.ofMono ((B ⊴ₗ Q.Z.arrow) ≫ (αₗ B A X).inv)).trans
      (SubquotientPresentation.ofEpiTop (B ⊴ₗ Q.π))
  exact ⟨B ⊗ A, ⟨S.trans R⟩⟩

/-- In an exact module, if `Y` is reachable from a simple object `X` and `Y` is nonzero, then
`X` is reachable from `Y`, provided that `actionRight C Y` preserves epimorphisms. -/
theorem symm [Simple X] (h : ActionReachable C X Y) (hY : ¬IsZero Y) :
    ActionReachable C Y X := by
  -- The adjunction transpose `X ⟶ ᘁA ⊙ₗ Y` of a nonzero epimorphism `A ⊙ₗ X ⟶ Y` is nonzero,
  -- hence a monomorphism out of the simple object `X`.
  obtain ⟨A, f, hf⟩ := iff_exists_epi.mp h
  let adj := MonoidalLeftAction.actionLeftAdjunction (M := M) (ᘁA) A
  have hf0 : f ≠ 0 := fun h0 ↦ hY (IsZero.of_epi_eq_zero f h0)
  let g : X ⟶ (ᘁA) ⊙ₗ Y := adj.homAddEquiv X Y f
  have hg0 : g ≠ 0 := ((adj.homAddEquiv X Y).map_ne_zero_iff).mpr hf0
  have : Mono g := mono_of_ne_zero_from_simple hg0
  exact of_mono (ᘁA) g

end ActionReachable

variable (C)

/-- The subquotient reachability equivalence relation on simple objects of an exact module.
Its quotient identifies all simple objects in each action component, including isomorphic ones. -/
def simpleActionReachabilitySetoid [RigidCategory C] [EnoughProjectives C]
    [IsExactModule C M]
    [hepi : ∀ (m : M) [Simple m], (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    Setoid {X : M // Simple X} where
  r X Y := ActionReachable C X.val Y.val
  iseqv := ⟨fun X ↦ ActionReachable.refl X.val,
    fun {X Y} h ↦ by
      have := X.property
      have := Y.property
      exact h.symm (Simple.not_isZero _),
    fun {_ _ _} h h' ↦ h.trans h'⟩

/-- Two simple objects are related by `simpleActionReachabilitySetoid` exactly when they are
action-reachable. -/
@[simp]
theorem simpleActionReachabilitySetoid_r_iff [RigidCategory C] [EnoughProjectives C]
    [IsExactModule C M]
    [hepi : ∀ (m : M) [Simple m], (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms]
    (X Y : {X : M // Simple X}) :
    (simpleActionReachabilitySetoid C (hepi := hepi)).r X Y ↔ ActionReachable C X.val Y.val :=
  (Iff.rfl)

end TauCeti
