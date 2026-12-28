/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import Mathlib.CategoryTheory.Simple

/-!
# Subquotient reachability in exact module categories

An object `Y` is action-reachable from `X` when it has a chosen subquotient presentation
inside `A ⊙ₗ X` for some acting object `A`. In an exact module over a rigid category with
enough projectives, this is equivalent to being a quotient of an action object. The
conversion uses the splitting obtained by acting on the presentation's inclusion with
a projective object covering the unit. On simple objects the relation is symmetric by
the action adjunction, and hence defines a setoid.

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

namespace ActionReachable

variable {C} {X Y Z : M}

/-- An epimorphism from an action object supplies the full subquotient presentation. -/
theorem of_epi (A : C) (f : A ⊙ₗ X ⟶ Y) [Epi f] : ActionReachable C X Y :=
  ⟨A, ⟨SubquotientPresentation.ofEpiTop f⟩⟩

/-- A monomorphism into an action object supplies a subquotient presentation. -/
theorem of_mono (A : C) (f : Y ⟶ A ⊙ₗ X) [Mono f] : ActionReachable C X Y :=
  ⟨A, ⟨SubquotientPresentation.ofMono f⟩⟩

/-- Isomorphic objects are reachable, using the action unitor and the given isomorphism. -/
theorem of_iso (e : X ≅ Y) : ActionReachable C X Y :=
  of_epi (𝟙_ C) ((λₗ X).hom ≫ e.hom)

/-- Reachability is reflexive without an exactness or rigidity hypothesis. -/
theorem refl (X : M) : ActionReachable C X X := of_iso (Iso.refl X)

variable [RigidCategory C] [EnoughProjectives C] [IsExactModule C M]
  [(MonoidalLeftAction.actionRight C Y).PreservesEpimorphisms]

/-- Acting on the inclusion of a subquotient presentation by a projective cover of the unit
splits it, giving an epimorphism from an action object onto the presented object. -/
theorem exists_epi_of_presentation (A : C) (Q : SubquotientPresentation (A ⊙ₗ X) Y) :
    ∃ (B : C) (f : B ⊙ₗ X ⟶ Y), Epi f := by
  let P := Projective.over (𝟙_ C)
  have : Projective P := inferInstance
  have : IsSplitMono (P ⊴ₗ Q.Z.arrow) :=
    IsExactModule.isSplitMono_actionHomRight P Q.Z.arrow
  have : Epi (P ⊴ₗ Q.π) := (MonoidalLeftAction.actionLeft M P).map_epi Q.π
  have : Epi (Projective.π (𝟙_ C) ⊵ₗ Y) :=
    (MonoidalLeftAction.actionRight C Y).map_epi (Projective.π (𝟙_ C))
  exact ⟨P ⊗ A, (αₗ P A X).hom ≫ retraction (P ⊴ₗ Q.Z.arrow) ≫
    P ⊴ₗ Q.π ≫ (Projective.π (𝟙_ C) ⊵ₗ Y) ≫ (λₗ Y).hom, inferInstance⟩

/-- In an exact module, subquotient reachability is equivalent to the existence of an
epimorphism from an action object, for arbitrary objects of the module category. -/
theorem iff_exists_epi : ActionReachable C X Y ↔
    ∃ (A : C) (f : A ⊙ₗ X ⟶ Y), Epi f := by
  constructor
  · rintro ⟨A, ⟨Q⟩⟩
    exact exists_epi_of_presentation A Q
  · rintro ⟨A, f, hf⟩
    exact of_epi A f

/-- Epi witnesses for two reachable steps compose by acting on the first epimorphism
and using the action associator; the two original epimorphisms are retained. -/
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
/-- Mapping the two arrows of a presentation by an action functor and composing
presentations proves transitivity through the action associator. Exactness of the module
and enough projectives are unnecessary for this direction. -/
theorem trans (hXY : ActionReachable C X Y) (hYZ : ActionReachable C Y Z) :
    ActionReachable C X Z := by
  obtain ⟨A, ⟨Q⟩⟩ := hXY
  obtain ⟨B, ⟨R⟩⟩ := hYZ
  have : Mono (B ⊴ₗ Q.Z.arrow) := (MonoidalLeftAction.actionLeft M B).map_mono Q.Z.arrow
  have : Epi (B ⊴ₗ Q.π) := (MonoidalLeftAction.actionLeft M B).map_epi Q.π
  let S : SubquotientPresentation ((B ⊗ A) ⊙ₗ X) (B ⊙ₗ Y) :=
    (SubquotientPresentation.ofMono ((B ⊴ₗ Q.Z.arrow) ≫ (αₗ B A X).inv)).trans
      (SubquotientPresentation.ofEpiTop (B ⊴ₗ Q.π))
  exact ⟨B ⊗ A, ⟨S.trans R⟩⟩

/-- A nonzero epi to a simple object has a nonzero adjunction transpose; if its source
object is simple, this transpose is mono and witnesses reverse reachability. -/
theorem symm [Simple X] [Simple Y] (h : ActionReachable C X Y) :
    ActionReachable C Y X := by
  obtain ⟨A, f, hf⟩ := iff_exists_epi.mp h
  let adj := MonoidalLeftAction.actionLeftAdjunction (M := M) (ᘁA) A
  let g : X ⟶ (ᘁA) ⊙ₗ Y := adj.homEquiv X Y f
  have hf0 : f ≠ 0 := by
    intro h0
    exact (id_ne_zero Y) ((IsZero.iff_id_eq_zero Y).mp (IsZero.of_epi_eq_zero f h0))
  have hg0 : g ≠ 0 := by
    intro h0
    apply hf0
    apply (adj.homEquiv X Y).injective
    calc
      adj.homEquiv X Y f = 0 := h0
      _ = adj.homEquiv X Y 0 := by
        rw [Adjunction.homEquiv_apply]
        change 0 = adj.unit.app X ≫ (MonoidalLeftAction.actionLeft M (ᘁA)).map 0
        rw [(MonoidalLeftAction.actionLeft M (ᘁA)).map_zero, comp_zero]
  have : Mono g := mono_of_ne_zero_from_simple hg0
  exact of_mono (ᘁA) g

end ActionReachable

/-- The subquotient reachability equivalence relation on simple objects of an exact module.
Its quotient identifies all simple objects in each action component, including isomorphic ones. -/
def simpleActionReachabilitySetoid [RigidCategory C] [EnoughProjectives C]
    [IsExactModule C M]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).PreservesEpimorphisms] :
    Setoid {X : M // Simple X} where
  r X Y := ActionReachable C X.val Y.val
  iseqv := ⟨fun X ↦ ActionReachable.refl X.val,
    fun {X Y} h ↦ by
      have := X.property
      have := Y.property
      exact h.symm,
    fun {_ _ _} h h' ↦ h.trans h'⟩

end TauCeti
