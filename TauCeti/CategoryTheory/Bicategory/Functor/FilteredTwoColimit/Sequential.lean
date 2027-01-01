/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Strict

/-!
# The 2-colimit of a sequence of categories

For categories `C n` and functors `T n : C n ⥤ C (n + 1)`, this file specializes the filtered
2-colimit to the strict diagram `ℕ ⥤ Cat` given by `CategoryTheory.Functor.ofSequence`. It gives
the stage functors, their comparisons at successor steps, and the description of objects and
morphisms of the 2-colimit at the stages. Categories of this form include Kottwitz's category of
isocrystals of a global field, a colimit of representation categories along inflation.

## Main definitions

* `TauCeti.CategoryTheory.SequentialColimit`: the 2-colimit of a sequence of categories.
* `TauCeti.CategoryTheory.SequentialColimit.transition`: the composite `C i ⥤ C j` for `i ≤ j`.
* `TauCeti.CategoryTheory.SequentialColimit.ι`: the stage functors.
* `TauCeti.CategoryTheory.SequentialColimit.ιSuccIso`: the isomorphism `T n ⋙ ι (n + 1) ≅ ι n`.

## Main results

* `TauCeti.CategoryTheory.SequentialColimit.faithful_ι`,
  `TauCeti.CategoryTheory.SequentialColimit.full_ι`: the stage functors are faithful, respectively
  full, if all functors `T n` are.
* `TauCeti.CategoryTheory.SequentialColimit.exists_iso_ι_obj`,
  `TauCeti.CategoryTheory.SequentialColimit.exists_ι_map`: objects are isomorphic to objects of a
  stage, and morphisms between objects of stages come from a later stage.
* `TauCeti.CategoryTheory.SequentialColimit.ι_map_eq_ι_map_iff`: equality of morphisms of a stage
  in the 2-colimit.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.
-/

public section

universe v' u'

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory

variable {C : ℕ → Type u'} [∀ n, Category.{v'} (C n)] (T : ∀ n, C n ⥤ C (n + 1))

/-- The strict diagram `ℕ ⥤ Cat` of a sequence of functors `T n : C n ⥤ C (n + 1)`. -/
-- The body is exposed: the statements below identify the stages of the diagram with the `C n`.
@[expose, implicit_reducible]
def sequentialDiagram : ℕ ⥤ Cat.{v', u'} :=
  Functor.ofSequence (X := fun n ↦ Cat.of (C n)) fun n ↦ (T n).toCatHom

/-- The 2-colimit of a sequence of categories `C n` along functors `T n : C n ⥤ C (n + 1)`. -/
-- An `abbrev`, so that the instances and lemmas of `FilteredTwoColimit` apply to it.
abbrev SequentialColimit : Type u' :=
  FilteredTwoColimit (sequentialDiagram T).toPseudofunctor'

namespace SequentialColimit

/-- The transition functor `C i ⥤ C j` for `i ≤ j`, the composite of the functors `T n`. -/
def transition {i j : ℕ} (h : i ≤ j) : C i ⥤ C j :=
  ((sequentialDiagram T).map (homOfLE h)).toFunctor

/-- The transition functor is the value of the diagram `sequentialDiagram`. -/
theorem transition_def {i j : ℕ} (h : i ≤ j) :
    transition T h = ((sequentialDiagram T).map (homOfLE h)).toFunctor :=
  (rfl)

/-- The transition functor from a stage to itself is the identity. -/
@[simp]
theorem transition_self (i : ℕ) : transition T (le_refl i) = 𝟭 (C i) :=
  congrArg Cat.Hom.toFunctor ((sequentialDiagram T).map_id i)

/-- The transition functor of one step is the given functor. -/
@[simp]
theorem transition_succ (i : ℕ) : transition T (Nat.le_succ i) = T i :=
  congrArg Cat.Hom.toFunctor
    (Functor.ofSequence_map_homOfLE_succ (X := fun n ↦ Cat.of (C n)) (fun n ↦ (T n).toCatHom) i)

/-- The transition functors compose. -/
theorem transition_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    transition T (h.trans h') = transition T h ⋙ transition T h' :=
  congrArg Cat.Hom.toFunctor ((sequentialDiagram T).map_comp (homOfLE h) (homOfLE h'))

/-- A transition functor with one more step. -/
-- Not a `simp` lemma: the left side matches every transition into a successor.
theorem transition_le_succ {i j : ℕ} (h : i ≤ j) :
    transition T (Nat.le_succ_of_le h) = transition T h ⋙ T j := by
  rw [← transition_succ T j]
  exact transition_trans T h (Nat.le_succ j)

/-- A property of functors that holds for identities, for the functors `T n` and for composites
holds for all transition functors. -/
theorem transition_induction (P : ∀ {i j : ℕ}, (C i ⥤ C j) → Prop) (hid : ∀ i, P (𝟭 (C i)))
    (hcomp : ∀ {i j : ℕ} (G : C i ⥤ C j), P G → P (G ⋙ T j)) {i j : ℕ} (h : i ≤ j) :
    P (transition T h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact hid i
  | succ j h ih => rw [transition_le_succ T h]; exact hcomp _ ih

/-- The transition functors are faithful if the functors `T n` are. -/
instance faithful_transition [∀ n, (T n).Faithful] {i j : ℕ} (h : i ≤ j) :
    (transition T h).Faithful :=
  transition_induction T (fun G ↦ G.Faithful) (fun _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) h

/-- The transition functors are full if the functors `T n` are. -/
instance full_transition [∀ n, (T n).Full] {i j : ℕ} (h : i ≤ j) : (transition T h).Full :=
  transition_induction T (fun G ↦ G.Full) (fun _ ↦ inferInstance) (fun _ _ ↦ inferInstance) h

/-- The functor from the stage `n` to the 2-colimit. -/
noncomputable def ι (n : ℕ) : C n ⥤ SequentialColimit T :=
  FilteredTwoColimit.ι (sequentialDiagram T).toPseudofunctor' n

/-- The stage functor is the stage functor of the filtered 2-colimit. -/
theorem ι_def (n : ℕ) :
    ι T n = FilteredTwoColimit.ι (sequentialDiagram T).toPseudofunctor' n :=
  (rfl)

/-- The stage functors are compatible with the transition functors. -/
noncomputable def ιTransitionIso {i j : ℕ} (h : i ≤ j) : transition T h ⋙ ι T j ≅ ι T i :=
  FilteredTwoColimit.ιCompIso (F := (sequentialDiagram T).toPseudofunctor') (homOfLE h)

/-- The comparison of the stage functors at a successor step. -/
noncomputable def ιSuccIso (n : ℕ) : T n ⋙ ι T (n + 1) ≅ ι T n :=
  Functor.isoWhiskerRight (eqToIso (transition_succ T n).symm) (ι T (n + 1)) ≪≫
    ιTransitionIso T (Nat.le_succ n)

/-- The components of `ιTransitionIso` are canonical morphisms of the strict 2-colimit. -/
theorem isCanonical_ιTransitionIso_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    FilteredTwoColimit.IsCanonical ((ιTransitionIso T h).hom.app X) :=
  FilteredTwoColimit.isCanonical_ιCompIso_hom_app (K := sequentialDiagram T) (homOfLE h) X

/-- The components of `ιSuccIso` are those of `ιTransitionIso` for one step. -/
theorem ιSuccIso_hom_app (n : ℕ) (X : C n) :
    (ιSuccIso T n).hom.app X =
      (ι T (n + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T n).symm)) ≫
        (ιTransitionIso T (Nat.le_succ n)).hom.app X := by
  simp [ιSuccIso, eqToHom_app]

/-- The components of `ιSuccIso` are canonical morphisms of the strict 2-colimit. -/
theorem isCanonical_ιSuccIso_hom_app (n : ℕ) (X : C n) :
    FilteredTwoColimit.IsCanonical ((ιSuccIso T n).hom.app X) := by
  rw [ιSuccIso_hom_app]
  exact (FilteredTwoColimit.isCanonical_ι_map_eqToHom (K := sequentialDiagram T) _).comp
      (isCanonical_ιTransitionIso_hom_app T _ X)

/-- The comparison for the identity transition. -/
@[simp]
theorem ιTransitionIso_self_hom_app (i : ℕ) (X : C i) :
    (ιTransitionIso T (le_refl i)).hom.app X =
      (ι T i).map (eqToHom (congrArg (·.obj X) (transition_self T i))) :=
  (isCanonical_ιTransitionIso_hom_app T _ X).eq
    (FilteredTwoColimit.isCanonical_ι_map_eqToHom (K := sequentialDiagram T) _)

/-- The comparison for a transition with one more step. -/
theorem ιTransitionIso_le_succ_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    (ιTransitionIso T (Nat.le_succ_of_le h)).hom.app X =
      (ι T (j + 1)).map (eqToHom (congrArg (·.obj X) (transition_le_succ T h))) ≫
        (ιSuccIso T j).hom.app ((transition T h).obj X) ≫ (ιTransitionIso T h).hom.app X :=
  (isCanonical_ιTransitionIso_hom_app T _ X).eq
    ((FilteredTwoColimit.isCanonical_ι_map_eqToHom (K := sequentialDiagram T) _).comp
      ((isCanonical_ιSuccIso_hom_app T _ _).comp (isCanonical_ιTransitionIso_hom_app T h X)))

/-- The stage functors are faithful if the functors `T n` are. -/
instance faithful_ι [∀ n, (T n).Faithful] (n : ℕ) : (ι T n).Faithful :=
  FilteredTwoColimit.faithful_ι fun _ a ↦ faithful_transition T (leOfHom a)

/-- The stage functors are full if the functors `T n` are. -/
instance full_ι [∀ n, (T n).Full] (n : ℕ) : (ι T n).Full :=
  FilteredTwoColimit.full_ι fun _ a ↦ full_transition T (leOfHom a)

/-- Each object of the 2-colimit is isomorphic to an object of a stage. -/
theorem exists_iso_ι_obj (X : SequentialColimit T) :
    ∃ (n : ℕ) (Y : C n), Nonempty ((ι T n).obj Y ≅ X) :=
  ⟨X.stage, X.obj, ⟨Iso.refl _⟩⟩

/-- Each object of the 2-colimit comes from any sufficiently late stage. -/
theorem exists_forall_iso_ι_obj (X : SequentialColimit T) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ Y : C m, Nonempty ((ι T m).obj Y ≅ X) :=
  ⟨X.stage, fun _ h ↦ ⟨(transition T h).obj X.obj, ⟨(ιTransitionIso T h).app X.obj⟩⟩⟩

/-- Each morphism between objects of stages comes from every sufficiently late common stage. -/
theorem exists_forall_ι_map {i j : ℕ} {X : C i} {Y : C j} (f : (ι T i).obj X ⟶ (ι T j).obj Y) :
    ∃ k : ℕ, ∀ l, k ≤ l → ∀ (hi : i ≤ l) (hj : j ≤ l),
      ∃ φ : (transition T hi).obj X ⟶ (transition T hj).obj Y,
        f = (ιTransitionIso T hi).inv.app X ≫ (ι T l).map φ ≫
          (ιTransitionIso T hj).hom.app Y := by
  obtain ⟨k, a, b, φ, rfl⟩ := FilteredTwoColimit.exists_homMk f
  exact ⟨k, fun l h hi hj ↦ ⟨Pseudofunctor.pushHom φ (homOfLE h) (homOfLE hi) (homOfLE hj)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _),
    (FilteredTwoColimit.homMk_pushHom φ (homOfLE h) (homOfLE hi) (homOfLE hj) _ _).symm.trans
      (FilteredTwoColimit.homMk_eq_ιCompIso_comp _ _ _)⟩⟩

/-- Each morphism between objects of stages comes from a common later stage. -/
theorem exists_ι_map {i j : ℕ} {X : C i} {Y : C j} (f : (ι T i).obj X ⟶ (ι T j).obj Y) :
    ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k) (φ : (transition T hi).obj X ⟶ (transition T hj).obj Y),
      f = (ιTransitionIso T hi).inv.app X ≫ (ι T k).map φ ≫ (ιTransitionIso T hj).hom.app Y := by
  obtain ⟨k, hk⟩ := exists_forall_ι_map T f
  have hi : i ≤ max k (max i j) := (le_max_left i j).trans (le_max_right _ _)
  have hj : j ≤ max k (max i j) := (le_max_right i j).trans (le_max_right _ _)
  exact ⟨_, hi, hj, hk _ (le_max_left _ _) hi hj⟩

/-- Two morphisms of a stage have the same image exactly when they agree at a later stage. -/
theorem ι_map_eq_ι_map_iff {n : ℕ} {X Y : C n} {f g : X ⟶ Y} :
    (ι T n).map f = (ι T n).map g ↔
      ∃ (m : ℕ) (h : n ≤ m), (transition T h).map f = (transition T h).map g :=
  FilteredTwoColimit.ι_map_eq_ι_map_iff.trans
    ⟨fun ⟨m, a, h⟩ ↦ ⟨m, leOfHom a, h⟩, fun ⟨m, a, h⟩ ↦ ⟨m, homOfLE a, h⟩⟩

end SequentialColimit

end TauCeti.CategoryTheory
