/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.OfSequence
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Strict

/-!
# The 2-colimit of a sequence of categories

For categories `C n` and functors `T n : C n ⥤ C (n + 1)`, this file specializes the filtered
2-colimit to the strict diagram `TauCeti.CategoryTheory.sequentialDiagram T`. It gives the stage
functors, their comparisons along the transition functors, and the description of objects and
morphisms of the 2-colimit at the stages. An example is the category of representations
of the Kottwitz gerbe of a global field `F`: the colimit, along inflation, of the categories of
representations of the gerbes of the finite Galois extensions of `F`.

## Main definitions

* `TauCeti.CategoryTheory.SequentialColimit`: the 2-colimit of a sequence of categories.
* `TauCeti.CategoryTheory.SequentialColimit.ι`: the stage functors.
* `TauCeti.CategoryTheory.SequentialColimit.ιTransitionIso`,
  `TauCeti.CategoryTheory.SequentialColimit.ιSuccIso`: the comparisons of the stage functors.

## Main results

* `TauCeti.CategoryTheory.SequentialColimit.faithful_ι_of_forall`,
  `TauCeti.CategoryTheory.SequentialColimit.full_ι_of_forall`: the stage functor at `n` is
  faithful, respectively full, if all functors `T k` with `n ≤ k` are.
* `TauCeti.CategoryTheory.SequentialColimit.exists_iso_ι_obj`,
  `TauCeti.CategoryTheory.SequentialColimit.exists_ι_map`: objects are isomorphic to objects of a
  stage, and morphisms between objects of stages come from a later stage.
* `TauCeti.CategoryTheory.SequentialColimit.ι_map_eq_ι_map_iff`: equality of morphisms of a stage
  in the 2-colimit.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, §5.3, equation (5.8), for the colimit
  of the categories of representations.
* R. Kottwitz, *B(G) for all local and global fields*, §10, for the colimit of pointed sets.
-/

public section

universe v' u'

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory

variable {C : ℕ → Type u'} [∀ n, Category.{v'} (C n)] (T : ∀ n, C n ⥤ C (n + 1))

/-- The 2-colimit of a sequence of categories `C n` along functors `T n : C n ⥤ C (n + 1)`. -/
-- An `abbrev`, so that the instances and lemmas of `FilteredTwoColimit` apply to it.
abbrev SequentialColimit : Type u' :=
  FilteredTwoColimit (sequentialDiagram T).toPseudofunctor'

namespace SequentialColimit

open sequentialDiagram

/-- The functor from the stage `n` to the 2-colimit. -/
-- Exposed, as `FilteredTwoColimit.ι`: the types of morphisms out of `(ι T n).obj X` mention the
-- stage and the object.
@[expose]
noncomputable def ι (n : ℕ) : C n ⥤ SequentialColimit T :=
  FilteredTwoColimit.ι (sequentialDiagram T).toPseudofunctor' n

/-- The stage functor is the stage functor of the filtered 2-colimit. -/
theorem ι_def (n : ℕ) :
    ι T n = FilteredTwoColimit.ι (sequentialDiagram T).toPseudofunctor' n :=
  (rfl)

/-- The stage functors are compatible with the transition functors. -/
noncomputable def ιTransitionIso {i j : ℕ} (h : i ≤ j) : transition T h ⋙ ι T j ≅ ι T i :=
  FilteredTwoColimit.ιCompIso (F := (sequentialDiagram T).toPseudofunctor') (homOfLE h)

/-- The comparison `ιTransitionIso` is the comparison of the filtered 2-colimit. -/
theorem ιTransitionIso_def {i j : ℕ} (h : i ≤ j) :
    ιTransitionIso T h =
      FilteredTwoColimit.ιCompIso (F := (sequentialDiagram T).toPseudofunctor') (homOfLE h) :=
  (rfl)

/-- The comparison of the stage functors at a successor step. -/
noncomputable def ιSuccIso (n : ℕ) : T n ⋙ ι T (n + 1) ≅ ι T n :=
  Functor.isoWhiskerRight (eqToIso (transition_succ T n).symm) (ι T (n + 1)) ≪≫
    ιTransitionIso T (Nat.le_succ n)

/-- The components of `ιTransitionIso` are canonical morphisms of the 2-colimit of the strict
diagram. -/
@[simp, grind ←]
theorem isCanonical_ιTransitionIso_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    FilteredTwoColimit.IsCanonical ((ιTransitionIso T h).hom.app X) :=
  FilteredTwoColimit.isCanonical_ιCompIso_hom_app (K := sequentialDiagram T) (homOfLE h) X

/-- The inverse components of `ιTransitionIso` are canonical morphisms of the 2-colimit of the
strict diagram. -/
@[simp, grind ←]
theorem isCanonical_ιTransitionIso_inv_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    FilteredTwoColimit.IsCanonical ((ιTransitionIso T h).inv.app X) :=
  FilteredTwoColimit.IsCanonical.inv (e := (ιTransitionIso T h).app X)
    (isCanonical_ιTransitionIso_hom_app T h X)

/-- The components of `ιSuccIso` are those of `ιTransitionIso` for one step, after the transport
along `transition_succ` at the source. -/
theorem ιSuccIso_hom_app (n : ℕ) (X : C n) :
    (ιSuccIso T n).hom.app X =
      (ι T (n + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T n).symm)) ≫
        (ιTransitionIso T (Nat.le_succ n)).hom.app X := by
  simp [ιSuccIso, eqToHom_app]

/-- The inverse components of `ιSuccIso` are those of `ιTransitionIso` for one step, followed by
the transport along `transition_succ`. -/
theorem ιSuccIso_inv_app (n : ℕ) (X : C n) :
    (ιSuccIso T n).inv.app X =
      (ιTransitionIso T (Nat.le_succ n)).inv.app X ≫
        (ι T (n + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T n))) := by
  simp [ιSuccIso, eqToHom_app]

/-- The components of `ιSuccIso` are canonical morphisms of the 2-colimit of the strict
diagram. -/
@[simp, grind ←]
theorem isCanonical_ιSuccIso_hom_app (n : ℕ) (X : C n) :
    FilteredTwoColimit.IsCanonical ((ιSuccIso T n).hom.app X) := by
  rw [ιSuccIso_hom_app]
  exact (FilteredTwoColimit.isCanonical_ι_map_eqToHom (K := sequentialDiagram T) _).comp
      (isCanonical_ιTransitionIso_hom_app T _ X)

/-- The inverse components of `ιSuccIso` are canonical morphisms of the 2-colimit of the strict
diagram. -/
@[simp, grind ←]
theorem isCanonical_ιSuccIso_inv_app (n : ℕ) (X : C n) :
    FilteredTwoColimit.IsCanonical ((ιSuccIso T n).inv.app X) :=
  FilteredTwoColimit.IsCanonical.inv (e := (ιSuccIso T n).app X)
    (isCanonical_ιSuccIso_hom_app T n X)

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

/-- The stage functor at `n` is faithful if `T k` is faithful for all `k ≥ n`. -/
theorem faithful_ι_of_forall (n : ℕ) (hT : ∀ k, n ≤ k → (T k).Faithful) : (ι T n).Faithful :=
  FilteredTwoColimit.faithful_ι fun _ a ↦ by
    have := faithful_transition_of_forall T (leOfHom a) fun k hk _ ↦ hT k hk
    rw [transition_def] at this
    exact this

/-- The stage functor at `n` is full if `T k` is full for all `k ≥ n`. -/
theorem full_ι_of_forall (n : ℕ) (hT : ∀ k, n ≤ k → (T k).Full) : (ι T n).Full :=
  FilteredTwoColimit.full_ι fun _ a ↦ by
    have := full_transition_of_forall T (leOfHom a) fun k hk _ ↦ hT k hk
    rw [transition_def] at this
    exact this

/-- The stage functors are faithful if the functors `T n` are. -/
instance faithful_ι [∀ n, (T n).Faithful] (n : ℕ) : (ι T n).Faithful :=
  faithful_ι_of_forall T n fun _ _ ↦ inferInstance

/-- The stage functors are full if the functors `T n` are. -/
instance full_ι [∀ n, (T n).Full] (n : ℕ) : (ι T n).Full :=
  full_ι_of_forall T n fun _ _ ↦ inferInstance

/-- Each object of the 2-colimit is isomorphic to an object of a stage. -/
theorem exists_iso_ι_obj (X : SequentialColimit T) :
    ∃ (n : ℕ) (Y : C n), Nonempty ((ι T n).obj Y ≅ X) :=
  ⟨X.stage, X.obj, ⟨Iso.refl _⟩⟩

/-- Each object of the 2-colimit is isomorphic to an object of every sufficiently late stage. -/
theorem exists_forall_iso_ι_obj (X : SequentialColimit T) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ Y : C m, Nonempty ((ι T m).obj Y ≅ X) :=
  ⟨X.stage, fun _ h ↦ ⟨(transition T h).obj X.obj, ⟨(ιTransitionIso T h).app X.obj⟩⟩⟩

/-- Each morphism between objects of stages comes from every sufficiently late common stage. -/
theorem exists_forall_ι_map {i j : ℕ} {X : C i} {Y : C j} (f : (ι T i).obj X ⟶ (ι T j).obj Y) :
    ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k), ∀ (l : ℕ) (h : k ≤ l),
      ∃ φ : (transition T (hi.trans h)).obj X ⟶ (transition T (hj.trans h)).obj Y,
        f = (ιTransitionIso T (hi.trans h)).inv.app X ≫ (ι T l).map φ ≫
          (ιTransitionIso T (hj.trans h)).hom.app Y := by
  obtain ⟨k, a, b, φ, rfl⟩ := FilteredTwoColimit.exists_homMk f
  refine ⟨k, leOfHom a, leOfHom b, fun l h ↦ ?_⟩
  have hi := (leOfHom a).trans h
  have hj := (leOfHom b).trans h
  exact ⟨Pseudofunctor.pushHom φ (homOfLE h) (homOfLE hi) (homOfLE hj)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _),
    (FilteredTwoColimit.homMk_pushHom φ (homOfLE h) (homOfLE hi) (homOfLE hj) _ _).symm.trans
      (FilteredTwoColimit.homMk_eq_ιCompIso_comp _ _ _)⟩

/-- Each morphism between objects of stages comes from a common later stage. -/
theorem exists_ι_map {i j : ℕ} {X : C i} {Y : C j} (f : (ι T i).obj X ⟶ (ι T j).obj Y) :
    ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k) (φ : (transition T hi).obj X ⟶ (transition T hj).obj Y),
      f = (ιTransitionIso T hi).inv.app X ≫ (ι T k).map φ ≫ (ιTransitionIso T hj).hom.app Y := by
  obtain ⟨k, hi, hj, h⟩ := exists_forall_ι_map T f
  exact ⟨k, hi, hj, h k le_rfl⟩

/-- Two morphisms of a stage have the same image exactly when they agree at a later stage. -/
theorem ι_map_eq_ι_map_iff {n : ℕ} {X Y : C n} {f g : X ⟶ Y} :
    (ι T n).map f = (ι T n).map g ↔
      ∃ (m : ℕ) (h : n ≤ m), (transition T h).map f = (transition T h).map g :=
  FilteredTwoColimit.ι_map_eq_ι_map_iff.trans
    ⟨fun ⟨m, a, h⟩ ↦ ⟨m, leOfHom a, h⟩, fun ⟨m, a, h⟩ ↦ ⟨m, homOfLE a, h⟩⟩

end SequentialColimit

end TauCeti.CategoryTheory
