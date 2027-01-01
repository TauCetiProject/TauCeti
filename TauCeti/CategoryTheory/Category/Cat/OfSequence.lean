/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The diagram of categories given by a sequence of functors

For categories `C n` and functors `T n : C n ⥤ C (n + 1)`, this file gives the strict diagram
`ℕ ⥤ Cat` of Mathlib's `CategoryTheory.Functor.ofSequence` and its transition functors
`C i ⥤ C j` as functors between the categories `C n`.

## Main definitions

* `TauCeti.CategoryTheory.sequentialDiagram`: the diagram `ℕ ⥤ Cat`.
* `TauCeti.CategoryTheory.sequentialDiagram.transition`: the composite `C i ⥤ C j` for `i ≤ j`.

## Main results

* `TauCeti.CategoryTheory.sequentialDiagram.transition_induction`: induction over the steps.
* `TauCeti.CategoryTheory.sequentialDiagram.faithful_transition_of_forall`,
  `TauCeti.CategoryTheory.sequentialDiagram.full_transition_of_forall`: a transition functor is
  faithful, respectively full, if the steps that it composes are.

## References

* Mathlib, `CategoryTheory.Functor.ofSequence`.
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

namespace sequentialDiagram

/-- The transition functor `C i ⥤ C j` for `i ≤ j`, the composite of the functors `T n`. -/
-- Exposed: other files use it as the value of the diagram in the types of isomorphisms.
@[expose]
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

/-- Let `P` be a property of functors that holds for the identity of `C i` and is preserved by
composition with `T k` for `i ≤ k < j`. Then `P` holds for the transition functor `C i ⥤ C j`. -/
theorem transition_induction {i j : ℕ} (h : i ≤ j) (P : ∀ {k : ℕ}, (C i ⥤ C k) → Prop)
    (hid : P (𝟭 (C i)))
    (hcomp : ∀ k, i ≤ k → k < j → ∀ G : C i ⥤ C k, P G → P (G ⋙ T k)) :
    P (transition T h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact hid
  | succ j h ih =>
    rw [transition_le_succ T h]
    exact hcomp j h (Nat.lt_succ_self j) _
      (ih fun k hk hk' ↦ hcomp k hk (hk'.trans (Nat.lt_succ_self j)))

/-- The transition functor `C i ⥤ C j` is faithful if `T k` is faithful for `i ≤ k < j`. -/
theorem faithful_transition_of_forall {i j : ℕ} (h : i ≤ j)
    (hT : ∀ k, i ≤ k → k < j → (T k).Faithful) : (transition T h).Faithful :=
  transition_induction T h (fun G ↦ G.Faithful) inferInstance fun k hk hk' _ _ ↦
    have := hT k hk hk'
    inferInstance

/-- The transition functor `C i ⥤ C j` is full if `T k` is full for `i ≤ k < j`. -/
theorem full_transition_of_forall {i j : ℕ} (h : i ≤ j)
    (hT : ∀ k, i ≤ k → k < j → (T k).Full) : (transition T h).Full :=
  transition_induction T h (fun G ↦ G.Full) inferInstance fun k hk hk' _ _ ↦
    have := hT k hk hk'
    inferInstance

/-- The transition functors are faithful if the functors `T n` are. -/
instance faithful_transition [∀ n, (T n).Faithful] {i j : ℕ} (h : i ≤ j) :
    (transition T h).Faithful :=
  faithful_transition_of_forall T h fun _ _ _ ↦ inferInstance

/-- The transition functors are full if the functors `T n` are. -/
instance full_transition [∀ n, (T n).Full] {i j : ℕ} (h : i ≤ j) : (transition T h).Full :=
  full_transition_of_forall T h fun _ _ _ ↦ inferInstance

end sequentialDiagram

end TauCeti.CategoryTheory
