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
* `TauCeti.CategoryTheory.sequentialDiagram.stageIso`: isomorphisms `T n ⋙ G (n + 1) ≅ G n`
  compose to an isomorphism for each transition.

## Main results

* `TauCeti.CategoryTheory.sequentialDiagram.transition_induction`: induction over the steps.
* `TauCeti.CategoryTheory.sequentialDiagram.faithful_transition_of_forall`,
  `TauCeti.CategoryTheory.sequentialDiagram.full_transition_of_forall`: a transition functor is
  faithful, respectively full, if the steps that it composes are.
* `TauCeti.CategoryTheory.sequentialDiagram.stageIso_trans_hom_app`: the isomorphisms `stageIso`
  are compatible with composition.

## References

* Mathlib, `CategoryTheory.Functor.ofSequence`.
-/

public section

universe w' w v' u'

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory

variable {C : ℕ → Type u'} [∀ n, Category.{v'} (C n)] (T : ∀ n, C n ⥤ C (n + 1))

/-- The strict diagram `ℕ ⥤ Cat` of a sequence of functors `T n : C n ⥤ C (n + 1)`. -/
-- The body is exposed: the statements below identify the stages of the diagram with the `C n`.
@[expose, implicit_reducible]
def sequentialDiagram : ℕ ⥤ Cat.{v', u'} :=
  Functor.ofSequence (X := fun n ↦ Cat.of (C n)) fun n ↦ (T n).toCatHom

/-- The diagram `sequentialDiagram T` is Mathlib's `Functor.ofSequence`. -/
theorem sequentialDiagram_def :
    sequentialDiagram T =
      Functor.ofSequence (X := fun n ↦ Cat.of (C n)) fun n ↦ (T n).toCatHom :=
  (rfl)

/-- The object of `sequentialDiagram T` at `n` is the category `C n`. -/
@[simp]
theorem sequentialDiagram_obj (n : ℕ) : (sequentialDiagram T).obj n = Cat.of (C n) :=
  (rfl)

/-- The arrow of `sequentialDiagram T` from `n` to `n + 1` is the functor `T n`. -/
@[simp]
theorem sequentialDiagram_map_succ (n : ℕ) :
    (sequentialDiagram T).map (homOfLE (Nat.le_succ n)) = (T n).toCatHom :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n ↦ Cat.of (C n)) (fun n ↦ (T n).toCatHom) n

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
  congrArg Cat.Hom.toFunctor (sequentialDiagram_map_succ T i)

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

section Stages

variable {T} {D : Type w} [Category.{w'} D] (G : ∀ n, C n ⥤ D) (γ : ∀ n, T n ⋙ G (n + 1) ≅ G n)

/-- The isomorphisms `T n ⋙ G (n + 1) ≅ G n` compose to an isomorphism for each transition. -/
noncomputable def stageIso {i j : ℕ} (h : i ≤ j) : transition T h ⋙ G j ≅ G i :=
  Nat.leRec (motive := fun j h ↦ (transition T h ⋙ G j ≅ G i))
    (eqToIso (congrArg (· ⋙ G i) (transition_self T i)))
    (fun j h e ↦ eqToIso (congrArg (· ⋙ G (j + 1)) (transition_le_succ T h)) ≪≫
      Functor.isoWhiskerLeft (transition T h) (γ j) ≪≫ e) h

/-- The isomorphism `stageIso` for the identity transition. -/
@[simp]
theorem stageIso_self_hom_app (i : ℕ) (X : C i) :
    (stageIso G γ (le_refl i)).hom.app X =
      (G i).map (eqToHom (congrArg (·.obj X) (transition_self T i))) := by
  rw [stageIso, Nat.leRec_self, eqToIso.hom, eqToHom_app, eqToHom_map]

/-- The inverse of `stageIso` for the identity transition. -/
@[simp]
theorem stageIso_self_inv_app (i : ℕ) (X : C i) :
    (stageIso G γ (le_refl i)).inv.app X =
      (G i).map (eqToHom (congrArg (·.obj X) (transition_self T i).symm)) := by
  rw [← cancel_epi ((stageIso G γ (le_refl i)).hom.app X), Iso.hom_inv_id_app,
    stageIso_self_hom_app, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id]
  rfl

/-- The isomorphism `stageIso` for a transition with one more step. -/
theorem stageIso_le_succ_hom_app {i j : ℕ} (h : i ≤ j) (X : C i) :
    (stageIso G γ (Nat.le_succ_of_le h)).hom.app X =
      (G (j + 1)).map (eqToHom (congrArg (·.obj X) (transition_le_succ T h))) ≫
        (γ j).hom.app ((transition T h).obj X) ≫ (stageIso G γ h).hom.app X := by
  rw [stageIso, Nat.leRec_succ _ _ h, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_map]
  rfl

/-- The isomorphism `stageIso` for one step is the given isomorphism, after the transport along
`transition_succ` at the source. -/
@[simp]
theorem stageIso_succ_hom_app (i : ℕ) (X : C i) :
    (stageIso G γ (Nat.le_succ i)).hom.app X =
      (G (i + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T i))) ≫
        (γ i).hom.app X := by
  have h := (γ i).hom.naturality (eqToHom (congrArg (·.obj X) (transition_self T i)))
  rw [stageIso_le_succ_hom_app G γ (le_refl i), stageIso_self_hom_app]
  refine (congrArg _ h.symm).trans ?_
  rw [Functor.comp_map, ← Functor.map_comp_assoc, eqToHom_map, eqToHom_trans]
  rfl

/-- The inverse of `stageIso` for one step is the inverse of the given isomorphism, followed by the
transport along `transition_succ`. -/
@[simp]
theorem stageIso_succ_inv_app (i : ℕ) (X : C i) :
    (stageIso G γ (Nat.le_succ i)).inv.app X =
      (γ i).inv.app X ≫
        (G (i + 1)).map (eqToHom (congrArg (·.obj X) (transition_succ T i).symm)) := by
  rw [← cancel_epi ((stageIso G γ (Nat.le_succ i)).hom.app X), Iso.hom_inv_id_app,
    stageIso_succ_hom_app, Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp,
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The isomorphisms `stageIso` are compatible with composition. -/
theorem stageIso_trans_hom_app {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (X : C i) :
    (stageIso G γ (h.trans h')).hom.app X =
      (G k).map (eqToHom (congrArg (·.obj X) (transition_trans T h h'))) ≫
        (stageIso G γ h').hom.app ((transition T h).obj X) ≫ (stageIso G γ h).hom.app X := by
  induction k, h' using Nat.le_induction with
  | base =>
    rw [stageIso_self_hom_app, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  | succ k h' ih =>
    have e := (γ k).hom.naturality (eqToHom (congrArg (·.obj X) (transition_trans T h h')))
    rw [Functor.comp_map] at e
    rw [stageIso_le_succ_hom_app G γ (h.trans h'), stageIso_le_succ_hom_app G γ h', ih,
      ← reassoc_of% e, ← Functor.map_comp_assoc, eqToHom_map, eqToHom_trans, Category.assoc,
      ← Functor.map_comp_assoc, eqToHom_trans]
    exact congrArg _ (Category.assoc _ _ _).symm

end Stages

end sequentialDiagram

end TauCeti.CategoryTheory
