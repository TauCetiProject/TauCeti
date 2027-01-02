/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# Successor transitions of sequence functors

A transition ending at `n + 1` splits into the transition to `n` and the last arrow. A functor
carries the transitions of a sequence functor to those of the image sequence
(`CategoryTheory.Functor.map_ofSequence_map`, and `CategoryTheory.Functor.map_ofOpSequence_map` for
inverse sequences), so the image of a sequence functor under a functor is the sequence functor of
the image arrows (`CategoryTheory.Functor.ofSequenceCompIso`). Hence a functor that preserves the
colimit of a sequence carries a colimit cocone to a colimit cocone over the sequence of the image
arrows (`CategoryTheory.Functor.isColimitOfPreservesOfSequence`). In a concrete category, the
transitions of the sequence functor of a single endomorphism `φ` are the iterates of `φ`
(`CategoryTheory.Functor.ofSequence_map_homOfLE_apply_eq_iterate`). A property of morphisms that
contains the identities and is stable under composition holds for all transitions once it holds for
the arrows of the sequence (`CategoryTheory.MorphismProperty.ofSequence_map_mem`).

Conversely, a family of maps out of one level of a diagram `ℕ ⥤ C` that starts with the identity
and satisfies the recursion of the transitions consists of the transitions
(`CategoryTheory.Functor.eq_map_homOfLE_of_succ`).
-/

public section

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {X : ℕ → C}

/-- A family of morphisms `f n : D.obj m ⟶ D.obj n` for `m ≤ n` consists of the transitions of the
diagram `D`, if it starts with the identity and each step composes with a successor transition. -/
theorem eq_map_homOfLE_of_succ (D : ℕ ⥤ C) {m : ℕ} (f : ∀ n, m ≤ n → (D.obj m ⟶ D.obj n))
    (h₀ : f m le_rfl = 𝟙 (D.obj m))
    (hs : ∀ n (h : m ≤ n), f (n + 1) (Nat.le_succ_of_le h) =
      f n h ≫ D.map (homOfLE (Nat.le_succ n))) {n : ℕ} (h : m ≤ n) :
    f n h = D.map (homOfLE h) := by
  induction n, h using Nat.le_induction with
  | base => rw [Subsingleton.elim (homOfLE _) (𝟙 m), D.map_id, h₀]
  | succ n h ih => rw [hs n h, ih, ← D.map_comp, homOfLE_comp]

/-- Split a transition of `Functor.ofSequence` at its last arrow. -/
theorem ofSequence_map_homOfLE_le_succ (f : ∀ n, X n ⟶ X (n + 1)) {i n : ℕ} (h : i ≤ n) :
    (ofSequence f).map (homOfLE (h.trans (Nat.le_succ n))) =
      (ofSequence f).map (homOfLE h) ≫ f n := by
  rw [← homOfLE_comp h (Nat.le_succ n), Functor.map_comp, ofSequence_map_homOfLE_succ]

/-- A functor carries the transitions of `Functor.ofSequence f` to those of the sequence functor
of the image arrows. -/
theorem map_ofSequence_map {D : Type*} [Category* D] (F : C ⥤ D) (f : ∀ n, X n ⟶ X (n + 1))
    {i j : ℕ} (φ : i ⟶ j) :
    F.map ((ofSequence f).map φ) = (ofSequence fun n ↦ F.map (f n)).map φ := by
  suffices ∀ (j : ℕ) (h : i ≤ j), F.map ((ofSequence f).map (homOfLE h)) =
      (ofSequence fun n ↦ F.map (f n)).map (homOfLE h) from this j (leOfHom φ)
  intro j h
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [ofSequence_map_homOfLE_le_succ _ h, F.map_comp, ih, ofSequence_map_homOfLE_le_succ _ h]

-- The body is exposed so that the `@[simps!]` lemmas, whose components are identities, are proved
-- by `rfl`.
/-- The image of the sequence functor of `f` under a functor `F` is the sequence functor of the
image arrows `F.map (f n)`. Its components are identities. -/
@[expose, simps!]
def ofSequenceCompIso {D : Type*} [Category* D] (f : ∀ n, X n ⟶ X (n + 1)) (F : C ⥤ D) :
    ofSequence f ⋙ F ≅ ofSequence fun n ↦ F.map (f n) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ by simp [map_ofSequence_map]

open Limits in
/-- A functor `F` that preserves the colimit of the sequence functor of `f` carries a colimit
cocone `c` over it to a colimit cocone over the sequence functor of arrows `g n` equal to the image
arrows `F.map (f n)`: a cocone `c'` over the latter is a colimit cocone as soon as its vertex is
identified with `F.obj c.pt`, compatibly with the images of the maps of `c`. -/
noncomputable def isColimitOfPreservesOfSequence {D : Type*} [Category* D] (F : C ⥤ D)
    {f : ∀ n, X n ⟶ X (n + 1)} [PreservesColimit (ofSequence f) F] {c : Cocone (ofSequence f)}
    (hc : IsColimit c) {g : ∀ n, F.obj (X n) ⟶ F.obj (X (n + 1))} (hg : ∀ n, F.map (f n) = g n)
    {c' : Cocone (ofSequence g)} (e : F.obj c.pt ≅ c'.pt)
    (he : ∀ n, F.map (c.ι.app n) ≫ e.hom = c'.ι.app n) : IsColimit c' := by
  obtain rfl : (fun n ↦ F.map (f n)) = g := funext hg
  exact IsColimit.ofIsoColimit ((IsColimit.precomposeInvEquiv (ofSequenceCompIso f F) _).symm
    (isColimitOfPreserves F hc)) (Cocone.ext e fun n ↦ by simp [he])

/-- In a concrete category, the transition from `i` to `j` of the sequence functor of a single
endomorphism `φ` is the `(j - i)`-th iterate of `φ`. -/
theorem ofSequence_map_homOfLE_apply_eq_iterate {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {A : C} (φ : A ⟶ A)
    {i j : ℕ} (h : i ≤ j) (x : ToType A) :
    (ofSequence fun _ : ℕ ↦ φ).map (homOfLE h) x = (⇑(ConcreteCategory.hom φ))^[j - i] x := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [ofSequence_map_homOfLE_le_succ _ h, ConcreteCategory.comp_apply, ih,
      Nat.sub_add_comm h, Function.iterate_succ_apply']

/-- A functor carries the transitions of `Functor.ofOpSequence f` to those of the inverse sequence
functor of the image arrows. -/
theorem map_ofOpSequence_map {D : Type*} [Category* D] (F : C ⥤ D) (f : ∀ n, X (n + 1) ⟶ X n)
    {a b : ℕᵒᵖ} (φ : a ⟶ b) :
    F.map ((ofOpSequence f).map φ) =
      (ofOpSequence (X := fun n ↦ F.obj (X n)) fun n ↦ F.map (f n)).map φ :=
  congrArg Quiver.Hom.unop (F.op.map_ofSequence_map (fun n ↦ (f n).op) φ.unop)

end CategoryTheory.Functor

namespace CategoryTheory.MorphismProperty

/-- If a multiplicative morphism property `W` holds for every arrow of a sequence, then it holds
for all transitions of its sequence functor. -/
theorem ofSequence_map_mem {C : Type*} [Category* C] {X : ℕ → C} (W : MorphismProperty C)
    [W.IsMultiplicative] {f : ∀ n, X n ⟶ X (n + 1)} (hf : ∀ n, W (f n)) {i j : ℕ} (φ : i ⟶ j) :
    W ((Functor.ofSequence f).map φ) :=
  Functor.map_homOfLE_op_mem (F := (Functor.ofSequence f).op) W.op (leOfHom φ) fun m _ _ ↦ by
    simpa only [MorphismProperty.op, Functor.op_map, Quiver.Hom.unop_op,
      Functor.ofSequence_map_homOfLE_succ] using hf m

end CategoryTheory.MorphismProperty
