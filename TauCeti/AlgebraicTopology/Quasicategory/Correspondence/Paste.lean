/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.IntervalCorner
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Pasting interval rectangles

If all rectangles starting at proper intervals are Cartesian, it suffices to
check a single extra rectangle to get all the remaining pullback conditions.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.properIntervals

variable {α : Type} [LinearOrder α] {i k m j l : α}

private def triple (h : i ≤ k) (g : k ≤ j) : Fin 3 →o α where
  toFun t := if t = 0 then i else if t = 1 then k else j
  monotone' := by
    intro x y hxy
    dsimp only
    split_ifs <;> grind

private def row (h : i ≤ k) (f : k ≤ m) (e : m ≤ j) (g : j ≤ l) :
    Δ[2] ⊗ Δ[1] ⟶ nerve (Poset.{u} α) where
  app _ := ↾fun t ↦ (show Monotone (fun a ↦
    pt (triple h f (t.1.down.toOrderHom a)) (pair g (t.2.down.toOrderHom a).rev)
      (((triple h f).monotone (Fin.le_last _)).trans
        (e.trans ((pair g).monotone (Fin.zero_le _))))) from
    fun _ _ w ↦ ⟨(triple h f).monotone (t.1.down.toOrderHom.monotone w),
      (pair g).monotone (Fin.rev_le_rev.mpr (t.2.down.toOrderHom.monotone w))⟩).functor
  naturality _ _ _ := rfl

private def column (h : i ≤ k) (e : k ≤ m) (f : m ≤ j) (g : j ≤ l) :
    Δ[2] ⊗ Δ[1] ⟶ nerve (Poset.{u} α) where
  app _ := ↾fun t ↦ (show Monotone (fun a ↦
    pt (pair h (t.2.down.toOrderHom a)) (triple f g (t.1.down.toOrderHom a).rev)
      (((pair h).monotone (Fin.le_last _)).trans
        (e.trans ((triple f g).monotone (Fin.zero_le _))))) from
    fun _ _ w ↦ ⟨(pair h).monotone (t.2.down.toOrderHom.monotone w),
      (triple f g).monotone (Fin.rev_le_rev.mpr (t.1.down.toOrderHom.monotone w))⟩).functor
  naturality _ _ _ := rfl

private lemma box_ext {P : Type u} [Preorder P] {v w : Δ[1] ⊗ Δ[1] ⟶ nerve P}
    (h : ∀ x y : Fin 2, nerveEquiv (v.app (Opposite.op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm x, stdSimplex.obj₀Equiv.symm y)) =
      nerveEquiv (w.app (Opposite.op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm x, stdSimplex.obj₀Equiv.symm y))) : v = w := by
  apply nerve.hom_ext_of_preorder
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  exact h a b

variable {C : SSet.{u}} [Quasicategory C] (p : nerve (Poset α) ⟶ C)

/-- Horizontal pasting in interval coordinates. -/
theorem paste_row (h : i ≤ k) (f : k ≤ m) (e : m ≤ j) (g : j ≤ l)
    (h₀ : IsPullbackSquare (box h (f.trans e) g ≫ p))
    (h₁ : IsPullbackSquare (box f e g ≫ p)) :
    IsPullbackSquare (box (h.trans f) e g ≫ p) := by
  have a : rectangle.face 0 ≫ row.{u} h f e g = box f e g := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  have b : rectangle.face 1 ≫ row.{u} h f e g = box (h.trans f) e g := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  have c : rectangle.face 2 ≫ row.{u} h f e g = box h (f.trans e) g := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  rw [← b, Category.assoc]
  apply (rectangle.isPullbackSquare_paste_horiz_iff _ ?_).mp
  · rw [← Category.assoc, c]; exact h₀
  · rw [← Category.assoc, a]; exact h₁

/-- Vertical pasting in interval coordinates. -/
theorem paste_column (h : i ≤ k) (e : k ≤ m) (f : m ≤ j) (g : j ≤ l)
    (h₀ : IsPullbackSquare (box h (e.trans f) g ≫ p))
    (h₁ : IsPullbackSquare (box h e f ≫ p)) :
    IsPullbackSquare (box h e (f.trans g) ≫ p) := by
  have a : rectangle.face 0 ≫ column.{u} h e f g = (β_ _ _).hom ≫ box h e f := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  have b : rectangle.face 1 ≫ column.{u} h e f g = (β_ _ _).hom ≫ box h e (f.trans g) := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  have c : rectangle.face 2 ≫ column.{u} h e f g = (β_ _ _).hom ≫ box h (e.trans f) g := by
    rw [rectangle.face_def]
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  rw [← square.isPullbackSquare_flip_iff, ← Category.assoc, ← b, Category.assoc]
  apply (rectangle.isPullbackSquare_paste_horiz_iff _ ?_).mp
  · rw [← Category.assoc, c, Category.assoc, square.isPullbackSquare_flip_iff]; exact h₀
  · rw [← Category.assoc, a, Category.assoc, square.isPullbackSquare_flip_iff]; exact h₁

lemma isPullbackSquare_equal_left (e : i ≤ j) (g : j ≤ l) :
    IsPullbackSquare (box (le_refl i) e g ≫ p) := by
  let s := box.{u} (le_refl i) e g
  have h : s = snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s := by
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  change IsPullbackSquare (s ≫ p)
  rw [h, Category.assoc]
  exact square.isPullbackSquare_snd_comp _

lemma isPullbackSquare_equal_right (h : i ≤ k) (e : k ≤ j) :
    IsPullbackSquare (box h e (le_refl j) ≫ p) := by
  let s := box.{u} h e (le_refl j)
  have h : (β_ _ _).hom ≫ s = snd _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      s := by
    apply box_ext
    intro x y
    rw [stdSimplex.obj₀Equiv_symm_apply, stdSimplex.obj₀Equiv_symm_apply]
    fin_cases x <;> fin_cases y <;> rfl
  change IsPullbackSquare (s ≫ p)
  rw [← square.isPullbackSquare_flip_iff, ← Category.assoc, h, Category.assoc]
  exact square.isPullbackSquare_snd_comp _

variable [BoundedOrder α] {a b : α}

/-- The Cartesian conditions away from the full interval. -/
def CartesianAway : Prop :=
  ∀ ⦃i k j l : α⦄ (h : i ≤ k) (e : k ≤ j) (g : j ≤ l),
    i ≠ ⊥ ∨ l ≠ ⊤ → IsPullbackSquare (box h e g ≫ p)

/-- The Cartesian conditions on every coordinate rectangle. -/
def Cartesian : Prop :=
  ∀ ⦃i k j l : α⦄ (h : i ≤ k) (e : k ≤ j) (g : j ≤ l),
    IsPullbackSquare (box h e g ≫ p)

variable {p}

/-- A single extra square controls every rectangle touching the missing vertex. -/
theorem CartesianAway.cartesian (hp : CartesianAway p) (h : Bounds Set.univ a b)
    (hs : IsPullbackSquare (h.corner ≫ p)) : Cartesian p := by
  intro i k j l e f g
  by_cases hi : i = ⊥
  case neg => exact hp e f g (.inl hi)
  subst i
  by_cases hl : l = ⊤
  case neg => exact hp e f g (.inr hl)
  subst l
  by_cases hk : k = ⊥
  · subst k
    exact isPullbackSquare_equal_left p f g
  by_cases hj : j = ⊤
  · subst j
    exact isPullbackSquare_equal_right p e f
  have hak := h.min k (Set.mem_univ _) hk
  have hjb := h.max j (Set.mem_univ _) hj
  exact paste_row p bot_le hak f le_top
    (paste_column p bot_le (hak.trans f) hjb le_top hs
      (hp _ _ _ (.inr h.snd_ne)))
    (hp _ _ _ (.inl h.fst_ne))

/-- For a diagram Cartesian off the full interval, the remaining pullback
conditions are precisely the limit condition on the punctured nerve. -/
theorem CartesianAway.cartesian_iff_isLimit (hp : CartesianAway p)
    (h : Bounds Set.univ a b) :
    Cartesian p ↔ slice.IsLimit _ (nerveCone.cone (least α) p) := by
  rw [h.isLimit_cone_iff]
  exact ⟨fun H ↦ H bot_le h.le le_top, hp.cartesian h⟩

end SSet.properIntervals
