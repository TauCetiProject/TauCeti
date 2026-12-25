/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.Order.MinMax

/-!
# Short integer intervals for the paracyclic category

The values of a paracyclic map on one period have diameter at most the target period.
We order their interval hulls by reverse inclusion, as appropriate for the comma
categories of the opposite simplex inclusion. Clipping both endpoints to a fixed
symmetric interval gives an endofunctor connected by a zigzag to a constant functor
when the width bound is positive.

This supplies the combinatorial contraction for the cofinality argument of
T. Nikolaus and P. Scholze, *On topological cyclic homology*, Theorem B.3.
-/

public section

open CategoryTheory

namespace TauCeti.ParacyclicCategory

/-- A nonempty closed integer interval of diameter at most `d`. -/
@[ext]
structure Window (d : ℕ) where
  /-- Left endpoint. -/
  left : ℤ
  /-- Right endpoint. -/
  right : ℤ
  /-- Nonemptiness. -/
  le : left ≤ right
  /-- Bound on the diameter. -/
  width : right ≤ left + d

namespace Window

variable {d : ℕ}

instance : PartialOrder (Window d) where
  le x y := x.left ≤ y.left ∧ y.right ≤ x.right
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  le_antisymm _ _ h k := Window.ext (le_antisymm h.1 k.1) (le_antisymm k.2 h.2)

/-- Order by reverse inclusion of closed intervals. -/
lemma le_iff {u v : Window d} : u ≤ v ↔ u.left ≤ v.left ∧ v.right ≤ u.right := Iff.rfl

/-- The singleton interval at the origin. -/
def zero (d : ℕ) : Window d := ⟨0, 0, le_rfl, by omega⟩

/-- Interpolate between clipping to radius `n` and radius `n + k`. The left endpoint
can move `k` steps further left and the right endpoint `k` steps further right.
An interval entirely beyond the clipping radius can acquire width `k`. -/
private def span (d n k : ℕ) (h : k ≤ d) : Window d ⥤ Window d where
  obj x :=
    { left := max (-((n + k : ℕ) : ℤ)) (min n x.left)
      right := max (-(n : ℤ)) (min ((n + k : ℕ) : ℤ) x.right)
      le := by have := x.le; omega
      width := by have := x.width; omega }
  map f := homOfLE
    ⟨max_le_max le_rfl (min_le_min le_rfl (leOfHom f).1),
      max_le_max le_rfl (min_le_min le_rfl (leOfHom f).2)⟩

/-- Clip both endpoints to the integer interval `[-n,n]`. -/
def clamp (d n : ℕ) : Window d ⥤ Window d := span d n 0 (Nat.zero_le _)

/-- Clipping fixes intervals already inside the clipping range. -/
lemma clamp_obj_eq (n : ℕ) (x : Window d) (h₁ : -(n : ℤ) ≤ x.left) (h₂ : x.right ≤ n) :
    (clamp d n).obj x = x := by
  have := x.le
  ext <;> dsimp [clamp, span] <;> omega

/-- The image of clipping consists of intervals inside the clipping range. -/
lemma clamp_obj_bounds (d n : ℕ) (x : Window d) :
    -(n : ℤ) ≤ ((clamp d n).obj x).left ∧ ((clamp d n).obj x).right ≤ n := by
  dsimp [clamp, span]
  omega

/-- Successive clipping functors are connected by the interval hull of their images.
A positive width bound allows consecutive singletons to be joined this way. -/
lemma zigzag_clamp (d n : ℕ) [NeZero d] :
    Zigzag (clamp d n) ((Functor.const (Window d)).obj (zero d)) := by
  induction n with
  | zero =>
    refine Zigzag.of_hom { app := fun x ↦ homOfLE ?_ }
    rw [le_iff]
    dsimp [clamp, span, zero]
    omega
  | succ n ih =>
    have hd := Nat.pos_of_ne_zero (NeZero.ne d)
    refine Zigzag.trans (Zigzag.of_inv_hom (j₂ := span d n 1 hd) ?_ ?_) ih
    · refine { app := fun x ↦ homOfLE ?_ }
      rw [le_iff]
      dsimp [span, clamp]
      omega
    · refine { app := fun x ↦ homOfLE ?_ }
      rw [le_iff]
      dsimp [span, clamp]
      omega

end Window

end TauCeti.ParacyclicCategory
