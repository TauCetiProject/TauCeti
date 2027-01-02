/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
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
abbrev Window (d : ℕ) :=
  {I : (NonemptyInterval ℤ)ᵒᵈ // (OrderDual.ofDual I).length ≤ (d : ℤ)}

namespace Window

variable {d : ℕ}

/-- Left endpoint of a window. -/
abbrev left (x : Window d) : ℤ := (OrderDual.ofDual x.val).fst

/-- Right endpoint of a window. -/
abbrev right (x : Window d) : ℤ := (OrderDual.ofDual x.val).snd

lemma left_le_right (x : Window d) : x.left ≤ x.right :=
  (OrderDual.ofDual x.val).fst_le_snd

lemma right_le_left_add (x : Window d) : x.right ≤ x.left + d :=
  (sub_le_iff_le_add'.mp x.property)

@[ext]
lemma ext {x y : Window d} (hl : x.left = y.left) (hr : x.right = y.right) : x = y :=
  Subtype.ext (OrderDual.ofDual.injective (NonemptyInterval.toProd_injective (Prod.ext hl hr)))

/-- Order by reverse inclusion of closed intervals. -/
lemma le_iff {u v : Window d} : u ≤ v ↔ u.left ≤ v.left ∧ v.right ≤ u.right :=
  NonemptyInterval.le_def (s := OrderDual.ofDual v.val) (t := OrderDual.ofDual u.val)

/-- The singleton interval at the origin. -/
def zero (d : ℕ) : Window d :=
  ⟨OrderDual.toDual (NonemptyInterval.pure 0), by simp⟩

@[simp] lemma zero_left (d : ℕ) : (zero d).left = 0 := (rfl)

@[simp] lemma zero_right (d : ℕ) : (zero d).right = 0 := (rfl)

/-- Interpolate between clipping to radius `n` and radius `n + k`. The left endpoint
can move `k` steps further left and the right endpoint `k` steps further right.
An interval entirely beyond the clipping radius can acquire width `k`. -/
private def span (d n k : ℕ) (h : k ≤ d) : Window d ⥤ Window d where
  obj x :=
    ⟨OrderDual.toDual
      ⟨⟨max (-((n + k : ℕ) : ℤ)) (min n x.left), max (-(n : ℤ)) (min ((n + k : ℕ) : ℤ) x.right)⟩,
        by have := x.left_le_right; omega⟩,
      by
        have := x.right_le_left_add
        dsimp [NonemptyInterval.length]
        omega⟩
  map f := by
    obtain ⟨hl, hr⟩ := le_iff.mp (leOfHom f)
    exact homOfLE (le_iff.mpr ⟨max_le_max le_rfl (min_le_min le_rfl hl),
      max_le_max le_rfl (min_le_min le_rfl hr)⟩)

/-- Clip both endpoints to the integer interval `[-n,n]`. -/
def clamp (d n : ℕ) : Window d ⥤ Window d := span d n 0 (Nat.zero_le _)

@[simp]
lemma clamp_obj_left (n : ℕ) (x : Window d) :
    ((clamp d n).obj x).left = max (-(n : ℤ)) (min n x.left) := (rfl)

@[simp]
lemma clamp_obj_right (n : ℕ) (x : Window d) :
    ((clamp d n).obj x).right = max (-(n : ℤ)) (min n x.right) := (rfl)

/-- Clipping fixes intervals already inside the clipping range. -/
lemma clamp_obj_eq (n : ℕ) (x : Window d) (h₁ : -(n : ℤ) ≤ x.left) (h₂ : x.right ≤ n) :
    (clamp d n).obj x = x := by
  have := x.left_le_right
  apply Window.ext <;> simp only [clamp_obj_left, clamp_obj_right] <;> omega

/-- The image of clipping consists of intervals inside the clipping range. -/
lemma neg_le_clamp_obj_left_and_clamp_obj_right_le (d n : ℕ) (x : Window d) :
    -(n : ℤ) ≤ ((clamp d n).obj x).left ∧ ((clamp d n).obj x).right ≤ n := by
  rw [clamp_obj_left, clamp_obj_right]
  omega

/-- For a positive width bound, clipping to `[-n,n]` is joined by a zigzag of natural
transformations to the constant functor at the singleton `{0}`. -/
lemma zigzag_clamp (d n : ℕ) [NeZero d] :
    Zigzag (clamp d n) ((Functor.const (Window d)).obj (zero d)) := by
  induction n with
  | zero =>
    refine Zigzag.of_hom { app := fun x ↦ homOfLE ?_ }
    rw [le_iff]
    simp only [Functor.const_obj_obj, clamp_obj_left, clamp_obj_right, zero_left, zero_right]
    omega
  | succ n ih =>
    -- The interval hull of two successive clippings is still a window when d is positive.
    have hd := Nat.pos_of_ne_zero (NeZero.ne d)
    refine Zigzag.trans (Zigzag.of_inv_hom (j₂ := span d n 1 hd) ?_ ?_) ih
    · refine { app := fun x ↦ homOfLE ?_ }
      rw [le_iff]
      dsimp [left, right, span, clamp]
      omega
    · refine { app := fun x ↦ homOfLE ?_ }
      rw [le_iff]
      dsimp [left, right, span, clamp]
      omega

end Window

end TauCeti.ParacyclicCategory
