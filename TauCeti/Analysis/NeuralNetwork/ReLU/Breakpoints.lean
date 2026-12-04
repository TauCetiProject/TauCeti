/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite breakpoint sets for real functions

`AffineOffFinset` records affine agreement on open intervals avoiding a finite set.
It is preserved by enlarging this set or taking linear combinations. The empty set
characterizes globally affine functions by `affineOffFinset_empty_iff`.
-/

public section

open Set

namespace TauCeti

/-- `AffineOffFinset g s` means that on each open interval disjoint from `s`,
the function `g` agrees with a map of the form `fun x => c * x + e`. -/
def AffineOffFinset (g : ℝ → ℝ) (s : Finset ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
    ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b)

-- Not `@[simp]`: leave the predicate intact for the closure lemmas.
/-- `AffineOffFinset` is equivalent to affine agreement on each disjoint open interval. -/
theorem affineOffFinset_iff {g : ℝ → ℝ} {s : Finset ℝ} :
    AffineOffFinset g s ↔
      ∀ ⦃a b : ℝ⦄, Disjoint (Ioo a b) (s : Set ℝ) →
        ∃ c e : ℝ, EqOn g (fun x => c * x + e) (Ioo a b) :=
  Iff.rfl

/-- An affine function is `AffineOffFinset` for any allowed breakpoint set. -/
@[simp]
theorem AffineOffFinset.affine (c e : ℝ) (s : Finset ℝ) :
    AffineOffFinset (fun x => c * x + e) s := by
  apply affineOffFinset_iff.mpr
  intro _ _ _
  exact ⟨c, e, eqOn_refl _ _⟩

/-- A function is `AffineOffFinset` for the empty set exactly when it is globally affine. -/
@[simp]
theorem affineOffFinset_empty_iff {g : ℝ → ℝ} :
    AffineOffFinset g ∅ ↔ ∃ c e : ℝ, g = (fun x => c * x + e) := by
  constructor
  · intro hg
    refine ⟨g 1 - g 0, g 0, ?_⟩
    funext x
    -- Use one interval containing `0`, `1`, and `x` to compute both coefficients.
    let r : ℝ := |x| + 2
    have hr : 1 < r := by dsimp [r]; linarith [abs_nonneg x]
    have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
    have hx : x ∈ Ioo (-r) r := by
      dsimp [r]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    obtain ⟨c, e, heq⟩ :=
      (affineOffFinset_iff.mp hg) (a := -r) (b := r) (by simp)
    have he : g 0 = e := by simpa only [mul_zero, zero_add] using heq h0
    have hc : g 1 = c + e := by simpa only [mul_one] using heq h1
    have hs : c = g 1 - g 0 := by linarith
    calc
      g x = c * x + e := heq hx
      _ = (g 1 - g 0) * x + g 0 := by rw [hs, ← he]
  · rintro ⟨c, e, rfl⟩
    exact AffineOffFinset.affine c e ∅

/-- Enlarging the allowed breakpoint set from `s` to `t` preserves `AffineOffFinset`. -/
theorem AffineOffFinset.mono {g : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hst : s ⊆ t) : AffineOffFinset g t := by
  apply affineOffFinset_iff.mpr
  intro a b hab
  have hsub : (s : Set ℝ) ⊆ (t : Set ℝ) := Finset.coe_subset.mpr hst
  exact (affineOffFinset_iff.mp hg) (hab.mono_right hsub)

/-- A linear combination of `g` and `h` is affine off the union of their allowed
breakpoint sets `s` and `t`. -/
theorem AffineOffFinset.mul_add_mul {g h : ℝ → ℝ} {s t : Finset ℝ}
    (hg : AffineOffFinset g s) (hh : AffineOffFinset h t) (u v : ℝ) :
    AffineOffFinset (fun x => u * g x + v * h x) (s ∪ t) := by
  have hg_union : AffineOffFinset g (s ∪ t) := hg.mono Finset.subset_union_left
  have hh_union : AffineOffFinset h (s ∪ t) := hh.mono Finset.subset_union_right
  intro a b hab
  obtain ⟨c, e, hg_eq⟩ := hg_union hab
  obtain ⟨d, f, hh_eq⟩ := hh_union hab
  refine ⟨u * c + v * d, u * e + v * f, ?_⟩
  intro x hx
  calc
    u * g x + v * h x = u * (c * x + e) + v * (d * x + f) := by
      rw [hg_eq hx, hh_eq hx]
    _ = (u * c + v * d) * x + (u * e + v * f) := by ring

/-- Absolute value is affine on intervals avoiding its breakpoint at zero. -/
example : AffineOffFinset (fun x => |x|) {0} := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · refine ⟨1, 0, ?_⟩
    intro x hx
    simpa only [one_mul, add_zero] using abs_of_nonneg (ha.trans hx.1.le)
  · have hb : b ≤ 0 := by
      by_contra! hb
      exact Set.disjoint_left.mp hab ⟨lt_of_not_ge ha, hb⟩ (by simp)
    refine ⟨-1, 0, ?_⟩
    intro x hx
    simpa only [neg_mul, one_mul, add_zero] using abs_of_nonpos (hx.2.le.trans hb)

/-- Absolute value is not `AffineOffFinset` for the empty set. -/
example : ¬ AffineOffFinset (fun x => |x|) ∅ := by
  intro h
  obtain ⟨c, e, heq⟩ := affineOffFinset_empty_iff.mp h
  have hneg := congrFun heq (-1)
  have hzero := congrFun heq 0
  have hpos := congrFun heq 1
  norm_num at hneg hzero hpos
  linarith

end TauCeti
