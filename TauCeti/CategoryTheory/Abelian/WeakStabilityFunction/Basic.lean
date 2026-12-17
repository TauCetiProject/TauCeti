/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Weak stability functions on abelian categories

A `CategoryTheory.WeakStabilityFunction` on an abelian category `C` is a central charge
`Z : AbelianK0 C →+ ℂ` that sends every nonzero object into `ℍ ∪ {0}`, where `ℍ` is the
semi-closed upper half-plane `{z : Im z > 0} ∪ ℝ_{<0}` of a stability function
(`CategoryTheory.StabilityFunction`). Unlike a stability function, it may vanish on nonzero
objects: on a polarized surface, slope stability sends a skyscraper sheaf to `0`
(Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in families*, Definition 14.2).

Since `Z` may vanish, phases are replaced by slopes `μ(E) = −Re Z(E) / Im Z(E)` in `WithTop ℝ`,
with `μ(E) = +∞` when `Im Z(E) = 0`. An object is semistable when every nonzero proper subobject
`F ⊂ E` has `μ(F) ≤ μ(E/F)`, and stable when `μ(F) < μ(E/F)` (Piyaratne–Toda, Definition 2.1).

## Main definitions

* `CategoryTheory.WeakStabilityFunction.chargeSlope`: the slope `−Re z / Im z` of a complex
  number `z`, and `⊤` when `Im z ≤ 0`.
* `CategoryTheory.WeakStabilityFunction.slope`: the slope of an object.
* `CategoryTheory.WeakStabilityFunction.zeroCharge`: the objects of central charge zero, the
  subcategory `A⁰` of BLMNPS, Definition 14.3.
* `CategoryTheory.WeakStabilityFunction.IsSemistable`,
  `CategoryTheory.WeakStabilityFunction.IsStable`: semistable and stable objects.

## Main results

* `CategoryTheory.WeakStabilityFunction.slope_le_iff_determinant`: for `X` of nonzero charge,
  `μ(X) ≤ μ(Y)` exactly when the oriented determinant of `Z(X)` and `Z(Y)` is nonnegative.
* `CategoryTheory.WeakStabilityFunction.instIsSerreClassZeroCharge`: `A⁰` is a Serre class.
* The weak see-saw for a short exact sequence `0 → A → E → B → 0`:
  `μ(A) ≤ μ(E) ↔ μ(A) ≤ μ(B)` (`slope_X₁_le_slope_X₂_iff`), and these imply `μ(E) ≤ μ(B)`
  (`slope_X₂_le_slope_X₃_of_le`), with the converse when `Z(A) ≠ 0` (`slope_X₂_le_slope_X₃_iff`);
  `μ(A) < μ(B) ↔ μ(E) < μ(B)` (`slope_X₁_lt_slope_X₃_iff`), and `μ(A) < μ(E)` implies both
  (`slope_X₁_lt_slope_X₃_of_lt`, `slope_X₂_lt_slope_X₃_of_lt`), with the converse when
  `Z(B) ≠ 0` (`slope_X₁_lt_slope_X₂_iff`). The sequence need not have nonzero ends. Unlike for a
  stability function, `μ(A) < μ(B)` does not imply `μ(A) < μ(E)` when `Z(B) = 0`.
* `CategoryTheory.WeakStabilityFunction.isSemistable_iff`: an object is semistable exactly when
  every nonzero subobject has slope at most its own (Piyaratne–Toda, Remark 2.2).
* `CategoryTheory.WeakStabilityFunction.isSemistable_of_im_eq_zero`: a nonzero object with
  `Im Z = 0`, in particular a nonzero object of `A⁰`, is semistable, of slope `⊤`
  (`CategoryTheory.WeakStabilityFunction.slope_eq_top_iff`).
* `CategoryTheory.WeakStabilityFunction.IsSemistable.hom_eq_zero_of_slope_lt`: there are no
  nonzero morphisms from a semistable object to a semistable object of smaller slope.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), §14.1, Definitions 14.2
  and 14.3.
* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1, Definition 2.1 and
  Remark 2.2.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

namespace WeakStabilityFunction

/-! ### The slope of a complex number -/

/-- The slope of a complex number `z`: `−Re z / Im z` when `Im z > 0`, and `⊤` otherwise
(BLMNPS, Definition 14.2). On the values `ℍ ∪ {0}` of a weak stability function, the second case
is the ray `ℝ_{≤0}`, where the phase is `1` or undefined. -/
noncomputable def chargeSlope (z : ℂ) : WithTop ℝ :=
  if 0 < z.im then ((-z.re / z.im : ℝ) : WithTop ℝ) else ⊤

/-- The slope of `z` is `−Re z / Im z` when `Im z > 0`, and `⊤` otherwise. -/
lemma chargeSlope_def (z : ℂ) :
    chargeSlope z = if 0 < z.im then ((-z.re / z.im : ℝ) : WithTop ℝ) else ⊤ :=
  (rfl)

/-- A complex number with positive imaginary part has the finite slope `−Re z / Im z`. -/
lemma chargeSlope_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    chargeSlope z = ((-z.re / z.im : ℝ) : WithTop ℝ) :=
  ite_eq_left hz

/-- A complex number with nonpositive imaginary part has slope `⊤`. -/
lemma chargeSlope_of_im_nonpos {z : ℂ} (hz : z.im ≤ 0) : chargeSlope z = ⊤ :=
  ite_eq_right hz.not_gt

/-- The slope of a complex number is `⊤` exactly when its imaginary part is nonpositive. -/
lemma chargeSlope_eq_top_iff {z : ℂ} : chargeSlope z = ⊤ ↔ z.im ≤ 0 := by
  refine ⟨fun h ↦ not_lt.1 fun hz ↦ ?_, chargeSlope_of_im_nonpos⟩
  rw [chargeSlope_of_im_pos hz] at h
  exact WithTop.coe_ne_top h

/-- The slope of `0` is `⊤`. -/
@[simp]
lemma chargeSlope_zero : chargeSlope 0 = ⊤ :=
  chargeSlope_of_im_nonpos le_rfl

/-- A point of `ℍ ∪ {0}` has nonnegative imaginary part. -/
private lemma im_nonneg {z : ℂ} (hz : z ≠ 0 → 0 < z.arg) : 0 ≤ z.im := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp
  · exact Complex.arg_nonneg_iff.1 (hz hz₀).le

/-- A point of `ℍ ∪ {0}` with nonpositive imaginary part lies on the ray `ℝ_{≤0}`. -/
private lemma re_nonpos_of_im_nonpos {z : ℂ} (hz : z ≠ 0 → 0 < z.arg) (him : z.im ≤ 0) :
    z.re ≤ 0 := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp
  · exact not_lt.1 fun hre ↦ (hz hz₀).ne'
      (Complex.arg_eq_zero_iff.2 ⟨hre.le, le_antisymm him (im_nonneg hz)⟩)

/-- **Slopes and the oriented determinant.** For `z ∈ ℍ` and `w ∈ ℍ ∪ {0}`, the slope of `z` is
at most that of `w` exactly when `Re z · Im w − Im z · Re w ≥ 0`. The hypothesis `z ≠ 0` matters:
`chargeSlope 0 = ⊤`, while the determinant of `0` and `w` vanishes. -/
theorem chargeSlope_le_chargeSlope_iff {z w : ℂ} (hz : 0 < z.arg) (hw : w ≠ 0 → 0 < w.arg) :
    chargeSlope z ≤ chargeSlope w ↔ 0 ≤ z.re * w.im - z.im * w.re := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzw : z ≠ 0 → 0 < z.arg := fun _ ↦ hz
  rcases (im_nonneg hzw).lt_or_eq with hzi | hzi <;>
    rcases (im_nonneg hw).lt_or_eq with hwi | hwi
  · rw [chargeSlope_of_im_pos hzi, chargeSlope_of_im_pos hwi, WithTop.coe_le_coe,
      div_le_div_iff₀ hzi hwi]
    constructor <;> intro h <;> linarith
  · rw [chargeSlope_of_im_nonpos hwi.ge, ← hwi]
    have := re_nonpos_of_im_nonpos hw hwi.ge
    simp only [le_top, mul_zero, zero_sub, true_iff]
    nlinarith
  · -- `z` lies on the ray `ℝ_{<0}`, so its slope is `⊤` and the determinant is negative.
    have hzr : z.re < 0 := (re_nonpos_of_im_nonpos hzw hzi.ge).lt_of_ne fun h ↦
      hz₀ (Complex.ext h hzi.symm)
    rw [chargeSlope_of_im_nonpos hzi.ge, chargeSlope_of_im_pos hwi, ← hzi, zero_mul, sub_zero]
    exact iff_of_false (by simp) (by nlinarith)
  · rw [chargeSlope_of_im_nonpos hzi.ge, chargeSlope_of_im_nonpos hwi.ge, ← hzi, ← hwi]
    simp

/-- Two points of `ℍ ∪ {0}` with sum zero are both zero. -/
private lemma eq_zero_of_add_eq_zero {z w : ℂ} (hz : z ≠ 0 → 0 < z.arg) (hw : w ≠ 0 → 0 < w.arg)
    (h : z + w = 0) : z = 0 := by
  have him : z.im + w.im = 0 := by simpa using congrArg Complex.im h
  have hzi : z.im = 0 := by linarith [im_nonneg hz, im_nonneg hw]
  have hwi : w.im = 0 := by linarith [im_nonneg hz, im_nonneg hw]
  have hre : z.re + w.re = 0 := by simpa using congrArg Complex.re h
  refine Complex.ext ?_ (by simpa using hzi)
  simp only [Complex.zero_re]
  linarith [re_nonpos_of_im_nonpos hz hzi.le, re_nonpos_of_im_nonpos hw hwi.le]

end WeakStabilityFunction

/-- A weak stability function on an abelian category: a central charge on `AbelianK0 C` sending
every object of nonzero central charge into the semi-closed upper half-plane `ℍ`, expressed by
positivity of `Complex.arg` as for `CategoryTheory.StabilityFunction`. So every nonzero object is
sent into `ℍ ∪ {0}` (BLMNPS, Definition 14.2). -/
structure WeakStabilityFunction (C : Type u) [Category.{v} C] [Abelian C]
    [EssentiallySmall.{w} C] where
  /-- The additive central charge on the abelian Grothendieck group. -/
  centralCharge : AbelianK0 C →+ ℂ
  /-- An object of nonzero central charge is sent into the semi-closed upper half-plane. -/
  arg_pos (X : C) : centralCharge (AbelianK0.of X) ≠ 0 → 0 < (centralCharge (AbelianK0.of X)).arg

namespace WeakStabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (W : WeakStabilityFunction C)

/-! ### The central charge of an object -/

/-- The central charge of an object has nonnegative imaginary part. -/
theorem im_nonneg_centralCharge (X : C) : 0 ≤ (W.centralCharge (AbelianK0.of X)).im :=
  im_nonneg (W.arg_pos X)

/-- The central charges of the ends of a short exact sequence sum to that of the middle term. -/
lemma centralCharge_X₂_eq_add {S : ShortComplex C} (hS : S.ShortExact) :
    W.centralCharge (AbelianK0.of S.X₂) =
      W.centralCharge (AbelianK0.of S.X₁) + W.centralCharge (AbelianK0.of S.X₃) := by
  rw [AbelianK0.of_shortExact hS, map_add]

/-- If the middle term of a short exact sequence has central charge zero, so do its ends. -/
private lemma centralCharge_eq_zero_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₂) = 0) :
    W.centralCharge (AbelianK0.of S.X₁) = 0 ∧ W.centralCharge (AbelianK0.of S.X₃) = 0 := by
  rw [W.centralCharge_X₂_eq_add hS] at h
  exact ⟨eq_zero_of_add_eq_zero (W.arg_pos _) (W.arg_pos _) h,
    eq_zero_of_add_eq_zero (W.arg_pos _) (W.arg_pos _) ((add_comm _ _).trans h)⟩

/-! ### Slopes -/

/-- The slope `μ(X) = −Re Z(X) / Im Z(X)` of an object, and `⊤` when `Im Z(X) = 0` (BLMNPS,
Definition 14.2). -/
noncomputable def slope (X : C) : WithTop ℝ :=
  chargeSlope (W.centralCharge (AbelianK0.of X))

/-- The slope of an object is the slope of its central charge. -/
lemma slope_def (X : C) : W.slope X = chargeSlope (W.centralCharge (AbelianK0.of X)) :=
  (rfl)

/-- An object has slope `⊤` exactly when its central charge is real. -/
theorem slope_eq_top_iff {X : C} : W.slope X = ⊤ ↔ (W.centralCharge (AbelianK0.of X)).im = 0 := by
  rw [slope_def, chargeSlope_eq_top_iff]
  exact ⟨fun h ↦ le_antisymm h (W.im_nonneg_centralCharge X), le_of_eq⟩

/-- Isomorphic objects have equal slopes. -/
theorem slope_eq_of_iso {X Y : C} (e : X ≅ Y) : W.slope X = W.slope Y := by
  rw [slope_def, slope_def, AbelianK0.of_congr e]

/-- **Slopes and the oriented determinant.** For `X` of nonzero central charge, `μ(X) ≤ μ(Y)`
exactly when `Re Z(X) · Im Z(Y) − Im Z(X) · Re Z(Y) ≥ 0`. -/
theorem slope_le_iff_determinant {X Y : C} (hX : W.centralCharge (AbelianK0.of X) ≠ 0) :
    W.slope X ≤ W.slope Y ↔
      0 ≤ (W.centralCharge (AbelianK0.of X)).re * (W.centralCharge (AbelianK0.of Y)).im -
        (W.centralCharge (AbelianK0.of X)).im * (W.centralCharge (AbelianK0.of Y)).re :=
  chargeSlope_le_chargeSlope_iff (W.arg_pos X hX) (W.arg_pos Y)

/-! ### The weak see-saw -/

section SeeSaw

variable {W} {S : ShortComplex C}

/-- The determinant of the central charges of the subobject and the middle term of a short exact
sequence is that of the central charges of the subobject and the quotient. -/
private lemma det_X₁_X₂ (hS : S.ShortExact) :
    (W.centralCharge (AbelianK0.of S.X₁)).re * (W.centralCharge (AbelianK0.of S.X₂)).im -
        (W.centralCharge (AbelianK0.of S.X₁)).im * (W.centralCharge (AbelianK0.of S.X₂)).re =
      (W.centralCharge (AbelianK0.of S.X₁)).re * (W.centralCharge (AbelianK0.of S.X₃)).im -
        (W.centralCharge (AbelianK0.of S.X₁)).im * (W.centralCharge (AbelianK0.of S.X₃)).re := by
  rw [W.centralCharge_X₂_eq_add hS, Complex.add_re, Complex.add_im]
  ring

/-- The determinant of the central charges of the middle term and the quotient of a short exact
sequence is that of the central charges of the subobject and the quotient. -/
private lemma det_X₂_X₃ (hS : S.ShortExact) :
    (W.centralCharge (AbelianK0.of S.X₂)).re * (W.centralCharge (AbelianK0.of S.X₃)).im -
        (W.centralCharge (AbelianK0.of S.X₂)).im * (W.centralCharge (AbelianK0.of S.X₃)).re =
      (W.centralCharge (AbelianK0.of S.X₁)).re * (W.centralCharge (AbelianK0.of S.X₃)).im -
        (W.centralCharge (AbelianK0.of S.X₁)).im * (W.centralCharge (AbelianK0.of S.X₃)).re := by
  rw [W.centralCharge_X₂_eq_add hS, Complex.add_re, Complex.add_im]
  ring

/-- The determinant of the central charges of the quotient and the middle term of a short exact
sequence is that of the central charges of the quotient and the subobject. -/
private lemma det_X₃_X₂ (hS : S.ShortExact) :
    (W.centralCharge (AbelianK0.of S.X₃)).re * (W.centralCharge (AbelianK0.of S.X₂)).im -
        (W.centralCharge (AbelianK0.of S.X₃)).im * (W.centralCharge (AbelianK0.of S.X₂)).re =
      (W.centralCharge (AbelianK0.of S.X₃)).re * (W.centralCharge (AbelianK0.of S.X₁)).im -
        (W.centralCharge (AbelianK0.of S.X₃)).im * (W.centralCharge (AbelianK0.of S.X₁)).re := by
  linear_combination -det_X₂_X₃ (W := W) hS

/-- If an end of a short exact sequence has nonzero central charge, so does its middle term. -/
private lemma centralCharge_X₂_ne_zero (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₁) ≠ 0 ∨ W.centralCharge (AbelianK0.of S.X₃) ≠ 0) :
    W.centralCharge (AbelianK0.of S.X₂) ≠ 0 := fun h₂ ↦
  h.elim (· (W.centralCharge_eq_zero_of_shortExact hS h₂).1)
    (· (W.centralCharge_eq_zero_of_shortExact hS h₂).2)

/-- If the subobject of a short exact sequence has central charge zero, the middle term has the
slope of the quotient. -/
private lemma slope_X₂_eq_slope_X₃ (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₁) = 0) : W.slope S.X₂ = W.slope S.X₃ := by
  rw [slope_def, slope_def, W.centralCharge_X₂_eq_add hS, h, zero_add]

/-- If the quotient of a short exact sequence has central charge zero, the middle term has the
slope of the subobject. -/
private lemma slope_X₂_eq_slope_X₁ (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₃) = 0) : W.slope S.X₂ = W.slope S.X₁ := by
  rw [slope_def, slope_def, W.centralCharge_X₂_eq_add hS, h, add_zero]

/-- **The weak see-saw, first form.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) ≤ μ(E)` exactly when `μ(A) ≤ μ(B)`. -/
theorem slope_X₁_le_slope_X₂_iff (hS : S.ShortExact) :
    W.slope S.X₁ ≤ W.slope S.X₂ ↔ W.slope S.X₁ ≤ W.slope S.X₃ := by
  by_cases h₁ : W.centralCharge (AbelianK0.of S.X₁) = 0
  · rw [slope_X₂_eq_slope_X₃ hS h₁]
  rw [W.slope_le_iff_determinant h₁, W.slope_le_iff_determinant h₁, det_X₁_X₂ hS]

/-- **The weak see-saw, converse of the first form.** In a short exact sequence
`0 → A → E → B → 0` with `Z(A) ≠ 0`, `μ(E) ≤ μ(B)` exactly when `μ(A) ≤ μ(B)`. Without
`Z(A) ≠ 0` this fails: if `Z(A) = 0` then `μ(E) = μ(B)`, while `μ(A) = ⊤`. -/
theorem slope_X₂_le_slope_X₃_iff (hS : S.ShortExact)
    (h₁ : W.centralCharge (AbelianK0.of S.X₁) ≠ 0) :
    W.slope S.X₂ ≤ W.slope S.X₃ ↔ W.slope S.X₁ ≤ W.slope S.X₃ := by
  rw [W.slope_le_iff_determinant (centralCharge_X₂_ne_zero hS (.inl h₁)),
    W.slope_le_iff_determinant h₁, det_X₂_X₃ hS]

/-- **The weak see-saw, first form, continued.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) ≤ μ(B)` implies `μ(E) ≤ μ(B)`. -/
theorem slope_X₂_le_slope_X₃_of_le (hS : S.ShortExact) (h : W.slope S.X₁ ≤ W.slope S.X₃) :
    W.slope S.X₂ ≤ W.slope S.X₃ := by
  by_cases h₁ : W.centralCharge (AbelianK0.of S.X₁) = 0
  · rw [slope_X₂_eq_slope_X₃ hS h₁]
  exact (slope_X₂_le_slope_X₃_iff hS h₁).2 h

/-- **The weak see-saw, strict form.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) < μ(B)` exactly when `μ(E) < μ(B)`. -/
theorem slope_X₁_lt_slope_X₃_iff (hS : S.ShortExact) :
    W.slope S.X₁ < W.slope S.X₃ ↔ W.slope S.X₂ < W.slope S.X₃ := by
  by_cases h₃ : W.centralCharge (AbelianK0.of S.X₃) = 0
  · rw [slope_X₂_eq_slope_X₁ hS h₃]
  rw [← not_le, ← not_le, W.slope_le_iff_determinant h₃, W.slope_le_iff_determinant h₃,
    det_X₃_X₂ hS]

/-- **The weak see-saw, converse of the strict form.** In a short exact sequence
`0 → A → E → B → 0` with `Z(B) ≠ 0`, `μ(A) < μ(E)` exactly when `μ(A) < μ(B)`. Without
`Z(B) ≠ 0` this fails: if `Z(B) = 0` then `μ(E) = μ(A)`, while `μ(B) = ⊤`. -/
theorem slope_X₁_lt_slope_X₂_iff (hS : S.ShortExact)
    (h₃ : W.centralCharge (AbelianK0.of S.X₃) ≠ 0) :
    W.slope S.X₁ < W.slope S.X₂ ↔ W.slope S.X₁ < W.slope S.X₃ := by
  have h := det_X₁_X₂ (W := W) hS
  rw [← not_le, ← not_le, W.slope_le_iff_determinant (centralCharge_X₂_ne_zero hS (.inr h₃)),
    W.slope_le_iff_determinant h₃]
  constructor <;> intro h' h'' <;> apply h' <;> linarith

/-- **The weak see-saw, strict form, continued.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) < μ(E)` implies `μ(A) < μ(B)`. -/
theorem slope_X₁_lt_slope_X₃_of_lt (hS : S.ShortExact) (h : W.slope S.X₁ < W.slope S.X₂) :
    W.slope S.X₁ < W.slope S.X₃ := by
  by_cases h₃ : W.centralCharge (AbelianK0.of S.X₃) = 0
  · rw [slope_X₂_eq_slope_X₁ hS h₃] at h
    exact absurd h (lt_irrefl _)
  exact (slope_X₁_lt_slope_X₂_iff hS h₃).1 h

/-- **The weak see-saw, strict form, continued.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) < μ(E)` implies `μ(E) < μ(B)`. -/
theorem slope_X₂_lt_slope_X₃_of_lt (hS : S.ShortExact) (h : W.slope S.X₁ < W.slope S.X₂) :
    W.slope S.X₂ < W.slope S.X₃ :=
  (slope_X₁_lt_slope_X₃_iff hS).1 (slope_X₁_lt_slope_X₃_of_lt hS h)

end SeeSaw

/-! ### The zero-charge subcategory -/

/-- The zero-charge subcategory `A⁰` (BLMNPS, Definition 14.3): the objects of central charge
zero. It is a Serre class (`CategoryTheory.WeakStabilityFunction.instIsSerreClassZeroCharge`). -/
def zeroCharge : ObjectProperty C :=
  fun X ↦ W.centralCharge (AbelianK0.of X) = 0

/-- An object lies in `A⁰` exactly when its central charge is zero. -/
lemma zeroCharge_def {X : C} : W.zeroCharge X ↔ W.centralCharge (AbelianK0.of X) = 0 :=
  Iff.rfl

/-- **`A⁰` is a Serre class**: it contains the zero objects and is closed under subobjects,
quotients and extensions. -/
instance instIsSerreClassZeroCharge : W.zeroCharge.IsSerreClass where
  exists_zero := ⟨_, isZero_zero C, by
    rw [zeroCharge_def, AbelianK0.of_eq_zero_of_isZero (isZero_zero C), map_zero]⟩
  prop_of_mono i _ hY :=
    (W.centralCharge_eq_zero_of_shortExact (cokernelSequence_shortExact i) hY).1
  prop_of_epi p _ hX :=
    (W.centralCharge_eq_zero_of_shortExact (kernelSequence_shortExact p) hX).2
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [zeroCharge_def, W.centralCharge_X₂_eq_add hS, h₁, h₃, add_zero]

/-- An object of `A⁰` has slope `⊤`. -/
theorem slope_eq_top_of_zeroCharge {X : C} (hX : W.zeroCharge X) : W.slope X = ⊤ := by
  rw [slope_def, hX, chargeSlope_zero]

/-- A zero object has slope `⊤`. -/
theorem slope_eq_top_of_isZero {X : C} (hX : IsZero X) : W.slope X = ⊤ :=
  W.slope_eq_top_of_zeroCharge (W.zeroCharge.prop_of_isZero hX)

/-! ### Semistable and stable objects -/

/-- A nonzero object `X` is semistable when every nonzero proper subobject `Y` has slope at most
that of `X / Y` (BLMNPS, Definition 14.2; Piyaratne–Toda, Definition 2.1). Subobjects are given
by monomorphisms `i : Y ⟶ X`, and `Y` is proper when `cokernel i` is nonzero.
Equivalently, every nonzero subobject has slope at most that of `X`
(`CategoryTheory.WeakStabilityFunction.isSemistable_iff`). -/
structure IsSemistable (X : C) : Prop where
  /-- A semistable object is nonzero. -/
  not_isZero : ¬ IsZero X
  /-- No nonzero proper subobject has larger slope than its quotient. -/
  slope_le_slope_cokernel ⦃Y : C⦄ (i : Y ⟶ X) [Mono i] (hY : ¬ IsZero Y)
    (hQ : ¬ IsZero (cokernel i)) : W.slope Y ≤ W.slope (cokernel i)

/-- A nonzero object `X` is stable when every nonzero proper subobject `Y` has slope smaller than
that of `X / Y` (Piyaratne–Toda, Definition 2.1). Unlike semistability, this is not the same as
every nonzero proper subobject having slope smaller than that of `X`. -/
structure IsStable (X : C) : Prop where
  /-- A stable object is nonzero. -/
  not_isZero : ¬ IsZero X
  /-- Every nonzero proper subobject has smaller slope than its quotient. -/
  slope_lt_slope_cokernel ⦃Y : C⦄ (i : Y ⟶ X) [Mono i] (hY : ¬ IsZero Y)
    (hQ : ¬ IsZero (cokernel i)) : W.slope Y < W.slope (cokernel i)

variable {W}

/-- A stable object is semistable. -/
theorem IsStable.isSemistable {X : C} (h : W.IsStable X) : W.IsSemistable X :=
  ⟨h.not_isZero, fun _ i _ hY hQ ↦ (h.slope_lt_slope_cokernel i hY hQ).le⟩

/-- **Semistability through subobjects** (Piyaratne–Toda, Remark 2.2): a nonzero object is
semistable exactly when every nonzero subobject has slope at most its own. -/
theorem isSemistable_iff {X : C} :
    W.IsSemistable X ↔
      ¬ IsZero X ∧ ∀ ⦃Y : C⦄ (i : Y ⟶ X) [Mono i], ¬ IsZero Y → W.slope Y ≤ W.slope X := by
  refine ⟨fun h ↦ ⟨h.not_isZero, fun Y i _ hY ↦ ?_⟩, fun ⟨hX, h⟩ ↦ ⟨hX, fun Y i _ hY _ ↦ ?_⟩⟩ <;>
    have hS : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
      cokernelSequence_shortExact i
  · by_cases hQ : IsZero (cokernel i)
    · exact (slope_X₂_eq_slope_X₁ hS (W.zeroCharge_def.1 (W.zeroCharge.prop_of_isZero hQ))).ge
    · exact (slope_X₁_le_slope_X₂_iff hS).2 (h.slope_le_slope_cokernel i hY hQ)
  · exact (slope_X₁_le_slope_X₂_iff hS).1 (h i hY)

/-- A nonzero subobject of a semistable object has slope at most that of the object. -/
theorem IsSemistable.slope_le_of_mono {X Y : C} (h : W.IsSemistable X) (i : Y ⟶ X) [Mono i]
    (hY : ¬ IsZero Y) : W.slope Y ≤ W.slope X :=
  (isSemistable_iff.1 h).2 i hY

/-- A nonzero quotient of a semistable object has slope at least that of the object. -/
theorem IsSemistable.slope_le_of_epi {X Y : C} (h : W.IsSemistable X) (p : X ⟶ Y) [Epi p] :
    W.slope X ≤ W.slope Y := by
  have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := kernelSequence_shortExact p
  by_cases hK : IsZero (kernel p)
  · exact (slope_X₂_eq_slope_X₃ hS (W.zeroCharge_def.1 (W.zeroCharge.prop_of_isZero hK))).le
  · exact slope_X₂_le_slope_X₃_of_le hS
      ((slope_X₁_le_slope_X₂_iff hS).1 (h.slope_le_of_mono (kernel.ι p) hK))

/-- The predicate `IsSemistable` is invariant under isomorphism of objects. -/
theorem isSemistable_iff_of_iso {X Y : C} (e : X ≅ Y) : W.IsSemistable X ↔ W.IsSemistable Y := by
  have transport {A B : C} (e : A ≅ B) (hA : W.IsSemistable A) : W.IsSemistable B := by
    refine isSemistable_iff.2 ⟨fun hB ↦ hA.not_isZero (hB.of_iso e), fun Y i _ hY ↦ ?_⟩
    rw [← W.slope_eq_of_iso e]
    exact hA.slope_le_of_mono (i ≫ e.inv) hY
  exact ⟨transport e, transport e.symm⟩

/-- A nonzero morphism between semistable objects does not decrease the slope. -/
theorem IsSemistable.slope_le_of_ne_zero {X Y : C} (hX : W.IsSemistable X)
    (hY : W.IsSemistable Y) {f : X ⟶ Y} (hf : f ≠ 0) : W.slope X ≤ W.slope Y := by
  have hI : ¬ IsZero (Abelian.coimage f) := fun h ↦ hf (by
    rw [← Abelian.coimage.fac f, h.eq_of_src (Abelian.factorThruCoimage f) 0, comp_zero])
  exact (hX.slope_le_of_epi (Abelian.coimage.π f)).trans
    (hY.slope_le_of_mono (Abelian.factorThruCoimage f) hI)

/-- **Hom-vanishing**: there are no nonzero morphisms from a semistable object to a semistable
object of strictly smaller slope. -/
theorem IsSemistable.hom_eq_zero_of_slope_lt {X Y : C} (hX : W.IsSemistable X)
    (hY : W.IsSemistable Y) (h : W.slope Y < W.slope X) (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  exact h.not_ge (hX.slope_le_of_ne_zero hY hf)

/-- **Objects of real central charge are semistable**: a nonzero object `X` with
`Im Z(X) = 0` is semistable, of slope `⊤` (`CategoryTheory.WeakStabilityFunction.slope_eq_top_iff`).
Every nonzero proper subobject `Y` has a quotient `X / Y` with `Im Z(X / Y) = −Im Z(Y) ≤ 0`, so of
slope `⊤`. -/
theorem isSemistable_of_im_eq_zero {X : C} (hX : ¬ IsZero X)
    (h : (W.centralCharge (AbelianK0.of X)).im = 0) : W.IsSemistable X := by
  refine ⟨hX, fun Y i _ _ _ ↦ ?_⟩
  have hS : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
    cokernelSequence_shortExact i
  have hsum := congrArg Complex.im (W.centralCharge_X₂_eq_add hS)
  rw [Complex.add_im] at hsum
  have hQ : W.slope (cokernel i) = ⊤ := W.slope_eq_top_iff.2 <| le_antisymm
    (by linarith [W.im_nonneg_centralCharge Y]) (W.im_nonneg_centralCharge _)
  rw [hQ]
  exact le_top

/-- A nonzero object of `A⁰` is semistable, of slope `⊤`
(`CategoryTheory.WeakStabilityFunction.slope_eq_top_of_zeroCharge`). -/
theorem isSemistable_of_zeroCharge {X : C} (hX : ¬ IsZero X) (h : W.zeroCharge X) :
    W.IsSemistable X :=
  isSemistable_of_im_eq_zero hX (by rw [h, Complex.zero_im])

end WeakStabilityFunction

end CategoryTheory
