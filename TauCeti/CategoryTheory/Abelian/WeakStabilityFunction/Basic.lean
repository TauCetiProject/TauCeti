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
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Weak stability functions on abelian categories

A `CategoryTheory.WeakStabilityFunction` on an abelian category `C` is a central charge
`Z : AbelianK0 C →+ ℂ` that sends every nonzero object into `ℍ ∪ {0}`, where `ℍ` is the
semi-closed upper half-plane `{z : Im z > 0} ∪ ℝ_{<0}` of a stability function
(`CategoryTheory.StabilityFunction`). Unlike a stability function, it may vanish on nonzero
objects: on a polarized surface, slope stability sends a skyscraper sheaf to `0`
(Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in families*, Definition 14.2).

Since `Z` may vanish, phases are replaced by slopes `μ(E) = −Re Z(E) / Im Z(E)` in `WithTop ℝ`,
with `μ(E) = +∞` when `Im Z(E) = 0`. A nonzero object `E` is semistable when every nonzero proper
subobject `F ⊂ E` has `μ(F) ≤ μ(E/F)`, and stable when `μ(F) < μ(E/F)` (Piyaratne–Toda,
Definition 2.1).

## Main definitions

* `Complex.chargeSlope`: the slope `−Re z / Im z` of a complex
  number `z`, and `⊤` when `Im z ≤ 0`.
* `CategoryTheory.WeakStabilityFunction.slope`: the slope of an object.
* `CategoryTheory.WeakStabilityFunction.zeroCharge`: the objects of central charge zero, the
  subcategory `A⁰` of BLMNPS, Definition 14.3.
* `CategoryTheory.WeakStabilityFunction.IsSemistable`,
  `CategoryTheory.WeakStabilityFunction.IsStable`: semistable and stable objects.
* `CategoryTheory.WeakStabilityFunction.op`: the weak stability function on `Cᵒᵖ` with the same
  central charge on each object.

## Main results

* `CategoryTheory.WeakStabilityFunction.slope_le_iff_determinant`: for `X` of nonzero charge,
  `μ(X) ≤ μ(Y)` exactly when the oriented determinant of `Z(X)` and `Z(Y)` is nonnegative.
* `CategoryTheory.WeakStabilityFunction.instIsSerreClassZeroCharge`: `A⁰` is a Serre class.
* The weak see-saw for a short exact sequence `0 → A → E → B → 0`:
  `μ(A) ≤ μ(E) ↔ μ(A) ≤ μ(B)` (`slope_X₁_le_slope_X₂_iff`), and these imply `μ(E) ≤ μ(B)`
  (`slope_X₂_le_slope_X₃_of_le`), with the converse when `Z(A) ≠ 0` (`slope_X₂_le_slope_X₃_iff`);
  `μ(A) < μ(B) ↔ μ(E) < μ(B)` (`slope_X₁_lt_slope_X₃_iff`), and `μ(A) < μ(E)` implies both
  (`slope_X₁_lt_slope_X₃_of_lt`, `slope_X₂_lt_slope_X₃_of_lt`), with the converse when
  `Z(B) ≠ 0` (`slope_X₁_lt_slope_X₂_iff`); `μ(B) < μ(E)` implies `μ(E) < μ(A)`
  (`slope_X₂_lt_slope_X₁_of_lt`), and then `A ≠ 0` (`slope_lt_slope_kernel`, for the kernel of a
  quotient); and `min μ(A) μ(B) ≤ μ(E)` (`min_slope_X₁_slope_X₃_le_slope_X₂`). The sequence need not
  have nonzero ends. Unlike for a stability function, `μ(A) < μ(B)` does not imply `μ(A) < μ(E)`
  when `Z(B) = 0`. Finally, `μ(B) = ⊤ ↔ Im Z(E) ≤ Im Z(A)` (`slope_X₃_eq_top_iff`).
* `CategoryTheory.WeakStabilityFunction.slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero`,
  `CategoryTheory.WeakStabilityFunction.slope_X₂_eq_slope_X₁_of_centralCharge_X₃_eq_zero`: an end
  of central charge zero does not change the slope of the middle term.
* `CategoryTheory.WeakStabilityFunction.isSemistable_iff`: a nonzero object is semistable exactly
  when every nonzero subobject has slope at most its own (Piyaratne–Toda, Remark 2.2).
* `CategoryTheory.WeakStabilityFunction.isSemistable_of_im_eq_zero`: a nonzero object with
  `Im Z = 0`, in particular a nonzero object of `A⁰`, is semistable; its slope is `⊤` by
  `CategoryTheory.WeakStabilityFunction.slope_eq_top_iff`.
* `CategoryTheory.WeakStabilityFunction.IsSemistable.hom_eq_zero_of_slope_lt`: there are no
  nonzero morphisms from a semistable object to a semistable object of smaller slope.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), §14.1, Definitions 14.2
  and 14.3.
* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1, Definition 2.1 and
  Remark 2.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `DerivedAlgGeo/CategoryTheory/Abelian/Stability/Weak/SlopeGeometry.lean`
  (MIT licence), for `Complex.chargeSlope`, the slope of an object and the order of the
  semistability lemmas; the statements and proofs here are redone on `AbelianK0`.
-/

public section

open TauCeti

namespace Complex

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

/-- **Slopes and the oriented determinant.** For `z ∈ ℍ` and `w ∈ ℍ ∪ {0}`, the slope of `z` is
at most that of `w` exactly when `Re z · Im w − Im z · Re w ≥ 0`. The lemma is false for `z = 0`:
`chargeSlope 0 = ⊤`, while the determinant of `0` and `w` vanishes. -/
theorem chargeSlope_le_chargeSlope_iff {z w : ℂ} (hz : 0 < z.arg) (hw : w ≠ 0 → 0 < w.arg) :
    chargeSlope z ≤ chargeSlope w ↔ 0 ≤ z.re * w.im - z.im * w.re := by
  rcases eq_or_ne w 0 with rfl | hw₀
  · simp
  obtain hzi | ⟨hzi, hzr⟩ := Complex.arg_pos_iff.1 hz <;>
    obtain hwi | ⟨hwi, hwr⟩ := Complex.arg_pos_iff.1 (hw hw₀)
  · rw [chargeSlope_of_im_pos hzi, chargeSlope_of_im_pos hwi, WithTop.coe_le_coe,
      div_le_div_iff₀ hzi hwi]
    constructor <;> intro h <;> linarith
  · rw [chargeSlope_of_im_nonpos hwi.le, hwi]
    simp only [le_top, mul_zero, zero_sub, true_iff]
    nlinarith
  · rw [chargeSlope_of_im_nonpos hzi.le, chargeSlope_of_im_pos hwi, hzi, zero_mul, sub_zero]
    exact iff_of_false (by simp) (by nlinarith)
  · rw [chargeSlope_of_im_nonpos hzi.le, chargeSlope_of_im_nonpos hwi.le, hzi, hwi]
    simp

end Complex

namespace CategoryTheory

open Limits

universe w v u

/-- A weak stability function on an abelian category: a central charge on `AbelianK0 C` sending
every object of nonzero central charge into the semi-closed upper half-plane `ℍ`, expressed by
positivity of `Complex.arg` as for `CategoryTheory.StabilityFunction`. So every nonzero object is
sent into `ℍ ∪ {0}` (BLMNPS, Definition 14.2). -/
@[ext]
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
theorem im_centralCharge_nonneg (X : C) : 0 ≤ (W.centralCharge (AbelianK0.of X)).im := by
  by_cases h : W.centralCharge (AbelianK0.of X) = 0
  · rw [h, Complex.zero_im]
  · exact Complex.arg_nonneg_iff.1 (W.arg_pos X h).le

/-- If the middle term of a short exact sequence has central charge zero, so do its ends. -/
private lemma centralCharge_eq_zero_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₂) = 0) :
    W.centralCharge (AbelianK0.of S.X₁) = 0 ∧ W.centralCharge (AbelianK0.of S.X₃) = 0 := by
  rw [AbelianK0.map_of_shortExact W.centralCharge hS] at h
  by_cases h₁ : W.centralCharge (AbelianK0.of S.X₁) = 0
  · exact ⟨h₁, by rwa [h₁, zero_add] at h⟩
  by_cases h₃ : W.centralCharge (AbelianK0.of S.X₃) = 0
  · exact absurd (by rwa [h₃, add_zero] at h) h₁
  · have h₀ := Complex.arg_add_pos (W.arg_pos _ h₁) (W.arg_pos _ h₃)
    rw [h, Complex.arg_zero] at h₀
    exact (lt_irrefl 0 h₀).elim

/-! ### Slopes -/

/-- The slope `μ(X) = −Re Z(X) / Im Z(X)` of an object, and `⊤` when `Im Z(X) = 0` (BLMNPS,
Definition 14.2). -/
noncomputable def slope (X : C) : WithTop ℝ :=
  (W.centralCharge (AbelianK0.of X)).chargeSlope

/-- The slope of an object is the slope of its central charge. -/
lemma slope_def (X : C) : W.slope X = (W.centralCharge (AbelianK0.of X)).chargeSlope :=
  (rfl)

/-- An object has slope `⊤` exactly when its central charge is real. -/
theorem slope_eq_top_iff {X : C} : W.slope X = ⊤ ↔ (W.centralCharge (AbelianK0.of X)).im = 0 := by
  rw [slope_def, Complex.chargeSlope_eq_top_iff]
  exact ⟨fun h ↦ le_antisymm h (W.im_centralCharge_nonneg X), le_of_eq⟩

/-- Isomorphic objects have equal slopes. -/
theorem slope_eq_of_iso {X Y : C} (e : X ≅ Y) : W.slope X = W.slope Y := by
  rw [slope_def, slope_def, AbelianK0.of_congr e]

/-- A finite lower bound on the slope is a linear inequality in the two components of the
charge. This includes real charges, which are necessarily nonpositive. -/
theorem coe_le_slope_iff {X : C} {b : ℝ} :
    (b : WithTop ℝ) ≤ W.slope X ↔
      b * (W.centralCharge (AbelianK0.of X)).im ≤ -(W.centralCharge (AbelianK0.of X)).re := by
  have hi : 0 < (⟨-b, 1⟩ : ℂ).im := zero_lt_one
  simpa only [slope_def, Complex.chargeSlope_of_im_pos hi, neg_neg, div_one, one_mul,
    sub_nonneg, neg_mul, le_neg] using
    Complex.chargeSlope_le_chargeSlope_iff (Complex.arg_pos_iff.mpr (.inl hi)) (W.arg_pos X)

/-- A finite upper bound on the slope requires positive imaginary part and a linear
inequality in the two components of the charge. -/
theorem slope_le_coe_iff {X : C} {b : ℝ} :
    W.slope X ≤ (b : WithTop ℝ) ↔ 0 < (W.centralCharge (AbelianK0.of X)).im ∧
      -(W.centralCharge (AbelianK0.of X)).re ≤ b * (W.centralCharge (AbelianK0.of X)).im := by
  rcases (W.im_centralCharge_nonneg X).eq_or_lt with h | h
  · simp [W.slope_eq_top_iff.mpr h.symm, h.not_lt]
  · rw [slope_def, Complex.chargeSlope_of_im_pos h, WithTop.coe_le_coe, div_le_iff₀ h,
      and_iff_right h]

/-- **Slopes and the oriented determinant.** For `X` of nonzero central charge, `μ(X) ≤ μ(Y)`
exactly when `Re Z(X) · Im Z(Y) − Im Z(X) · Re Z(Y) ≥ 0`. -/
theorem slope_le_iff_determinant {X Y : C} (hX : W.centralCharge (AbelianK0.of X) ≠ 0) :
    W.slope X ≤ W.slope Y ↔
      0 ≤ (W.centralCharge (AbelianK0.of X)).re * (W.centralCharge (AbelianK0.of Y)).im -
        (W.centralCharge (AbelianK0.of X)).im * (W.centralCharge (AbelianK0.of Y)).re :=
  Complex.chargeSlope_le_chargeSlope_iff (W.arg_pos X hX) (W.arg_pos Y)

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
  rw [AbelianK0.map_of_shortExact W.centralCharge hS, Complex.add_re, Complex.add_im]
  ring

/-- The determinant of the central charges of the middle term and the quotient of a short exact
sequence is that of the central charges of the subobject and the quotient. -/
private lemma det_X₂_X₃ (hS : S.ShortExact) :
    (W.centralCharge (AbelianK0.of S.X₂)).re * (W.centralCharge (AbelianK0.of S.X₃)).im -
        (W.centralCharge (AbelianK0.of S.X₂)).im * (W.centralCharge (AbelianK0.of S.X₃)).re =
      (W.centralCharge (AbelianK0.of S.X₁)).re * (W.centralCharge (AbelianK0.of S.X₃)).im -
        (W.centralCharge (AbelianK0.of S.X₁)).im * (W.centralCharge (AbelianK0.of S.X₃)).re := by
  rw [AbelianK0.map_of_shortExact W.centralCharge hS, Complex.add_re, Complex.add_im]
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
theorem slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₁) = 0) : W.slope S.X₂ = W.slope S.X₃ := by
  rw [slope_def, slope_def, AbelianK0.map_of_shortExact W.centralCharge hS, h, zero_add]

/-- If the quotient of a short exact sequence has central charge zero, the middle term has the
slope of the subobject. -/
theorem slope_X₂_eq_slope_X₁_of_centralCharge_X₃_eq_zero (hS : S.ShortExact)
    (h : W.centralCharge (AbelianK0.of S.X₃) = 0) : W.slope S.X₂ = W.slope S.X₁ := by
  rw [slope_def, slope_def, AbelianK0.map_of_shortExact W.centralCharge hS, h, add_zero]

/-- **The weak see-saw, first form.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) ≤ μ(E)` exactly when `μ(A) ≤ μ(B)`. -/
theorem slope_X₁_le_slope_X₂_iff (hS : S.ShortExact) :
    W.slope S.X₁ ≤ W.slope S.X₂ ↔ W.slope S.X₁ ≤ W.slope S.X₃ := by
  by_cases h₁ : W.centralCharge (AbelianK0.of S.X₁) = 0
  · rw [slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero hS h₁]
  rw [W.slope_le_iff_determinant h₁, W.slope_le_iff_determinant h₁, det_X₁_X₂ hS]

/-- **The weak see-saw, converse of the first form.** In a short exact sequence
`0 → A → E → B → 0` with `Z(A) ≠ 0`, `μ(E) ≤ μ(B)` exactly when `μ(A) ≤ μ(B)`. Without
`Z(A) ≠ 0` this can fail: if `Z(A) = 0` then `μ(E) = μ(B)`, while `μ(A) = ⊤`. -/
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
  · rw [slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero hS h₁]
  exact (slope_X₂_le_slope_X₃_iff hS h₁).2 h

/-- **The weak see-saw, strict form.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) < μ(B)` exactly when `μ(E) < μ(B)`. -/
theorem slope_X₁_lt_slope_X₃_iff (hS : S.ShortExact) :
    W.slope S.X₁ < W.slope S.X₃ ↔ W.slope S.X₂ < W.slope S.X₃ := by
  by_cases h₃ : W.centralCharge (AbelianK0.of S.X₃) = 0
  · rw [slope_X₂_eq_slope_X₁_of_centralCharge_X₃_eq_zero hS h₃]
  rw [← not_le, ← not_le, W.slope_le_iff_determinant h₃, W.slope_le_iff_determinant h₃,
    det_X₃_X₂ hS]

/-- **The weak see-saw, converse of the strict form.** In a short exact sequence
`0 → A → E → B → 0` with `Z(B) ≠ 0`, `μ(A) < μ(E)` exactly when `μ(A) < μ(B)`. Without
`Z(B) ≠ 0` this can fail: if `Z(B) = 0` then `μ(E) = μ(A)`, while `μ(B) = ⊤`. -/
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
  · rw [slope_X₂_eq_slope_X₁_of_centralCharge_X₃_eq_zero hS h₃] at h
    exact absurd h (lt_irrefl _)
  exact (slope_X₁_lt_slope_X₂_iff hS h₃).1 h

/-- **The weak see-saw, strict form, continued.** In a short exact sequence `0 → A → E → B → 0`,
`μ(A) < μ(E)` implies `μ(E) < μ(B)`. -/
theorem slope_X₂_lt_slope_X₃_of_lt (hS : S.ShortExact) (h : W.slope S.X₁ < W.slope S.X₂) :
    W.slope S.X₂ < W.slope S.X₃ :=
  (slope_X₁_lt_slope_X₃_iff hS).1 (slope_X₁_lt_slope_X₃_of_lt hS h)

/-- **The weak see-saw for a small quotient.** In a short exact sequence `0 → A → E → B → 0`,
`μ(B) < μ(E)` implies `μ(E) < μ(A)`. -/
theorem slope_X₂_lt_slope_X₁_of_lt (hS : S.ShortExact) (h : W.slope S.X₃ < W.slope S.X₂) :
    W.slope S.X₂ < W.slope S.X₁ :=
  not_le.1 fun h₁ ↦ h.not_ge (slope_X₂_le_slope_X₃_of_le hS ((slope_X₁_le_slope_X₂_iff hS).1 h₁))

/-- **The weak see-saw for the kernel of a quotient.** If a quotient `Q` of `X` has slope less than
that of `X`, the kernel of `X ⟶ Q` is nonzero, of slope greater than that of `X`. -/
theorem slope_lt_slope_kernel {X Q : C} (p : X ⟶ Q) [Epi p] (h : W.slope Q < W.slope X) :
    ¬ IsZero (kernel p) ∧ W.slope X < W.slope (kernel p) :=
  -- This is `ShortComplex.kernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := kernelSequence_shortExact p
  ⟨fun hK ↦ h.ne' (slope_X₂_eq_slope_X₃_of_centralCharge_X₁_eq_zero hS
    (by rw [AbelianK0.of_eq_zero_of_isZero hK, map_zero])), slope_X₂_lt_slope_X₁_of_lt hS h⟩

/-- **The weak see-saw, lower bound.** In a short exact sequence `0 → A → E → B → 0`, the slope of
`E` is at least the smaller of the slopes of `A` and `B`. -/
theorem min_slope_X₁_slope_X₃_le_slope_X₂ (hS : S.ShortExact) :
    min (W.slope S.X₁) (W.slope S.X₃) ≤ W.slope S.X₂ := by
  rcases le_or_gt (W.slope S.X₁) (W.slope S.X₃) with h | h
  · exact min_le_of_left_le ((slope_X₁_le_slope_X₂_iff hS).2 h)
  · exact min_le_of_right_le (not_lt.1 fun h' ↦ h.not_gt ((slope_X₁_lt_slope_X₃_iff hS).2 h'))

/-- In a short exact sequence `0 → A → E → B → 0`, `μ(B) = ⊤` exactly when
`Im Z(E) ≤ Im Z(A)`. -/
theorem slope_X₃_eq_top_iff (hS : S.ShortExact) :
    W.slope S.X₃ = ⊤ ↔
      (W.centralCharge (AbelianK0.of S.X₂)).im ≤ (W.centralCharge (AbelianK0.of S.X₁)).im := by
  have h₃ := W.im_centralCharge_nonneg S.X₃
  rw [W.slope_eq_top_iff, AbelianK0.map_of_shortExact W.centralCharge hS, Complex.add_im]
  constructor <;> intro h <;> linarith

end SeeSaw

/-! ### The zero-charge subcategory -/

/-- The zero-charge subcategory `A⁰` (BLMNPS, Definition 14.3): the objects of central charge
zero. It is a Serre class (`CategoryTheory.WeakStabilityFunction.instIsSerreClassZeroCharge`). -/
def zeroCharge : ObjectProperty C :=
  fun X ↦ W.centralCharge (AbelianK0.of X) = 0

/-- An object lies in `A⁰` exactly when its central charge is zero. -/
@[simp]
lemma zeroCharge_def {X : C} : W.zeroCharge X ↔ W.centralCharge (AbelianK0.of X) = 0 :=
  Iff.rfl

/-- **`A⁰` is a Serre class**: it contains the zero objects and is closed under subobjects,
quotients and extensions. -/
instance instIsSerreClassZeroCharge : W.zeroCharge.IsSerreClass where
  exists_zero := ⟨_, isZero_zero C, by
    rw [zeroCharge_def, AbelianK0.of_eq_zero_of_isZero (isZero_zero C), map_zero]⟩
  prop_of_mono i _ hY := by
    simpa using (W.centralCharge_eq_zero_of_shortExact (cokernelSequence_shortExact i)
      (by simpa using hY)).1
  prop_of_epi p _ hX := by
    simpa using (W.centralCharge_eq_zero_of_shortExact (kernelSequence_shortExact p)
      (by simpa using hX)).2
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [zeroCharge_def, AbelianK0.map_of_shortExact W.centralCharge hS, W.zeroCharge_def.1 h₁,
      W.zeroCharge_def.1 h₃, add_zero]

/-- An object of `A⁰` has slope `⊤`. -/
theorem slope_eq_top_of_zeroCharge {X : C} (hX : W.zeroCharge X) : W.slope X = ⊤ := by
  rw [slope_def, W.zeroCharge_def.1 hX, Complex.chargeSlope_zero]

/-- A zero object has slope `⊤`. -/
theorem slope_eq_top_of_isZero {X : C} (hX : IsZero X) : W.slope X = ⊤ :=
  W.slope_eq_top_of_zeroCharge (W.zeroCharge.prop_of_isZero hX)

open ZeroObject in
/-- The zero object has slope `⊤`. -/
@[simp]
theorem slope_zero : W.slope (0 : C) = ⊤ :=
  W.slope_eq_top_of_isZero (isZero_zero C)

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
    have hS := cokernelSequence_shortExact i
  · by_cases hQ : IsZero (cokernel i)
    · simpa using (slope_X₂_eq_slope_X₁_of_centralCharge_X₃_eq_zero hS
        (by simpa using W.zeroCharge.prop_of_isZero hQ)).ge
    · simpa using (slope_X₁_le_slope_X₂_iff hS).2
        (by simpa using h.slope_le_slope_cokernel i hY hQ)
  · simpa using (slope_X₁_le_slope_X₂_iff hS).1 (by simpa using h i hY)

/-- A nonzero subobject of a semistable object has slope at most that of the object. -/
theorem IsSemistable.slope_le_of_mono {X Y : C} (h : W.IsSemistable X) (i : Y ⟶ X) [Mono i]
    (hY : ¬ IsZero Y) : W.slope Y ≤ W.slope X :=
  (isSemistable_iff.1 h).2 i hY

/-- A quotient of a semistable object has slope at least that of the object. -/
theorem IsSemistable.slope_le_of_epi {X Y : C} (h : W.IsSemistable X) (p : X ⟶ Y) [Epi p] :
    W.slope X ≤ W.slope Y :=
  not_lt.1 fun hlt ↦
    have ⟨hK, hlt'⟩ := slope_lt_slope_kernel p hlt
    hlt'.not_ge (h.slope_le_of_mono (kernel.ι p) hK)

/-- The predicate `IsSemistable` is invariant under isomorphism of objects. -/
theorem isSemistable_iff_of_iso {X Y : C} (e : X ≅ Y) : W.IsSemistable X ↔ W.IsSemistable Y := by
  have transport {A B : C} (e : A ≅ B) (hA : W.IsSemistable A) : W.IsSemistable B := by
    refine isSemistable_iff.2 ⟨fun hB ↦ hA.not_isZero (hB.of_iso e), fun Y i _ hY ↦ ?_⟩
    rw [← W.slope_eq_of_iso e]
    exact hA.slope_le_of_mono (i ≫ e.inv) hY
  exact ⟨transport e, transport e.symm⟩

/-- Semistability is invariant under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms W.IsSemistable :=
  ⟨fun e h ↦ (isSemistable_iff_of_iso e).1 h⟩

/-- The predicate `IsStable` is invariant under isomorphism of objects. -/
theorem isStable_iff_of_iso {X Y : C} (e : X ≅ Y) : W.IsStable X ↔ W.IsStable Y := by
  have transport {A B : C} (e : A ≅ B) (hA : W.IsStable A) : W.IsStable B := by
    refine ⟨fun hB ↦ hA.not_isZero (hB.of_iso e), fun Y i _ hY hQ ↦ ?_⟩
    have c := cokernelCompIsIso e.inv i
    rw [← W.slope_eq_of_iso c]
    exact hA.slope_lt_slope_cokernel (i ≫ e.inv) hY fun h ↦ hQ (h.of_iso c.symm)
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
`Im Z(X) = 0` is semistable; its slope is `⊤` by
`CategoryTheory.WeakStabilityFunction.slope_eq_top_iff`. -/
theorem isSemistable_of_im_eq_zero {X : C} (hX : ¬ IsZero X)
    (h : (W.centralCharge (AbelianK0.of X)).im = 0) : W.IsSemistable X :=
  ⟨hX, fun _ i _ _ _ ↦ le_top.trans_eq ((slope_X₃_eq_top_iff (cokernelSequence_shortExact i)).2
    (h.trans_le (W.im_centralCharge_nonneg _))).symm⟩

/-- A nonzero object of `A⁰` is semistable; its slope is `⊤` by
`CategoryTheory.WeakStabilityFunction.slope_eq_top_of_zeroCharge`. -/
theorem isSemistable_of_zeroCharge {X : C} (hX : ¬ IsZero X) (h : W.zeroCharge X) :
    W.IsSemistable X :=
  isSemistable_of_im_eq_zero hX (by rw [W.zeroCharge_def.1 h, Complex.zero_im])

/-! ### The opposite category -/

variable (W) in
/-- A weak stability function on `C` gives one on `Cᵒᵖ`, with the same central charge on each
object: a short exact sequence `X₁ ⟶ X₂ ⟶ X₃` of `Cᵒᵖ` comes from the short exact sequence
`X₃ ⟶ X₂ ⟶ X₁` of `C`. -/
noncomputable def op : WeakStabilityFunction.{w} Cᵒᵖ where
  centralCharge := AbelianK0.lift
    { obj X := W.centralCharge (AbelianK0.of X.unop)
      -- The terms of `S.unop` are those of `S` in reverse order, by definition of
      -- `CategoryTheory.ShortComplex.unop`.
      map_shortExact _ hS :=
        (AbelianK0.map_of_shortExact W.centralCharge hS.unop).trans (add_comm _ _) }
  arg_pos X := by
    rw [AbelianK0.lift_of]
    exact W.arg_pos X.unop

variable (W) in
/-- The central charge of `X` for `W.op` is that of `X.unop` for `W`. -/
@[simp]
theorem op_centralCharge_of (X : Cᵒᵖ) :
    W.op.centralCharge (AbelianK0.of X) = W.centralCharge (AbelianK0.of X.unop) :=
  AbelianK0.lift_of _ X

variable (W) in
/-- The slope of `X` for `W.op` is that of `X.unop` for `W`. -/
@[simp]
theorem slope_op (X : Cᵒᵖ) : W.op.slope X = W.slope X.unop := by
  rw [slope_def, slope_def, op_centralCharge_of]

end WeakStabilityFunction

end CategoryTheory
