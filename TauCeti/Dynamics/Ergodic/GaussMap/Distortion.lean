/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Cylinder
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Distortion of the inverse branches of the Gauss map

For a word `w` of positive letters with word matrix `W`, write `(r, q) = (W₁₀, W₁₁)` for the bottom
row of `W`. The inverse word `v_w = TauCeti.gaussInverseWord w` is the fractional linear map of
`W` on `[0, ∞)`, so its derivative at `y ≥ 0` is `(-1) ^ n / (r y + q) ^ 2`, where `n` is the
length of `w`. Since `r ≤ q`, the denominator `r y + q` stays between `q` and `2 q` on `[0, 1]`.
This gives the two estimates behind the metric theory of continued fractions:

* *bounded distortion*: on `[0, 1]` the absolute derivative of `v_w` varies by a factor of at
  most `4`, and its logarithm is `2`-Lipschitz on `[0, ∞)`, uniformly in the word;
* *uniform shrinking*: `q` is at least the Fibonacci number `fib (n + 1)`, so `v_w` maps `[0, 1]`
  onto an interval of length at most `1 / fib (n + 1) ^ 2`, and every cylinder of length `n` has
  diameter at most `1 / fib (n + 1) ^ 2`.

By the change of variables formula, bounded distortion makes the Gauss cylinders almost
independent of later digits for Lebesgue measure `m` on `(0, 1)`: for every word `w` of length
`n` and every Borel set `B`,
`m (C_w) m (B) / 4 ≤ m (C_w ∩ T^{-n} B) ≤ 4 m (C_w) m (B)`.
This comparison, with its explicit constant `4`, is what makes the tail events of the Gauss map
trivial, and hence gives exactness, mixing and ergodicity of the Gauss measure.

## Main statements

* `TauCeti.hasDerivAt_gaussInverseWord`, `TauCeti.abs_deriv_gaussInverseWord`: the derivative of
  an inverse word and its absolute value `(r y + q) ^ (-2)`.
* `TauCeti.abs_deriv_gaussInverseWord_le_four_mul`,
  `TauCeti.abs_log_abs_deriv_gaussInverseWord_sub_le`: bounded distortion of inverse words.
* `TauCeti.gaussInverseWord_sub`: the exact difference `v_w x - v_w y`.
* `TauCeti.fib_length_add_one_le_gaussWordMatrix_one_one`: the Fibonacci lower bound for `q`.
* `TauCeti.abs_gaussInverseWord_sub_le`, `TauCeti.abs_sub_le_of_mem_gaussCylinder`: inverse words
  and cylinders of length `n` have diameter at most `1 / fib (n + 1) ^ 2`.
* `TauCeti.volume_image_gaussInverseWord`: the change of variables formula for inverse words.
* `TauCeti.volume_restrict_gaussCylinder_inter_preimage_le`,
  `TauCeti.volume_restrict_gaussCylinder_mul_le`: the constant-four comparison of
  `m (C_w ∩ T^{-n} B)` with `m (C_w) m (B)`.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Exercise 2.5 and Appendix A.2.
* A. Ya. Khinchin, *Continued fractions*, University of Chicago Press, 1964, Chapters I and III.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### Derivatives of inverse words -/

/-- **Derivative of an inverse word.** For a word of positive letters and `0 ≤ y`, the inverse
word has derivative `(-1) ^ n / (r y + q) ^ 2` at `y`, where `n = w.length` and `(r, q)` is the
bottom row of the word matrix. The sign `(-1) ^ n` records that inverse words of odd length
reverse orientation. -/
theorem hasDerivAt_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (gaussInverseWord w)
      ((-1) ^ w.length / (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ^ 2) y := by
  induction w with
  | nil => simpa using hasDerivAt_id y
  | cons a w ih =>
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have hd := gaussWordMatrix_one_zero_mul_add_one_one_pos hw' hy
    have hN : 0 ≤ gaussWordMatrix w 0 0 * y + gaussWordMatrix w 0 1 := by
      have := gaussWordMatrix_nonneg w 0 0
      have := gaussWordMatrix_nonneg w 0 1
      positivity
    have hpos : (a : ℝ) + gaussInverseWord w y ≠ 0 := by
      have := gaussInverseWord_nonneg w hy
      positivity
    have hfun : gaussInverseWord (a :: w) = fun y => ((a : ℝ) + gaussInverseWord w y)⁻¹ :=
      funext (gaussInverseWord_cons a w)
    rw [hfun]
    convert ((ih hw').const_add (a : ℝ)).inv hpos using 1
    rw [gaussWordMatrix_cons_apply_one_zero, gaussWordMatrix_cons_apply_one_one,
      gaussInverseWord_eq_div hw' hy, List.length_cons, pow_succ]
    -- The new denominator is `(W₀₀ y + W₀₁) + a (r y + q)`.
    have hd' : 0 < (gaussWordMatrix w 0 0 + a * gaussWordMatrix w 1 0) * y +
        (gaussWordMatrix w 0 1 + a * gaussWordMatrix w 1 1) := by
      nlinarith
    rw [add_div' _ _ _ hd.ne', div_pow, div_div_eq_mul_div]
    field_simp
    ring

/-- The derivative of an inverse word of positive letters at `y ≥ 0`. -/
theorem deriv_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    deriv (gaussInverseWord w) y =
      (-1) ^ w.length / (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ^ 2 :=
  (hasDerivAt_gaussInverseWord hw hy).deriv

/-- The absolute derivative of an inverse word of positive letters at `y ≥ 0` is
`(r y + q) ^ (-2)`, where `(r, q)` is the bottom row of the word matrix. -/
theorem abs_deriv_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    |deriv (gaussInverseWord w) y| =
      ((gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ^ 2)⁻¹ := by
  rw [deriv_gaussInverseWord hw hy, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_div,
    abs_of_pos (pow_pos (gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy) 2)]

/-! ### Bounded distortion -/

/-- On `[0, ∞)`, the denominator `r y + q` of an inverse word of positive letters is at
least `q`. -/
private theorem gaussWordMatrix_one_one_le_denom {w : List ℕ} {y : ℝ} (hy : 0 ≤ y) :
    gaussWordMatrix w 1 1 ≤ gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1 := by
  have := gaussWordMatrix_nonneg w 1 0
  nlinarith

/-- **Bounded distortion of inverse words.** For a word of positive letters, the absolute
derivative of the inverse word at a point of `[0, ∞)` is at most four times its value at a point
of `[0, 1]`. -/
theorem abs_deriv_gaussInverseWord_le_four_mul {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ∈ Icc 0 1) :
    |deriv (gaussInverseWord w) x| ≤ 4 * |deriv (gaussInverseWord w) y| := by
  rw [abs_deriv_gaussInverseWord hw hx, abs_deriv_gaussInverseWord hw hy.1]
  have hr := gaussWordMatrix_nonneg w 1 0
  have hrq := gaussWordMatrix_one_zero_le_one_one hw
  have hdy := gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy.1
  have hqx := gaussWordMatrix_one_one_le_denom (w := w) hx
  -- `r y + q ≤ r + q ≤ 2 q ≤ 2 (r x + q)`.
  have hle : (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) / 2 ≤
      gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1 := by
    nlinarith [hy.2]
  calc ((gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) ^ 2)⁻¹
      ≤ (((gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
    _ = 4 * ((gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ^ 2)⁻¹ := by
        rw [div_pow, inv_div]
        ring

/-- The logarithm of the denominator `r y + q` of an inverse word of positive letters is
`1`-Lipschitz on `[0, ∞)`, in one direction. -/
private theorem log_denom_sub_log_denom_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) -
      Real.log (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ≤ |x - y| := by
  have hr := gaussWordMatrix_nonneg w 1 0
  have hrq := gaussWordMatrix_one_zero_le_one_one hw
  have hdx := gaussWordMatrix_one_zero_mul_add_one_one_pos hw hx
  have hdy := gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy
  have hqy := gaussWordMatrix_one_one_le_denom (w := w) hy
  rw [← Real.log_div hdx.ne' hdy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hdx hdy)).trans ?_
  rw [div_sub_one hdy.ne', div_le_iff₀ hdy]
  -- `r (x - y) ≤ r |x - y| ≤ (r y + q) |x - y|`.
  have hxy := le_abs_self (x - y)
  have habs := abs_nonneg (x - y)
  nlinarith

/-- **Logarithmic distortion of inverse words.** For a word of positive letters, the logarithm of
the absolute derivative of the inverse word is `2`-Lipschitz on `[0, ∞)`. For a one-letter word
`[a]` this is the distortion bound for the single branch `y ↦ (a + y)⁻¹`. -/
theorem abs_log_abs_deriv_gaussInverseWord_sub_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (|deriv (gaussInverseWord w) x|) - Real.log (|deriv (gaussInverseWord w) y|)| ≤
      2 * |x - y| := by
  rw [abs_deriv_gaussInverseWord hw hx, abs_deriv_gaussInverseWord hw hy, Real.log_inv,
    Real.log_inv, Real.log_pow, Real.log_pow, abs_sub_le_iff]
  have h₁ := log_denom_sub_log_denom_le hw hx hy
  have h₂ := log_denom_sub_log_denom_le hw hy hx
  rw [abs_sub_comm] at h₂
  push_cast
  constructor <;> linarith

/-! ### Uniform shrinking -/

/-- **Difference of an inverse word.** For a word of positive letters and `x, y ≥ 0`,
`v_w x - v_w y = (-1) ^ n (x - y) / ((r x + q) (r y + q))`, where `n = w.length` and `(r, q)` is
the bottom row of the word matrix. -/
theorem gaussInverseWord_sub {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    gaussInverseWord w x - gaussInverseWord w y =
      (-1) ^ w.length * (x - y) / ((gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) *
        (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1)) := by
  have hdet : gaussWordMatrix w 0 0 * gaussWordMatrix w 1 1 -
      gaussWordMatrix w 0 1 * gaussWordMatrix w 1 0 = (-1) ^ w.length := by
    rw [← Matrix.det_fin_two, det_gaussWordMatrix]
  rw [gaussInverseWord_eq_div hw hx, gaussInverseWord_eq_div hw hy,
    div_sub_div _ _ (gaussWordMatrix_one_zero_mul_add_one_one_pos hw hx).ne'
      (gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy).ne', ← hdet]
  congr 1
  ring

/-- The two entries of the right column of the word matrix of a word of positive letters of
length `n` are at least `fib n` and `fib (n + 1)`. -/
private theorem fib_le_gaussWordMatrix_right {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib w.length : ℝ) ≤ gaussWordMatrix w 0 1 ∧
      (Nat.fib (w.length + 1) : ℝ) ≤ gaussWordMatrix w 1 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : 1 ≤ (a : ℝ) := Nat.one_le_cast.2 (hw a List.mem_cons_self)
    obtain ⟨h₀, h₁⟩ := ih fun b hb => hw b (List.mem_cons_of_mem a hb)
    rw [gaussWordMatrix_cons_apply_zero_one, gaussWordMatrix_cons_apply_one_one, List.length_cons,
      Nat.fib_add_two, Nat.cast_add]
    exact ⟨h₁, by nlinarith [gaussWordMatrix_nonneg w 1 1]⟩

/-- **Fibonacci lower bound for continuants.** For a word of positive letters of length `n`, the
bottom-right entry `q` of the word matrix is at least `fib (n + 1)`. -/
theorem fib_length_add_one_le_gaussWordMatrix_one_one {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    (Nat.fib (w.length + 1) : ℝ) ≤ gaussWordMatrix w 1 1 :=
  (fib_le_gaussWordMatrix_right hw).2

/-- **Uniform shrinking of inverse words.** For a word of positive letters of length `n`, the
inverse word maps `[0, 1]` onto a set of diameter at most `1 / fib (n + 1) ^ 2`. -/
theorem abs_gaussInverseWord_sub_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |gaussInverseWord w x - gaussInverseWord w y| ≤ ((Nat.fib (w.length + 1) : ℝ) ^ 2)⁻¹ := by
  have hdx := gaussWordMatrix_one_zero_mul_add_one_one_pos hw hx.1
  have hdy := gaussWordMatrix_one_zero_mul_add_one_one_pos hw hy.1
  have hfib : (0 : ℝ) < Nat.fib (w.length + 1) := Nat.cast_pos.2 (Nat.fib_pos.2 (Nat.succ_pos _))
  have hq := fib_length_add_one_le_gaussWordMatrix_one_one hw
  have hqx := (gaussWordMatrix_one_one_le_denom (w := w) hx.1)
  have hqy := (gaussWordMatrix_one_one_le_denom (w := w) hy.1)
  have hxy : |x - y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  rw [gaussInverseWord_sub hw hx.1 hy.1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (mul_pos hdx hdy), ← one_div]
  calc |x - y| / ((gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) *
        (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1))
      ≤ 1 / ((gaussWordMatrix w 1 0 * x + gaussWordMatrix w 1 1) *
        (gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1)) :=
        div_le_div_of_nonneg_right hxy (mul_pos hdx hdy).le
    _ ≤ 1 / (Nat.fib (w.length + 1) : ℝ) ^ 2 := by
        rw [sq]
        exact one_div_le_one_div_of_le (mul_pos hfib hfib)
          (mul_le_mul (hq.trans hqx) (hq.trans hqy) hfib.le hdx.le)

/-- A word containing a letter that is not positive has empty cylinder. -/
private theorem forall_pos_or_gaussCylinder_eq_empty (w : List ℕ) :
    (∀ a ∈ w, 0 < a) ∨ gaussCylinder w = ∅ := by
  by_cases h0 : 0 ∈ w
  · exact Or.inr (gaussCylinder_eq_empty_of_zero_mem h0)
  · exact Or.inl fun a ha => Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)

/-- **Uniform shrinking of cylinders.** Any two points of a Gauss cylinder of length `n` are at
distance at most `1 / fib (n + 1) ^ 2`. -/
theorem abs_sub_le_of_mem_gaussCylinder {w : List ℕ} {x y : ℝ} (hx : x ∈ gaussCylinder w)
    (hy : y ∈ gaussCylinder w) : |x - y| ≤ ((Nat.fib (w.length + 1) : ℝ) ^ 2)⁻¹ := by
  rcases forall_pos_or_gaussCylinder_eq_empty w with hw | hw
  · have hmem {z : ℝ} (hz : z ∈ gaussCylinder w) : (gaussMap^[w.length]) z ∈ Icc 0 1 :=
      Ioo_subset_Icc_self (mem_gaussCylinder.1 (mapsTo_gaussMap_gaussCylinder_nil.iterate _
        (gaussCylinder_subset_nil w hz))).1
    rw [← gaussInverseWord_iterate_gaussMap hx, ← gaussInverseWord_iterate_gaussMap hy]
    exact abs_gaussInverseWord_sub_le hw (hmem hx) (hmem hy)
  · rw [hw] at hx
    exact absurd hx (notMem_empty x)

/-! ### Distortion of Lebesgue measure -/

/-- **Change of variables for inverse words.** For a word of positive letters and a Borel set
`s ⊆ [0, ∞)`, the Lebesgue measure of the image of `s` under the inverse word is the integral of
`(r y + q) ^ (-2)` over `s`, where `(r, q)` is the bottom row of the word matrix. -/
theorem volume_image_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {s : Set ℝ}
    (hs : MeasurableSet s) (hs0 : s ⊆ Ici 0) :
    volume (gaussInverseWord w '' s) =
      ∫⁻ y in s, ENNReal.ofReal ((gaussWordMatrix w 1 0 * y + gaussWordMatrix w 1 1) ^ 2)⁻¹ := by
  rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun y hy => (hasDerivAt_gaussInverseWord hw (hs0 hy)).hasDerivWithinAt)
    (gaussInverseWord_injective w).injOn]
  refine setLIntegral_congr_fun hs fun y hy => ?_
  rw [mul_one, ← (hasDerivAt_gaussInverseWord hw (hs0 hy)).deriv,
    abs_deriv_gaussInverseWord hw (hs0 hy)]

/-- For a word of positive letters and a set `s ⊆ [0, ∞)`, the inverse word multiplies the
Lebesgue measure of `s` by at most `q⁻²`, where `q` is the bottom-right entry of the word
matrix. -/
theorem volume_image_gaussInverseWord_le {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {s : Set ℝ}
    (hs0 : s ⊆ Ici 0) :
    volume (gaussInverseWord w '' s) ≤
      ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume s := by
  -- Pass to the measurable hull `t` of `s` inside `[0, ∞)`, which has the same measure.
  set t := toMeasurable volume s ∩ Ici 0
  have ht : MeasurableSet t := (measurableSet_toMeasurable _ _).inter measurableSet_Ici
  have hq := one_le_gaussWordMatrix_one_one hw
  calc volume (gaussInverseWord w '' s)
      ≤ volume (gaussInverseWord w '' t) :=
        measure_mono (image_mono (subset_inter (subset_toMeasurable _ _) hs0))
    _ ≤ ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume t := by
        rw [volume_image_gaussInverseWord hw ht fun y hy => hy.2, ← setLIntegral_const]
        refine setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (gaussWordMatrix_one_one_le_denom hy.2) 2)
    _ ≤ ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume s :=
        mul_le_mul_right ((measure_mono inter_subset_left).trans (measure_toMeasurable s).le) _

/-- For a word of positive letters and a Borel set `s ⊆ [0, 1]`, the inverse word multiplies the
Lebesgue measure of `s` by at least `(r + q)⁻²`, where `(r, q)` is the bottom row of the word
matrix. -/
theorem le_volume_image_gaussInverseWord {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) {s : Set ℝ}
    (hs : MeasurableSet s) (hs01 : s ⊆ Icc 0 1) :
    ENNReal.ofReal ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ * volume s ≤
      volume (gaussInverseWord w '' s) := by
  rw [volume_image_gaussInverseWord hw hs fun y hy => (hs01 hy).1, ← setLIntegral_const]
  refine setLIntegral_mono (by fun_prop) fun y hy => ENNReal.ofReal_le_ofReal ?_
  have hr := gaussWordMatrix_nonneg w 1 0
  have hd := gaussWordMatrix_one_zero_mul_add_one_one_pos hw (hs01 hy).1
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le ?_ 2)
  nlinarith [(hs01 hy).2]

/-- For a word of positive letters and a Borel set `B`, the restricted Lebesgue measure `m` on
`(0, 1)` of the points of the cylinder whose image under the iterate of the Gauss map
`w.length` times lies in `B` is between `(r + q)⁻² m (B)` and `q⁻² m (B)`. -/
private theorem volume_restrict_gaussCylinder_inter_preimage_mem_Icc {w : List ℕ}
    (hw : ∀ a ∈ w, 0 < a) {B : Set ℝ} (hB : MeasurableSet B) :
    ENNReal.ofReal ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ *
        volume.restrict (Ioo 0 1) B ≤
      volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) ∧
    volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) ≤
      ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume.restrict (Ioo 0 1) B := by
  have hs : MeasurableSet (gaussCylinder [] ∩ B) := (measurableSet_gaussCylinder []).inter hB
  have hs01 : gaussCylinder [] ∩ B ⊆ Icc 0 1 :=
    fun y hy => Ioo_subset_Icc_self (mem_gaussCylinder.1 hy.1).1
  have hm : volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) =
      volume (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_left.2 fun x hx =>
      (mem_gaussCylinder.1 (inter_subset_left hx : x ∈ gaussCylinder w)).1]
  rw [hm, gaussCylinder_inter_preimage_eq_image_gaussInverseWord hw,
    ← volume_gaussCylinder_nil_inter]
  exact ⟨le_volume_image_gaussInverseWord hw hs hs01,
    volume_image_gaussInverseWord_le hw fun y hy => (hs01 hy).1⟩

/-- The ratio of the two distortion bounds is at most `4`: `q⁻² ≤ 4 (r + q)⁻²`. -/
private theorem ofReal_inv_sq_le_four_mul {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ ≤
      4 * ENNReal.ofReal ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ := by
  have hr := gaussWordMatrix_nonneg w 1 0
  have hrq := gaussWordMatrix_one_zero_le_one_one hw
  have hq := one_le_gaussWordMatrix_one_one hw
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (gaussWordMatrix w 1 1 ^ 2)⁻¹
      ≤ (((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ = 4 * ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ := by
        rw [div_pow, inv_div]
        ring

/-- **Cylinder distortion, upper bound.** For every word `w` and every set `B`, with `m` the
Lebesgue measure on `(0, 1)` and `T` the Gauss map,
`m (C_w ∩ T^{-n} B) ≤ 4 m (C_w) m (B)`, where `n = w.length`. -/
theorem volume_restrict_gaussCylinder_inter_preimage_le (w : List ℕ) (B : Set ℝ) :
    volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) ≤
      4 * volume.restrict (Ioo 0 1) (gaussCylinder w) * volume.restrict (Ioo 0 1) B := by
  rcases forall_pos_or_gaussCylinder_eq_empty w with hw | hw
  · have hC := (volume_restrict_gaussCylinder_inter_preimage_mem_Icc hw MeasurableSet.univ).1
    rw [preimage_univ, inter_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one] at hC
    -- Pass to the measurable hull `B'` of `B`, which has the same measure.
    set B' := toMeasurable (volume.restrict (Ioo 0 1)) B
    calc volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B)
        ≤ volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B') := by
          gcongr
          exact subset_toMeasurable _ _
      _ ≤ ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume.restrict (Ioo 0 1) B' :=
          (volume_restrict_gaussCylinder_inter_preimage_mem_Icc hw
            (measurableSet_toMeasurable _ _)).2
      _ ≤ 4 * ENNReal.ofReal ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ *
          volume.restrict (Ioo 0 1) B' := by
          gcongr
          exact ofReal_inv_sq_le_four_mul hw
      _ ≤ 4 * volume.restrict (Ioo 0 1) (gaussCylinder w) * volume.restrict (Ioo 0 1) B := by
          rw [measure_toMeasurable]
          gcongr
  · simp [hw]

/-- **Cylinder distortion, lower bound.** For every word `w` and every Borel set `B`, with `m` the
Lebesgue measure on `(0, 1)` and `T` the Gauss map,
`m (C_w) m (B) ≤ 4 m (C_w ∩ T^{-n} B)`, where `n = w.length`. -/
theorem volume_restrict_gaussCylinder_mul_le (w : List ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    volume.restrict (Ioo 0 1) (gaussCylinder w) * volume.restrict (Ioo 0 1) B ≤
      4 * volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) := by
  rcases forall_pos_or_gaussCylinder_eq_empty w with hw | hw
  · have hC := (volume_restrict_gaussCylinder_inter_preimage_mem_Icc hw MeasurableSet.univ).2
    rw [preimage_univ, inter_univ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one] at hC
    calc volume.restrict (Ioo 0 1) (gaussCylinder w) * volume.restrict (Ioo 0 1) B
        ≤ ENNReal.ofReal (gaussWordMatrix w 1 1 ^ 2)⁻¹ * volume.restrict (Ioo 0 1) B := by
          gcongr
      _ ≤ 4 * ENNReal.ofReal ((gaussWordMatrix w 1 0 + gaussWordMatrix w 1 1) ^ 2)⁻¹ *
          volume.restrict (Ioo 0 1) B := by
          gcongr
          exact ofReal_inv_sq_le_four_mul hw
      _ ≤ 4 * volume.restrict (Ioo 0 1) (gaussCylinder w ∩ (gaussMap^[w.length]) ⁻¹' B) := by
          rw [mul_assoc]
          gcongr
          exact (volume_restrict_gaussCylinder_inter_preimage_mem_Icc hw hB).1
  · simp [hw]

/-! ### Examples -/

/-- The single branch `y ↦ (1 + y)⁻¹` is decreasing, with derivative `-1` at `0`. -/
example : deriv (gaussInverseWord [1]) 0 = -1 := by
  rw [deriv_gaussInverseWord (by simp) le_rfl, gaussWordMatrix_cons_apply_one_zero,
    gaussWordMatrix_cons_apply_one_one]
  simp

/-- The cylinder of `[1, 1]` has diameter at most `1 / fib 3 ^ 2 = 1 / 4`. -/
example {x y : ℝ} (hx : x ∈ gaussCylinder [1, 1]) (hy : y ∈ gaussCylinder [1, 1]) :
    |x - y| ≤ 1 / 4 := by
  have h := abs_sub_le_of_mem_gaussCylinder hx hy
  norm_num [Nat.fib_add_two] at h
  linarith

end TauCeti
