/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Calculus.Deriv.ZeroPattern
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.LowerParameterPole
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Data.Nat.Cast.Basic

/-!
# The number of positive zeros of Kummer's function

For real parameters `a` and `b`, this file counts the positive zeros of the regularized Kummer
function `𝐌(a, b, x) = ∑ (a)ₙ xⁿ / (n! Γ(b + n))`, which is `Complex.regularizedHGFun {a} {b} x`
(DLMF §13.9(i)). For `b ∉ {0, -1, -2, …}` its zeros are those of `M(a, b, x) = Γ(b) 𝐌(a, b, x)`.

The counts for `(a, b)` follow from those for `(a + 1, b + 1)`. Put `f = M(a, b, ·)` and
`g = M(a + 1, b + 1, ·)`. Then `f 0 = 1`, `f' = (a / b) g`, and by Kummer's equation
`f x = (x / b) g' x` at the zeros `x` of `g`. So the signs of `f` at `0` and at the zeros of `g` are
known, `f` is monotone between them, and beyond the last one it is monotone and either unbounded or
bounded away from `0`. If `g` has `m` positive zeros, `f` has `m + 1` of them for `a < 0 < b`, `m`
for `a, b < 0`, and `1 - m` for `b < 0 < a`, where `m ≤ 1`. For `a ≥ 0` and `b > 0` there are none,
since the series has nonnegative terms.

## Main results

* `Complex.regularizedHGFun_ne_zero_of_nonneg`: there are no zeros on `[0, ∞)` for `a ≥ 0` and
  `b > 0` (DLMF 13.9.2).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_right`: `⌈-a⌉₊` positive zeros for `b > 0`
  (DLMF 13.9.1).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_of_neg`: one positive zero for `a > 0` and
  `-1 < b < 0` (DLMF 13.9.3).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_pos_of_lt_one`: one or no positive zero, by the
  parity of `⌈-b⌉`, for `a > 0` and `b < 1`, `b ∉ {0, -1, -2, …}` (DLMF 13.9.4).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_ceil_le`: `⌈-a⌉ - ⌈-b⌉` positive zeros for
  `⌈-b⌉ ≤ ⌈-a⌉` and `b < 1`, `b ∉ {0, -1, -2, …}` (DLMF 13.9.5).
* `Complex.ncard_pos_zeros_regularizedHGFun_of_ceil_lt`: one or no positive zero, by the parity of
  `⌈-b⌉ - ⌈-a⌉`, for `⌈-a⌉ < ⌈-b⌉`, `a < 1` and `a, b ∉ {0, -1, -2, …}` (DLMF 13.9.6).
* `Complex.pos_zeros_regularizedHGFun_neg_natCast_eq_empty` excludes positive zeros for
  `a = -n` and `b < -n` away from poles of `Γ(b)`.
* `Complex.ncard_neg_zeros_regularizedHGFun`: the negative zeros of `𝐌(a, b, ·)` and positive
  zeros of `𝐌(b - a, b, ·)` have equal `Set.ncard` counts (DLMF 13.9.7), both zero for
  identically zero functions.
* `Complex.finite_real_zeros_regularizedHGFun`: finitely many real zeros unless
  `a = -m` and `b = -n` for natural numbers `m ≤ n`, when the function vanishes identically.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.9(i)](https://dlmf.nist.gov/13.9.i).
  Release 1.2.8 prints 13.9.3 and 13.9.4 for `a ≥ 0` and 13.9.6 without excluding negative integers
  `a`; the statements here have the hypotheses under which they hold.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer (1969), Section 17.
* The induction on `(a, b) ↦ (a + 1, b + 1)` is adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Zeros/PositiveZeroCounts.lean`
  and `DLMF/Confluent/Zeros/RealZeros.lean`.
-/

public section

open Set TauCeti

namespace Complex

/-! ### The pattern of Kummer's function -/

variable {a b : ℝ}

/-- Kummer's function `M(a, b, x) = Γ(b) 𝐌(a, b, x)` for real parameters and argument. -/
private noncomputable def kummerReal (a b x : ℝ) : ℝ :=
  Real.Gamma b * (regularizedHGFun {(a : ℂ)} {(b : ℂ)} x).re

/-- `M(a, b, ·)` has exactly `m` positive zeros, with the sign changes recorded by
`ZeroPattern`. -/
private abbrev KummerPattern (a b : ℝ) (m : ℕ) : Prop :=
  ZeroPattern (kummerReal a b) (fun x ↦ a / b * kummerReal (a + 1) (b + 1) x) 0 m

private theorem ofReal_kummerReal (a b x : ℝ) :
    (kummerReal a b x : ℂ) = Gamma b * regularizedHGFun {(a : ℂ)} {(b : ℂ)} x := by
  rw [kummerReal, ofReal_mul, Gamma_ofReal]
  congr 1
  simp [Complex.ext_iff]

private theorem kummerReal_apply_zero (hb : ∀ n : ℕ, b ≠ -n) : kummerReal a b 0 = 1 := by
  apply ofReal_injective
  simp [ofReal_kummerReal, regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero,
    Gamma_ofReal, Real.Gamma_ne_zero hb]

private theorem hasDerivAt_kummerReal (a b x : ℝ) :
    HasDerivAt (kummerReal a b) (a / b * kummerReal (a + 1) (b + 1) x) x := by
  rcases eq_or_ne b 0 with rfl | hb
  · have h : kummerReal a 0 = fun _ ↦ 0 := funext fun x ↦ by simp [kummerReal]
    simpa [h] using hasDerivAt_const x (0 : ℝ)
  refine ((hasDerivAt_regularizedHGFun_singleton a b x).real_of_complex.const_mul
    (Real.Gamma b)).congr_deriv ?_
  rw [kummerReal, Real.Gamma_add_one hb, re_ofReal_mul]
  push_cast
  field_simp

/-- At a zero of `M(a + 1, b + 1, ·)`, Kummer's equation gives
`M(a, b, x) = (x / b) M'(a + 1, b + 1, x)`. -/
private theorem kummerReal_eq_of_eq_zero {x : ℝ} (hx : kummerReal (a + 1) (b + 1) x = 0) :
    kummerReal a b x =
      x / b * ((a + 1) / (b + 1) * kummerReal (a + 1 + 1) (b + 1 + 1) x) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [kummerReal]
  rcases eq_or_ne (b + 1) 0 with hb₁ | hb₁
  · have hΓ : Real.Gamma b = 0 := Real.Gamma_eq_zero_iff b |>.2 ⟨1, by push_cast; linarith⟩
    simp [kummerReal, hb₁, hΓ]
  have h : (a + 1) * x * kummerReal (a + 2) (b + 2) x +
      (b + 1) * (b - x) * kummerReal (a + 1) (b + 1) x -
      b * (b + 1) * kummerReal a b x = 0 := by
    apply ofReal_injective
    simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_kummerReal, ofReal_zero, ofReal_one,
      ofReal_ofNat]
    exact Gamma_mul_regularizedHGFun_singleton_contiguous_diagonal _
      (ofReal_ne_zero.mpr hb)
      (by exact_mod_cast (show b ≠ -1 from fun he ↦ hb₁ (by rw [he, neg_add_cancel]))) _
  rw [hx, mul_zero, add_zero] at h
  simp only [add_assoc, one_add_one_eq_two]
  field_simp
  linear_combination -h

private theorem setOf_pos_zeros_eq (hb : ∀ n : ℕ, b ≠ -n) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0} =
      {x | 0 < x ∧ kummerReal a b x = 0} := by
  ext x
  simp [kummerReal, Complex.ext_iff, Real.Gamma_ne_zero hb]

namespace KummerPattern

variable {m : ℕ}

/-- Kummer's function `M(a, b, ·)` has a zero pattern only for `b ∉ {0, -1, -2, …}`. -/
private theorem ne_neg_natCast (h : KummerPattern a b m) (n : ℕ) : b ≠ -n := by
  rintro rfl
  obtain ⟨x, hx⟩ := ZeroPattern.exists_pos h
  simp [kummerReal, Real.Gamma_neg_nat_eq_zero] at hx

private theorem encard_eq (h : KummerPattern a b m) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.encard = m := by
  rw [setOf_pos_zeros_eq h.ne_neg_natCast, ZeroPattern.encard_eq h]

private theorem ncard_eq (h : KummerPattern a b m) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = m := by
  rw [ncard, h.encard_eq, ENat.toNat_natCast]

private theorem of_nonneg_of_pos (ha : 0 ≤ a) (hb : 0 < b) : KummerPattern a b 0 := by
  have h (x : ℝ) (hx : 0 ≤ x) : 1 ≤ kummerReal a b x := by
    have hΓ := Real.Gamma_pos_of_pos hb
    simpa [kummerReal, hΓ.ne'] using mul_le_mul_of_nonneg_left
      (inv_Gamma_le_regularizedHGFun_singleton_ofReal_re ha (neg_one_lt_zero.trans hb).le hx) hΓ.le
  exact .nil (fun x hx ↦ one_pos.trans_le (h x hx.le)) one_pos h

private theorem of_eq_zero (hb : ∀ n : ℕ, b ≠ -n) : KummerPattern 0 b 0 := by
  have h (x : ℝ) : kummerReal 0 b x = 1 := by
    apply ofReal_injective
    simp [ofReal_kummerReal, regularizedHGFun_zero_singleton, Gamma_ofReal, Real.Gamma_ne_zero hb]
  exact .nil (δ := 1) (X := 0) (fun x _ ↦ by simp [h]) one_pos fun x _ ↦ (h x).ge

/-- If `b ≠ 0` and `M(a + 1, b + 1, ·)` has a zero pattern, then `M(a, b, 0) > 0`. -/
private theorem kummerReal_zero_pos (h : KummerPattern (a + 1) (b + 1) m) (hb : b ≠ 0) :
    0 < kummerReal a b 0 := by
  rw [kummerReal_apply_zero fun n hn ↦ ?_]
  · exact one_pos
  · cases n with
    | zero => exact hb (by simpa using hn)
    | succ n => exact h.ne_neg_natCast n (by rw [hn]; push_cast; ring)

/-- For `a < 0 < b`, `M(a, b, ·)` has one sign change more than `M(a + 1, b + 1, ·)`. -/
private theorem of_neg_of_pos (h : KummerPattern (a + 1) (b + 1) m) (ha : a < 0) (hb : 0 < b) :
    KummerPattern a b (m + 1) :=
  ZeroPattern.of_neg_of_pos h (hasDerivAt_kummerReal a b) (div_neg_of_neg_of_pos ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_pos hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne')

/-- For `a, b < 0`, `M(a, b, ·)` has as many sign changes as `M(a + 1, b + 1, ·)`. -/
private theorem of_neg_of_neg (h : KummerPattern (a + 1) (b + 1) m) (ha : a < 0) (hb : b < 0) :
    KummerPattern a b m :=
  ZeroPattern.of_pos_of_neg h (hasDerivAt_kummerReal a b) (div_pos_of_neg_of_neg ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_neg_of_pos_of_neg hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne)

/-- For `b < 0 < a`, `M(a + 1, b + 1, ·)` has `m ≤ 1` sign changes and `M(a, b, ·)` has `1 - m`. -/
private theorem of_pos_of_neg (h : KummerPattern (a + 1) (b + 1) m) (ha : 0 < a) (hb : b < 0) :
    m ≤ 1 ∧ KummerPattern a b (1 - m) :=
  ZeroPattern.of_neg_of_neg h (hasDerivAt_kummerReal a b) (div_neg_of_pos_of_neg ha hb)
    (fun y hy h0 ↦ ⟨y / b, div_neg_of_pos_of_neg hy hb, kummerReal_eq_of_eq_zero h0⟩)
    (h.kummerReal_zero_pos hb.ne)

/-- For `b > 0` there are `⌈-a⌉₊` sign changes, by induction from `a ≥ 0`. -/
private theorem of_pos_right (hb : 0 < b) : KummerPattern a b ⌈-a⌉₊ := by
  induction hn : ⌈-a⌉₊ generalizing a b with
  | zero => exact .of_nonneg_of_pos (by simpa using hn) hb
  | succ n ih =>
    have ha : a < 0 := neg_pos.1 (Nat.ceil_pos.1 (by omega))
    refine of_neg_of_pos (ih (add_pos hb one_pos) ?_) ha hb
    rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel]

/-- For `a > 0` and `b ∉ {0, -1, -2, …}` the number of sign changes is the parity of `⌈-b⌉₊`,
by induction from `b > 0`. -/
private theorem of_pos_left (ha : 0 < a) (hb : ∀ n : ℕ, b ≠ -n) :
    KummerPattern a b (⌈-b⌉₊ % 2) := by
  induction hn : ⌈-b⌉₊ generalizing a b with
  | zero =>
    exact .of_nonneg_of_pos ha.le <| lt_of_le_of_ne (by simpa using hn) fun h ↦ hb 0 (by simp [← h])
  | succ n ih =>
    have hb₀ : b < 0 := neg_pos.1 (Nat.ceil_pos.1 (by omega))
    obtain ⟨-, h⟩ := of_pos_of_neg (ih (add_pos ha one_pos)
      (by simpa using TauCeti.add_natCast_ne_neg_natCast hb 1)
      (by rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel])) ha hb₀
    rwa [show (n + 1) % 2 = 1 - n % 2 by omega]

/-- As long as both parameters are negative, raising them by `1` does not change the number of sign
changes. -/
private theorem of_add_natCast (n : ℕ) (ha : n < 1 - a) (hb₀ : n < 1 - b)
    (h : KummerPattern (a + n) (b + n) m) : KummerPattern a b m := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
    push_cast at ha hb₀ h
    have := n.cast_nonneg (α := ℝ)
    refine of_neg_of_neg (ih (by linarith) (by linarith) ?_) (by linarith) (by linarith)
    rwa [add_right_comm a, add_right_comm b, add_assoc a, add_assoc b]

/-- For all real `a` and `b ∉ {0, -1, -2, …}` there are finitely many sign changes. -/
private theorem exists_kummerPattern (a : ℝ) (hb : ∀ n : ℕ, b ≠ -n) :
    ∃ m, KummerPattern a b m := by
  induction hn : ⌈-b⌉₊ generalizing a b with
  | zero =>
    exact ⟨_, .of_pos_right <| lt_of_le_of_ne (by simpa using hn) fun h ↦ hb 0 (by simp [← h])⟩
  | succ n ih =>
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · obtain ⟨m, hm⟩ := ih (a + 1) (by simpa using TauCeti.add_natCast_ne_neg_natCast hb 1)
        (by rw [neg_add', Nat.ceil_sub_one, hn, Nat.add_sub_cancel])
      exact ⟨m, of_neg_of_neg hm ha (neg_pos.1 (Nat.ceil_pos.1 (by omega)))⟩
    · exact ⟨0, .of_eq_zero hb⟩
    · exact ⟨_, .of_pos_left ha hb⟩

end KummerPattern

/-! ### The number of positive zeros -/

/-- For `a ≥ 0` and `b > 0`, Kummer's function `𝐌(a, b, ·)` has no zeros on `[0, ∞)`
(DLMF 13.9.2). -/
theorem regularizedHGFun_ne_zero_of_nonneg (ha : 0 ≤ a) (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    regularizedHGFun {(a : ℂ)} {(b : ℂ)} x ≠ 0 := fun h ↦ by
  have h' := (inv_pos.2 (Real.Gamma_pos_of_pos hb)).trans_le
    (inv_Gamma_le_regularizedHGFun_singleton_ofReal_re ha (by linarith) hx)
  simp [h] at h'

/-- For real `a` and `b > 0`, Kummer's function `𝐌(a, b, ·)` has `⌈-a⌉` positive zeros if `a < 0`
(DLMF 13.9.1), and none if `a ≥ 0`. -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_right (a : ℝ) (hb : 0 < b) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = ⌈-a⌉₊ :=
  (KummerPattern.of_pos_right hb).ncard_eq

/-- For `a > 0` and `b < 1` with `b ∉ {0, -1, -2, …}`, Kummer's function `𝐌(a, b, ·)` has
`⌊-b / 2⌋ - ⌊-(b + 1) / 2⌋` positive zeros, which is `1` if `⌈-b⌉` is odd and `0` if it is even
(DLMF 13.9.4, printed there for `a ≥ 0` and `b ≤ -1`; for `a = 0` there are no zeros). -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_of_lt_one (ha : 0 < a) (hb : b < 1)
    (hb' : ∀ n : ℕ, b ≠ -n) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) =
      ⌊-b / 2⌋ - ⌊-(b + 1) / 2⌋ := by
  rw [(KummerPattern.of_pos_left ha hb').ncard_eq]
  have h₁ : -b < ⌈-b⌉₊ := Nat.lt_ceil_of_ne_natCast fun n hn ↦ hb' n (by linarith)
  have h₂ : (⌈-b⌉₊ : ℝ) < 1 - b := by
    linarith [Nat.ceil_lt_add_one_of_gt_neg_one (show -1 < -b by linarith)]
  have hf : ⌊-b⌋ = (⌈-b⌉₊ : ℤ) - 1 :=
    Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)
  have hdiv (x : ℝ) : ⌊x / 2⌋ = ⌊x⌋ / 2 := by simpa using Int.floor_div_natCast x 2
  rw [hdiv, hdiv, neg_add', Int.floor_sub_one, hf]
  omega

/-- For `a > 0` and `-1 < b < 0`, Kummer's function `𝐌(a, b, ·)` has exactly one positive zero
(DLMF 13.9.3, printed there for `a ≥ 0`; for `a = 0` there are no zeros). -/
theorem ncard_pos_zeros_regularizedHGFun_of_pos_of_neg (ha : 0 < a) (hb : -1 < b) (hb₀ : b < 0) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard = 1 := by
  have hb' := Real.ne_neg_natCast_of_neg_one_lt_of_ne_zero hb hb₀.ne
  have hc : ⌈-b⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hb₀, by norm_num; linarith⟩
  simpa [hc] using (KummerPattern.of_pos_left ha hb').ncard_eq

/-- For `b < 1` with `b ∉ {0, -1, -2, …}` and `⌈-b⌉ ≤ ⌈-a⌉`, Kummer's function `𝐌(a, b, ·)` has
`⌈-a⌉ - ⌈-b⌉` positive zeros (DLMF 13.9.5). -/
theorem ncard_pos_zeros_regularizedHGFun_of_ceil_le (hb : ∀ n : ℕ, b ≠ -n) (hb₁ : b < 1)
    (h : ⌈-b⌉ ≤ ⌈-a⌉) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) = ⌈-a⌉ - ⌈-b⌉ := by
  have hbl : -b < ⌈-b⌉₊ := Nat.lt_ceil_of_ne_natCast fun n hn ↦ hb n (by linarith)
  have hbr : (⌈-b⌉₊ : ℝ) < 1 - b := by
    linarith [Nat.ceil_lt_add_one_of_gt_neg_one (show -1 < -b by linarith)]
  have hn : (⌈-b⌉₊ : ℤ) = ⌈-b⌉ := Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)
  have han : (⌈-b⌉₊ : ℝ) < 1 - a := by
    have h₁ : ((⌈-b⌉₊ : ℤ) : ℝ) ≤ ⌈-a⌉ := by exact_mod_cast hn.trans_le h
    rw [Int.cast_natCast] at h₁
    linarith [Int.ceil_lt_add_one (-a)]
  have hc : ⌈-(a + ⌈-b⌉₊)⌉ = ⌈-a⌉ - ⌈-b⌉ := by rw [neg_add', Int.ceil_sub_natCast, hn]
  rw [((KummerPattern.of_pos_right (by linarith)).of_add_natCast _ han hbr).ncard_eq, ← hc]
  exact Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)

/-- For `a < 1` and `a, b ∉ {0, -1, -2, …}` with `⌈-a⌉ < ⌈-b⌉`, the number of positive zeros of
Kummer's function `𝐌(a, b, ·)` is `⌊(d + 1) / 2⌋ - ⌊d / 2⌋` with `d = ⌈-b⌉ - ⌈-a⌉`, which is `1` if
`d` is odd and `0` if it is even (DLMF 13.9.6, printed there for `⌈-a⌉ > 0` without excluding the
negative integers `a`). For `a = -1` and `b = -3 / 2` the zero of the polynomial is negative. -/
theorem ncard_pos_zeros_regularizedHGFun_of_ceil_lt (ha : ∀ n : ℕ, a ≠ -n) (hb : ∀ n : ℕ, b ≠ -n)
    (ha₁ : a < 1) (h : ⌈-a⌉ < ⌈-b⌉) :
    ({x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.ncard : ℤ) =
      (⌈-b⌉ - ⌈-a⌉ + 1) / 2 - (⌈-b⌉ - ⌈-a⌉) / 2 := by
  have hal : -a < ⌈-a⌉₊ := Nat.lt_ceil_of_ne_natCast fun n hn ↦ ha n (by linarith)
  have har : (⌈-a⌉₊ : ℝ) < 1 - a := by
    linarith [Nat.ceil_lt_add_one_of_gt_neg_one (show -1 < -a by linarith)]
  have hn : (⌈-a⌉₊ : ℤ) = ⌈-a⌉ := Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith)
  have hbn : (⌈-a⌉₊ : ℝ) < -b := by exact_mod_cast Int.lt_ceil.1 (hn.trans_lt h)
  have hb' := TauCeti.add_natCast_ne_neg_natCast hb ⌈-a⌉₊
  have hc : (⌈-(b + ⌈-a⌉₊)⌉₊ : ℤ) = ⌈-b⌉ - ⌈-a⌉ := by
    rw [Int.natCast_ceil_eq_ceil_of_neg_one_lt (by linarith), neg_add', Int.ceil_sub_natCast, hn]
  rw [((KummerPattern.of_pos_left (by linarith) hb').of_add_natCast _ har
    (by linarith)).ncard_eq]
  omega

/-- In the terminating case omitted from the parity formula, `𝐌(-n, b, ·)` has no positive
zeros when `b < -n` and `Γ(b)` has no pole. -/
theorem pos_zeros_regularizedHGFun_neg_natCast_eq_empty (n : ℕ) (hb : ∀ k : ℕ, b ≠ -k)
    (h : b < -n) :
    {x : ℝ | 0 < x ∧ regularizedHGFun {-(n : ℂ)} {(b : ℂ)} x = 0} = ∅ := by
  have hp : KummerPattern (-n) b 0 := by
    apply KummerPattern.of_add_natCast n (by linarith) (by linarith)
    rw [neg_add_cancel]
    exact .of_eq_zero (TauCeti.add_natCast_ne_neg_natCast hb n)
  simpa using hp.encard_eq

/-! ### Negative zeros and finiteness -/

/-- Kummer's transformation reflects the positive real zeros for `(b - a, b)` onto the
negative real zeros for `(a, b)`. -/
theorem neg_zeros_regularizedHGFun_eq_image (a b : ℂ) :
    {x : ℝ | x < 0 ∧ regularizedHGFun {a} {b} x = 0} =
      Neg.neg '' {x : ℝ | 0 < x ∧ regularizedHGFun {b - a} {b} x = 0} := by
  ext x
  rw [image_neg_eq_neg, Set.mem_neg]
  simp [regularizedHGFun_singleton_eq_exp_mul a, exp_ne_zero]

/-- The negative real zeros for `(a, b)` and the positive ones for `(b - a, b)` have equal
`Set.ncard` counts (DLMF 13.9.7). Both counts default to zero in the identically zero case. -/
theorem ncard_neg_zeros_regularizedHGFun (a b : ℂ) :
    {x : ℝ | x < 0 ∧ regularizedHGFun {a} {b} x = 0}.ncard =
      {x : ℝ | 0 < x ∧ regularizedHGFun {b - a} {b} x = 0}.ncard := by
  rw [neg_zeros_regularizedHGFun_eq_image, ncard_image_of_injective _ neg_injective]

private theorem finite_real_zeros_of_ne_neg_natCast (a : ℝ) (hb : ∀ n : ℕ, b ≠ -n) :
    {x : ℝ | regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
  have hpos (a : ℝ) : {x : ℝ | 0 < x ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
    obtain ⟨m, hm⟩ := KummerPattern.exists_kummerPattern a hb
    exact finite_of_encard_eq_coe (hm.encard_eq)
  have hneg : {x : ℝ | x < 0 ∧ regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
    rw [neg_zeros_regularizedHGFun_eq_image, ← ofReal_sub]
    exact (hpos (b - a)).image Neg.neg
  refine (((hpos a).union hneg).insert 0).subset fun x hx ↦ ?_
  rcases lt_trichotomy x 0 with h | h | h
  · exact .inr (.inr ⟨h, hx⟩)
  · exact .inl h
  · exact .inr (.inl ⟨h, hx⟩)

/-- The real zeros of `𝐌(a, b, ·)` form a finite set outside the identically zero case
`a = -m`, `b = -n` with natural numbers `m ≤ n`. -/
theorem finite_real_zeros_regularizedHGFun (h : ∀ m n : ℕ, m ≤ n → ¬(a = -m ∧ b = -n)) :
    {x : ℝ | regularizedHGFun {(a : ℂ)} {(b : ℂ)} x = 0}.Finite := by
  by_cases hb : ∀ n : ℕ, b ≠ -n
  · exact finite_real_zeros_of_ne_neg_natCast a hb
  push Not at hb
  obtain ⟨n, rfl⟩ := hb
  have hc : (ascPochhammer ℂ (n + 1)).eval (a : ℂ) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, hm, he⟩
    exact h m n (Nat.le_of_lt_succ hm) ⟨by exact_mod_cast (neg_eq_iff_eq_neg.mp he.symm), rfl⟩
  have ht := finite_real_zeros_of_ne_neg_natCast (a + n + 1) (b := n + 2)
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k])
  refine (ht.insert 0).subset fun x hx ↦ ?_
  by_cases hx₀ : x = 0
  · exact .inl hx₀
  right
  simpa [regularizedHGFun_singleton_neg_natCast_right, hc, hx₀] using hx

end Complex
