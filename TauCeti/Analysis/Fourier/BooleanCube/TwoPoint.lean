/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.Fourier.BooleanCube.Norm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.Binomial

/-!
# Bonami's two-point inequality

A real function on the cube of dimension one, the two points `x = 1` and `x = -1` with the
uniform probability measure, is `a + b x` for real numbers `a` and `b`. Its `L^p` norm is
`twoPointNorm p a b = ((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹`, and the noise operator with
parameter `ρ` sends it to `a + ρ b x`. The two-point inequality says that for `p ≤ q` with
`1 < q` and `ρ ^ 2 * (q - 1) ≤ p - 1`, so that `1 ≤ p`, this operator does not increase norms
from `L^p` to `L^q`:
`twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b`. It is the case of one coordinate of the
hypercontractive inequality on the cube, and the base of its proof by induction on the dimension.

## Main definitions

* `TauCeti.twoPointNorm p a b`: the `L^p` norm of `a + b x` for a uniform random sign `x`.

## Main results

* `TauCeti.cubeNorm_add_mul_walsh_singleton`: on a cube of any dimension, the norm of
  `a + b χ` for the Walsh character `χ` of one coordinate is `twoPointNorm p a b`.
* `TauCeti.mul_add_mul_le_twoPointNorm_mul_twoPointNorm`: Hölder's inequality for two points.
* `TauCeti.twoPointNorm_mul_le`: **Bonami's two-point inequality**.
* `TauCeti.norm_add_smul_le_of_abs_le`: for `|ρ| ≤ 1`, the norm of `x + ρ • y` is at most the
  convex combination `(1 + ρ) / 2 * ‖x + y‖ + (1 - ρ) / 2 * ‖x - y‖`.
* `TauCeti.isLittleO_twoPointNorm_one_sub`: the second-order expansion
  `twoPointNorm p 1 t = 1 + (p - 1) / 2 * t ^ 2 + o(t ^ 2)` for `p ≠ 0`.
* `TauCeti.twoPointNorm_mul_le_iff`: for `1 ≤ p ≤ q` and `0 ≤ ρ`, the two-point inequality holds
  for all `a`, `b` exactly when `ρ ≤ 1` and `ρ ^ 2 * (q - 1) ≤ p - 1`.

## Implementation notes

The proof treats exponents in `[1, 2]` first. There, with `a = 1` and `|b| < 1`, both sides are
sums of binomial series with nonnegative even terms; after Bernoulli's inequality
`(1 + t) ^ (p / q) ≤ 1 + (p / q) t` the two series compare term by term. Continuity gives
`|b| = 1`, homogeneity gives `|b| ≤ |a|`, and for `|a| < |b|` the norm of `a + ρ b x` is at most
that of `b + ρ a x`, by convexity. Exponents `2 ≤ p ≤ q` follow by duality, from Hölder's
inequality `a c + b d ≤ twoPointNorm p a b * twoPointNorm p' c d` for conjugate `p` and `p'`, and
the remaining case `p < 2 < q` passes through the exponent `2`, as `ρ` factors as a product.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 10.1, the Two-Point Inequality and its proof, and Theorems 9.17
  and 9.18.
* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Annales de
  l'Institut Fourier 20 (1970).
-/

public section

open Filter Real Topology

namespace TauCeti

/-! ### The two-point norm -/

/-- The `L^p` norm `((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹` of the function `a + b x` of a
uniform random sign `x ∈ {1, -1}`. -/
noncomputable def twoPointNorm (p a b : ℝ) : ℝ :=
  ((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹

lemma twoPointNorm_def (p a b : ℝ) :
    twoPointNorm p a b = ((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹ := (rfl)

lemma twoPointNorm_nonneg (p a b : ℝ) : 0 ≤ twoPointNorm p a b := by
  rw [twoPointNorm_def]
  positivity

/-- The two-point norm is symmetric in the constant term and the coefficient of the sign. -/
lemma twoPointNorm_comm (p a b : ℝ) : twoPointNorm p a b = twoPointNorm p b a := by
  rw [twoPointNorm_def, twoPointNorm_def, add_comm b, abs_sub_comm b]

@[simp] lemma twoPointNorm_neg_right (p a b : ℝ) : twoPointNorm p a (-b) = twoPointNorm p a b := by
  rw [twoPointNorm_def, twoPointNorm_def, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (|a - b| ^ p)]

@[simp] lemma twoPointNorm_neg_left (p a b : ℝ) : twoPointNorm p (-a) b = twoPointNorm p a b := by
  rw [twoPointNorm_comm, twoPointNorm_neg_right, twoPointNorm_comm]

/-- The two-point norm is absolutely homogeneous. -/
lemma twoPointNorm_mul_mul {p : ℝ} (hp : p ≠ 0) (c a b : ℝ) :
    twoPointNorm p (c * a) (c * b) = |c| * twoPointNorm p a b := by
  have h : (|c * a + c * b| ^ p + |c * a - c * b| ^ p) / 2 =
      |c| ^ p * ((|a + b| ^ p + |a - b| ^ p) / 2) := by
    simp only [← mul_add, ← mul_sub, abs_mul, mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [twoPointNorm_def, twoPointNorm_def, h, mul_rpow (by positivity) (by positivity),
    rpow_rpow_inv (abs_nonneg c) hp]

/-- The norm of a constant is its absolute value. -/
@[simp] lemma twoPointNorm_zero_right {p : ℝ} (hp : p ≠ 0) (a : ℝ) : twoPointNorm p a 0 = |a| := by
  rw [twoPointNorm_def, add_zero, sub_zero, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
    rpow_rpow_inv (abs_nonneg _) hp]

@[simp] lemma twoPointNorm_zero_left {p : ℝ} (hp : p ≠ 0) (b : ℝ) : twoPointNorm p 0 b = |b| := by
  rw [twoPointNorm_comm, twoPointNorm_zero_right hp]

/-- The two-point norm only depends on the absolute values of its arguments. -/
@[simp] lemma twoPointNorm_abs_abs (p a b : ℝ) : twoPointNorm p |a| |b| = twoPointNorm p a b := by
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;> simp [ha, hb]

/-- On a cube of any dimension, the norm of `a + b χ` for the Walsh character `χ` of a single
coordinate is the two-point norm: the other coordinates average out. -/
lemma cubeNorm_add_mul_walsh_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] (p a b : ℝ)
    (i : ι) : cubeNorm p (fun x ↦ a + b * walsh {i} x) = twoPointNorm p a b := by
  -- As `χ = ±1`, the function `|a + b χ| ^ p` is affine in `χ`, and `χ` has mean zero.
  have h (x : ι → ZMod 2) : |a + b * walsh {i} x| ^ p =
      (|a + b| ^ p + |a - b| ^ p) / 2 + (|a + b| ^ p - |a - b| ^ p) / 2 * walsh {i} x := by
    rcases walsh_eq_one_or_eq_neg_one {i} x with hx | hx <;> rw [hx] <;> ring_nf
  simp [cubeNorm_def, h, Finset.expect_add_distrib, ← Finset.mul_expect, expect_walsh,
    twoPointNorm_def]

/-- **Hölder's inequality** for two points: for conjugate exponents `p` and `p'`, the mean
`a * c + b * d` of the product of `a + b x` and `c + d x` is at most the product of their norms. -/
theorem mul_add_mul_le_twoPointNorm_mul_twoPointNorm {p p' : ℝ} (h : p.HolderConjugate p')
    (a b c d : ℝ) : a * c + b * d ≤ twoPointNorm p a b * twoPointNorm p' c d := by
  have hH := inner_le_Lp_mul_Lq Finset.univ ![a + b, a - b] ![c + d, c - d] h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_div] at hH
  have h2 : (2 : ℝ) ^ p⁻¹ * 2 ^ p'⁻¹ = 2 := by
    rw [← rpow_add two_pos, h.inv_add_inv_eq_one, rpow_one]
  rw [twoPointNorm_def, twoPointNorm_def, div_rpow (by positivity) zero_le_two,
    div_rpow (by positivity) zero_le_two, div_mul_div_comm, h2, le_div_iff₀ two_pos]
  linarith

/-! ### Exponents at most `2` -/

/-- The hypotheses of the two-point inequality force `1 ≤ p`. -/
private lemma one_le_of_sq_mul_le {p q ρ : ℝ} (hq : 1 ≤ q) (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) :
    1 ≤ p := by
  linarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 hq)]

/-- The noise parameter of the two-point inequality satisfies `|ρ| ≤ 1`. -/
private lemma abs_le_one_of_sq_mul_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) : |ρ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith

/-- The coefficients of the two binomial series compare: for exponents `1 ≤ p ≤ q ≤ 2` and
`0 ≤ r ≤ 1` with `r * (q - 1) ≤ p - 1`, the coefficient `r ^ (k + 1) * (p / q) * (q choose 2k+2)`
is nonnegative and at most `p choose 2k+2`. -/
private lemma choose_two_mul_add_two_le {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrpq : r * (q - 1) ≤ p - 1) (k : ℕ) :
    0 ≤ r ^ (k + 1) * (p / q * Ring.choose q (2 * k + 2)) ∧
      r ^ (k + 1) * (p / q * Ring.choose q (2 * k + 2)) ≤ Ring.choose p (2 * k + 2) := by
  have hq0 : q ≠ 0 := by linarith
  induction k with
  | zero =>
    simp only [zero_add, mul_zero, pow_one, TauCeti.Ring.choose_two_right]
    rw [show r * (p / q * (q * (q - 1) / 2)) = p * (r * (q - 1)) / 2 by field_simp]
    have : 0 ≤ r * (q - 1) := mul_nonneg hr (by linarith)
    exact ⟨by positivity, by nlinarith⟩
  | succ k ih =>
    have hm : (2 : ℝ) ≤ 2 * k + 2 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, TauCeti.Ring.choose_add_two_eq q,
      TauCeti.Ring.choose_add_two_eq p, pow_succ]
    push_cast
    set D : ℝ := (2 * k + 2 + 1) * (2 * k + 2 + 2)
    have hD : 0 < D := by positivity
    -- The ratio of consecutive terms on the left is at most that on the right.
    have hA : 0 ≤ (q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) := by nlinarith [hm]
    have hAB : r * ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1))) ≤
        (p - (2 * k + 2)) * (p - (2 * k + 2 + 1)) := by
      calc r * ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1)))
          ≤ (q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) := mul_le_of_le_one_left hA hr₁
        _ ≤ (p - (2 * k + 2)) * (p - (2 * k + 2 + 1)) := by nlinarith
    have hα : 0 ≤ r * ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) / D) := by positivity
    have hαβ : r * ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) / D) ≤
        (p - (2 * k + 2)) * (p - (2 * k + 2 + 1)) / D := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hAB hD.le
    have heq : r ^ (k + 1) * r * (p / q * (Ring.choose q (2 * k + 2) *
        ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) / D))) =
        r ^ (k + 1) * (p / q * Ring.choose q (2 * k + 2)) *
          (r * ((q - (2 * k + 2)) * (q - (2 * k + 2 + 1)) / D)) := by ring
    rw [heq]
    exact ⟨mul_nonneg ih.1 hα, mul_le_mul ih.2 hαβ hα (ih.1.trans ih.2)⟩

/-- The two-point inequality for exponents `1 ≤ p ≤ q ≤ 2`, `a = 1` and `|b| < 1`, with both
sides raised to the power `p`. Both sides are sums of binomial series with nonnegative even
terms. -/
private lemma rpow_div_le_of_abs_lt {p q ρ b : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ 2)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (hρ₁ : |ρ| ≤ 1) (hb : |b| < 1) :
    (((1 + ρ * b) ^ q + (1 - ρ * b) ^ q) / 2) ^ (p / q) ≤ ((1 + b) ^ p + (1 - b) ^ p) / 2 := by
  have hρb := abs_mul_lt_of_abs_le_one hρ₁ hb
  set θ := p / q
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).2 hpq
  set Mq := ((1 + ρ * b) ^ q + (1 - ρ * b) ^ q) / 2
  have hMq0 : 0 ≤ Mq := by
    have h₁ := rpow_nonneg (show 0 ≤ 1 + ρ * b by linarith [neg_abs_le (ρ * b)]) q
    have h₂ := rpow_nonneg (show 0 ≤ 1 - ρ * b by linarith [le_abs_self (ρ * b)]) q
    positivity
  -- Compare the two series term by term, after scaling the first by `θ` and adding `1 - θ` to
  -- its constant term.
  have hseries : θ * Mq + (1 - θ) ≤ ((1 + b) ^ p + (1 - b) ^ p) / 2 := by
    refine hasSum_le (fun k ↦ ?_)
      (((hasSum_ringChoose_two_mul_mul_pow_two_mul q hρb).mul_left θ).add
        (hasSum_ite_eq 0 (1 - θ)))
      (hasSum_ringChoose_two_mul_mul_pow_two_mul p hb)
    rcases k with _ | k
    · simp
    · have hcoef := (choose_two_mul_add_two_le hp hpq hq (sq_nonneg ρ)
        ((sq_le_one_iff_abs_le_one ρ).2 hρ₁) hρ k).2
      have hb2 : 0 ≤ b ^ (2 * (k + 1)) := (even_two_mul (k + 1)).pow_nonneg b
      rw [ite_eq_right k.succ_ne_zero, mul_pow, pow_mul ρ]
      linear_combination mul_le_mul_of_nonneg_right hcoef hb2
  -- Bernoulli's inequality `(1 + t) ^ θ ≤ 1 + θ t` for `0 ≤ θ ≤ 1`.
  have hbern : Mq ^ θ ≤ 1 + θ * (Mq - 1) := by
    simpa using rpow_one_add_le_one_add_mul_self (s := Mq - 1) (by linarith) hθ0 hθ1
  linarith

/-- The two-point inequality for exponents `1 ≤ p ≤ q ≤ 2`, `a = 1` and `|b| < 1`. -/
private lemma twoPointNorm_one_mul_le_of_abs_lt {p q ρ b : ℝ} (hpq : p ≤ q)
    (hq : q ≤ 2) (hq₁ : 1 < q) (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (hb : |b| < 1) :
    twoPointNorm q 1 (ρ * b) ≤ twoPointNorm p 1 b := by
  have hp := one_le_of_sq_mul_le hq₁.le hρ
  have hρ₁ := abs_le_one_of_sq_mul_le hpq hq₁ hρ
  have hρb := abs_mul_lt_of_abs_le_one hρ₁ hb
  have hp0 : 0 < p := by linarith
  have habs (s x : ℝ) (hx : |x| < 1) :
      ((|1 + x| ^ s + |1 - x| ^ s) / 2) = ((1 + x) ^ s + (1 - x) ^ s) / 2 := by
    rw [abs_of_pos (by linarith [neg_abs_le x]), abs_of_pos (by linarith [le_abs_self x])]
  have hMq0 : 0 ≤ ((1 + ρ * b) ^ q + (1 - ρ * b) ^ q) / 2 := by
    rw [← habs q _ hρb]
    positivity
  rw [twoPointNorm_def, twoPointNorm_def, habs q _ hρb, habs p _ hb]
  calc (((1 + ρ * b) ^ q + (1 - ρ * b) ^ q) / 2) ^ q⁻¹
      = ((((1 + ρ * b) ^ q + (1 - ρ * b) ^ q) / 2) ^ (p / q)) ^ p⁻¹ := by
        rw [← rpow_mul hMq0, div_mul_eq_mul_div, mul_inv_cancel₀ hp0.ne', one_div]
    _ ≤ (((1 + b) ^ p + (1 - b) ^ p) / 2) ^ p⁻¹ :=
        rpow_le_rpow (rpow_nonneg hMq0 _) (rpow_div_le_of_abs_lt hp hpq hq hρ hρ₁ hb)
          (inv_nonneg.2 hp0.le)

/-- The two-point inequality for exponents `1 ≤ p ≤ q ≤ 2` and `a = 1`, `|b| ≤ 1`, by continuity
from `|b| < 1`. -/
private lemma twoPointNorm_one_mul_le {p q ρ b : ℝ} (hpq : p ≤ q) (hq : q ≤ 2)
    (hq₁ : 1 < q) (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (hb : |b| ≤ 1) :
    twoPointNorm q 1 (ρ * b) ≤ twoPointNorm p 1 b := by
  have hp := one_le_of_sq_mul_le hq₁.le hρ
  have hcont (s c : ℝ) (hs : 0 < s) : Continuous fun t : ℝ ↦ twoPointNorm s 1 (c * t) := by
    simp only [twoPointNorm_def]
    -- The side goals are the conditions `x ≠ 0 ∨ 0 < e` for the continuity of `x ↦ x ^ e`; the
    -- exponents `e = s` and `e = s⁻¹` are positive.
    fun_prop (disch := exact fun _ ↦ Or.inr (by positivity))
  have hlim (s c : ℝ) (hs : 0 < s) := ((hcont s c hs).tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h := le_of_tendsto_of_tendsto (hlim q (ρ * b) (by linarith)) (hlim p b (by linarith)) ?_
  · simpa using h
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [mul_assoc]
    refine twoPointNorm_one_mul_le_of_abs_lt hpq hq hq₁ hρ ?_
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left ht.1.le hb).trans_lt ht.2

/-- For `|a| ≤ |b|` and `|ρ| ≤ 1`, the norm of `a + ρ b x` is at most that of `b + ρ a x`: the
values `|a| + |ρ b|` and `||a| - |ρ b||` of the first function in absolute value are weakly
majorized by the values `|b| + |ρ a|` and `|b| - |ρ a|` of the second. -/
private lemma twoPointNorm_mul_le_twoPointNorm_mul_swap {q ρ a b : ℝ} (hq : 1 ≤ q)
    (hρ : |ρ| ≤ 1) (hab : |a| ≤ |b|) : twoPointNorm q a (ρ * b) ≤ twoPointNorm q b (ρ * a) := by
  rw [← twoPointNorm_abs_abs q a, ← twoPointNorm_abs_abs q b, abs_mul, abs_mul]
  set x := |a|
  set y := |b|
  set r := |ρ|
  have hx : 0 ≤ x := abs_nonneg a
  have hr : 0 ≤ r := abs_nonneg ρ
  have hry₀ : 0 ≤ r * y := mul_nonneg hr (abs_nonneg b)
  have hrx : r * x ≤ x := mul_le_of_le_one_left hx hρ
  have hry : r * y ≤ y := mul_le_of_le_one_left (hx.trans hab) hρ
  rw [twoPointNorm_def, twoPointNorm_def, abs_of_nonneg (by positivity : 0 ≤ x + r * y),
    abs_of_nonneg (by positivity : 0 ≤ y + r * x), abs_of_nonneg (by linarith : 0 ≤ y - r * x)]
  -- Monotone convex transfer for `t ↦ (max t 0) ^ q`, which is `t ^ q` at the values here.
  have h := sum_comp_le_of_prefixSum_le (a := ![x + r * y, |x - r * y|])
    (b := ![y + r * x, y - r * x]) ?_ ?_ (monotone_max_zero_rpow (by linarith))
    (convexOn_max_zero_rpow hq)
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      max_eq_left (by positivity : 0 ≤ x + r * y), max_eq_left (abs_nonneg (x - r * y)),
      max_eq_left (by positivity : 0 ≤ y + r * x), max_eq_left (by linarith : 0 ≤ y - r * x)] at h
    gcongr
  · refine antitone_vecCons.2 ⟨?_, antitone_vecEmpty⟩
    simp only [Matrix.cons_val_zero]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · intro k
    rcases k with _ | _ | k
    · simp [prefixSum_zero]
    · simp only [zero_add, prefixSum_one, Matrix.cons_val_zero]
      nlinarith
    · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩ :
        x - r * y ≤ 2 * y - x - r * y ∧ r * y - x ≤ 2 * y - x - r * y)
      linarith

/-- The two-point inequality for exponents `1 ≤ p ≤ q ≤ 2`. -/
private lemma twoPointNorm_mul_le_of_le_two {p q ρ : ℝ} (hpq : p ≤ q) (hq : q ≤ 2)
    (hq₁ : 1 < q) (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (a b : ℝ) :
    twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b := by
  have hq0 : q ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith [one_le_of_sq_mul_le hq₁.le hρ]
  have hρ₁ := abs_le_one_of_sq_mul_le hpq hq₁ hρ
  -- The case `|b| ≤ |a|` reduces to `a = 1` by homogeneity.
  have hle (a b : ℝ) (hab : |b| ≤ |a|) : twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [abs_zero, abs_nonpos_iff] at hab
      simp [hab, hq0, hp0]
    calc twoPointNorm q a (ρ * b) = |a| * twoPointNorm q 1 (ρ * (b / a)) := by
          rw [← twoPointNorm_mul_mul hq0]
          congr 1 <;> field_simp
      _ ≤ |a| * twoPointNorm p 1 (b / a) := by
          gcongr
          refine twoPointNorm_one_mul_le hpq hq hq₁ hρ ?_
          rw [abs_div]
          exact div_le_one_of_le₀ hab (abs_nonneg _)
      _ = twoPointNorm p a b := by
          rw [← twoPointNorm_mul_mul hp0]
          congr 1 <;> field_simp
  rcases le_total |b| |a| with h | h
  · exact hle a b h
  · calc twoPointNorm q a (ρ * b) ≤ twoPointNorm q b (ρ * a) :=
          twoPointNorm_mul_le_twoPointNorm_mul_swap hq₁.le hρ₁ h
      _ ≤ twoPointNorm p b a := hle b a h
      _ = twoPointNorm p a b := twoPointNorm_comm p b a

/-! ### Exponents at least `2`, and the general case -/

/-- **Duality.** If the noise parameter `ρ` maps `L^q'` to `L^p'` for the conjugate exponents
`p'` of `p` and `q'` of `q`, then it maps `L^p` to `L^q`. -/
private lemma twoPointNorm_mul_le_of_holderConjugate {p p' q q' ρ : ℝ}
    (hpp' : p.HolderConjugate p') (hqq' : q.HolderConjugate q')
    (h : ∀ c d, twoPointNorm p' c (ρ * d) ≤ twoPointNorm q' c d) (a b : ℝ) :
    twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b := by
  rcases (twoPointNorm_nonneg q a (ρ * b)).eq_or_lt with hL | hL
  · rw [← hL]
    exact twoPointNorm_nonneg _ _ _
  set L := twoPointNorm q a (ρ * b)
  -- The function `g t = sign t * |t| ^ (q - 1)` attains equality in Hölder's inequality between
  -- `L^q` and `L^q'`: `t * g t = |t| ^ q` and `|g t| ^ q' = |t| ^ q`.
  have hg (t : ℝ) : t * (SignType.sign t * |t| ^ (q - 1)) = |t| ^ q ∧
      |(SignType.sign t : ℝ) * |t| ^ (q - 1)| ^ q' = |t| ^ q := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [zero_rpow hqq'.ne_zero, zero_rpow hqq'.sub_one_ne_zero, zero_rpow hqq'.symm.ne_zero]
    have hs : |(SignType.sign t : ℝ)| = 1 := by rcases ht.lt_or_gt with ht | ht <;> simp [ht]
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, mul_comm t, sign_mul_self,
        ← rpow_one_add' (abs_nonneg t) (by simpa using hqq'.ne_zero), add_sub_cancel]
    · rw [abs_mul, hs, one_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg t) _),
        ← rpow_mul (abs_nonneg t), hqq'.sub_one_mul_conj]
  -- Test against the function `c + d x` with values `g u` and `g v`, where `u` and `v` are the
  -- values of `a + ρ b x`.
  set u := a + ρ * b
  set v := a - ρ * b
  obtain ⟨hu₁, hu₂⟩ := hg u
  obtain ⟨hv₁, hv₂⟩ := hg v
  set c := (SignType.sign u * |u| ^ (q - 1) + SignType.sign v * |v| ^ (q - 1)) / 2
  set d := (SignType.sign u * |u| ^ (q - 1) - SignType.sign v * |v| ^ (q - 1)) / 2
  have hLq : L ^ q = (|u| ^ q + |v| ^ q) / 2 := rpow_inv_rpow (by positivity) hqq'.ne_zero
  have hexp : q * q'⁻¹ = q - 1 := by
    rw [← hqq'.one_sub_inv, mul_sub, mul_one, mul_inv_cancel₀ hqq'.ne_zero]
  have hdual : twoPointNorm q' c d = L ^ (q - 1) := by
    rw [twoPointNorm_def, show c + d = SignType.sign u * |u| ^ (q - 1) by ring,
      show c - d = SignType.sign v * |v| ^ (q - 1) by ring, hu₂, hv₂, ← hLq, ← rpow_mul hL.le, hexp]
  have key : L ^ (q - 1) * L ≤ L ^ (q - 1) * twoPointNorm p a b := by
    calc L ^ (q - 1) * L = a * c + b * (ρ * d) := by
          rw [← rpow_add_one hL.ne', sub_add_cancel, hLq, ← hu₁, ← hv₁]
          ring
      _ ≤ twoPointNorm p a b * twoPointNorm p' c (ρ * d) :=
          mul_add_mul_le_twoPointNorm_mul_twoPointNorm hpp' a b c (ρ * d)
      _ ≤ twoPointNorm p a b * twoPointNorm q' c d :=
          mul_le_mul_of_nonneg_left (h c d) (twoPointNorm_nonneg p a b)
      _ = L ^ (q - 1) * twoPointNorm p a b := by rw [hdual, mul_comm]
  exact le_of_mul_le_mul_left key (rpow_pos_of_pos hL _)

/-- The two-point inequality for exponents `2 ≤ p ≤ q`, by duality from the conjugate exponents
`q' ≤ p'` in `[1, 2]`. -/
private lemma twoPointNorm_mul_le_of_two_le {p q ρ : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (a b : ℝ) :
    twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hpp' : p.HolderConjugate (p / (p - 1)) :=
    (holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  have hqq' : q.HolderConjugate (q / (q - 1)) :=
    (holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl
  refine twoPointNorm_mul_le_of_holderConjugate hpp' hqq' (fun c d ↦ ?_) a b
  refine twoPointNorm_mul_le_of_le_two ?_ ?_ hpp'.symm.lt ?_ c d
  · rw [div_le_div_iff₀ hq1 hp1]
    nlinarith
  · rw [div_le_iff₀ hp1]
    linarith
  · field_simp
    linarith

/-- **Bonami's two-point inequality.** For `p ≤ q` with `1 < q` and `ρ ^ 2 * (q - 1) ≤ p - 1`
(which forces `1 ≤ p`), the norm in `L^q` of `a + ρ b x`, for a uniform random sign `x`, is at
most the norm of `a + b x` in `L^p`:

`((|a + ρ b| ^ q + |a - ρ b| ^ q) / 2) ^ (1 / q) ≤ ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (1 / p)`. -/
theorem twoPointNorm_mul_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (a b : ℝ) :
    twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b := by
  have hp := one_le_of_sq_mul_le hq.le hρ
  rcases le_total q 2 with hq₂ | hq₂
  · exact twoPointNorm_mul_le_of_le_two hpq hq₂ hq hρ a b
  rcases le_total 2 p with hp₂ | hp₂
  · exact twoPointNorm_mul_le_of_two_le hp₂ hpq hρ a b
  -- For `p ≤ 2 ≤ q`, factor `ρ = σ * τ` through the exponent `2`, with `τ ^ 2 = p - 1`.
  set τ := √(p - 1)
  set σ := ρ / τ
  have hτ : τ ^ 2 = p - 1 := sq_sqrt (by linarith)
  have hρστ : ρ = σ * τ := by
    rcases eq_or_ne τ 0 with h | h
    · rw [h, zero_pow two_ne_zero] at hτ
      rw [← hτ] at hρ
      have : ρ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left hρ (by linarith)) (sq_nonneg ρ)
      simp [pow_eq_zero_iff two_ne_zero |>.1 this, h]
    · exact (div_mul_cancel₀ ρ h).symm
  have hσ : σ ^ 2 * (q - 1) ≤ 2 - 1 := by
    rw [div_pow, hτ]
    rcases (show (0 : ℝ) ≤ p - 1 by linarith).eq_or_lt with h | h
    · simp [← h]
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      linarith
  calc twoPointNorm q a (ρ * b) = twoPointNorm q a (σ * (τ * b)) := by rw [hρστ, mul_assoc]
    _ ≤ twoPointNorm 2 a (τ * b) := twoPointNorm_mul_le_of_two_le le_rfl hq₂ hσ a (τ * b)
    _ ≤ twoPointNorm p a b :=
        twoPointNorm_mul_le_of_le_two hp₂ le_rfl one_lt_two (by rw [hτ]; linarith) a b

/-- For `|ρ| ≤ 1` the vector `x + ρ • y` is the convex combination of `x + y` and `x - y` with
weights `(1 + ρ) / 2` and `(1 - ρ) / 2`, so its norm is at most the same convex combination of
their norms. Applied to `-ρ`, it bounds `‖x - ρ • y‖`. -/
lemma norm_add_smul_le_of_abs_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : E) :
    ‖x + ρ • y‖ ≤ (1 + ρ) / 2 * ‖x + y‖ + (1 - ρ) / 2 * ‖x - y‖ := by
  obtain ⟨hρ₁, hρ₂⟩ := abs_le.1 hρ
  have h : x + ρ • y = ((1 + ρ) / 2) • (x + y) + ((1 - ρ) / 2) • (x - y) := by module
  rw [h]
  exact convexOn_univ_norm.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith)
    (by ring)

/-! ### Sharpness of the two-point inequality -/

/-- **Second-order expansion of the two-point norm.** For `p ≠ 0` the two-point formula
`twoPointNorm p 1 t` is `1 + (p - 1) / 2 * t ^ 2 + o(t ^ 2)` as `t → 0`. For `1 ≤ p` this is the
`L^p` norm of `1 + t x` for a uniform random sign `x`; for `0 < p < 1` it is the `L^p`
quasinorm, and for other exponents it is only the formula. -/
theorem isLittleO_twoPointNorm_one_sub {p : ℝ} (hp : p ≠ 0) :
    (fun t ↦ twoPointNorm p 1 t - (1 + (p - 1) / 2 * t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2 := by
  -- The binomial series of `(1 + u) ^ r` truncated after `K` terms has remainder `O(u ^ K)`.
  have hbin (r : ℝ) (K : ℕ) : (fun u : ℝ ↦ (1 + u) ^ r -
      ∑ k ∈ Finset.range K, Ring.choose r k * u ^ k) =O[𝓝 0] fun u ↦ u ^ K := by
    obtain ⟨A, ε, hε, h⟩ := exists_abs_one_add_rpow_sub_sum_le r K
    refine Asymptotics.IsBigO.of_bound A ?_
    filter_upwards [Metric.ball_mem_nhds 0 hε] with u hu
    simpa [Real.norm_eq_abs, abs_pow] using h u (by simpa using hu)
  -- The mean `F t` of `|1 ± t| ^ p` is `1 + p (p - 1) / 2 * t ^ 2 + O(t ^ 3)`.
  set F : ℝ → ℝ := fun t ↦ (|1 + t| ^ p + |1 - t| ^ p) / 2 with hF_def
  have hF : (fun t ↦ F t - (1 + p * (p - 1) / 2 * t ^ 2)) =O[𝓝 0] fun t ↦ t ^ 3 := by
    have hneg : (fun t : ℝ ↦ (-t) ^ 3) =O[𝓝 0] fun t ↦ t ^ 3 :=
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) _).neg_left.congr_left fun t ↦
        (Odd.neg_pow (by decide) t).symm
    have hminus := ((hbin p 3).comp_tendsto (by simpa using (continuous_neg.tendsto (0 : ℝ)))).trans
      hneg
    refine (((hbin p 3).add hminus).const_mul_left (1 / 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have ht₁ : 0 < 1 + t := by linarith
    have ht₂ : 0 < 1 - t := by linarith
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Ring.choose_zero_right, Ring.choose_one_right, TauCeti.Ring.choose_two_right, hF_def,
      abs_of_pos ht₁, abs_of_pos ht₂, ← sub_eq_add_neg]
    ring
  -- Hence `w = F - 1` is `O(t ^ 2)`, and `F ^ p⁻¹ = (1 + w) ^ p⁻¹` is `1 + w / p + O(w ^ 2)`.
  have h32 : (fun t : ℝ ↦ t ^ 3) =o[𝓝 0] fun t ↦ t ^ 2 :=
    Asymptotics.isLittleO_pow_pow (by norm_num)
  have hw : (fun t ↦ F t - 1) =O[𝓝 0] fun t ↦ t ^ 2 :=
    ((hF.trans h32.isBigO).add ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left
      (p * (p - 1) / 2))).congr_left fun t ↦ by ring
  have hw₀ : Tendsto (fun t ↦ F t - 1) (𝓝 0) (𝓝 0) :=
    hw.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
  have hw2 : (fun t ↦ (F t - 1) ^ 2) =o[𝓝 0] fun t ↦ t ^ 2 :=
    (hw.pow 2).trans_isLittleO ((Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 2) (n := 4)
      (by norm_num)).congr_left fun t ↦ by ring)
  have hroot : (fun t ↦ (1 + (F t - 1)) ^ p⁻¹ - (1 + p⁻¹ * (F t - 1))) =o[𝓝 0]
      fun t ↦ t ^ 2 := by
    refine (((hbin p⁻¹ 2).comp_tendsto hw₀).trans_isLittleO hw2).congr_left fun t ↦ ?_
    simp [Finset.sum_range_succ]
  refine (hroot.add ((hF.trans_isLittleO h32).const_mul_left p⁻¹)).congr_left fun t ↦ ?_
  simp only [twoPointNorm_def, add_sub_cancel, hF_def]
  field_simp
  ring

/-- **Sharpness of Bonami's two-point inequality.** For `1 ≤ p ≤ q` and `0 ≤ ρ`, the noise
operator `a + b x ↦ a + ρ b x` on functions of one uniform random sign `x` is a contraction from
`L^p` to `L^q` exactly when `ρ ≤ 1` and `ρ ^ 2 * (q - 1) ≤ p - 1`. -/
theorem twoPointNorm_mul_le_iff {p q ρ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hρ : 0 ≤ ρ) :
    (∀ a b : ℝ, twoPointNorm q a (ρ * b) ≤ twoPointNorm p a b) ↔
      ρ ≤ 1 ∧ ρ ^ 2 * (q - 1) ≤ p - 1 := by
  have hp₀ : p ≠ 0 := by positivity
  have hq₀ : q ≠ 0 := by linarith
  constructor
  · intro h
    have hρ₁ : ρ ≤ 1 := by
      simpa [twoPointNorm_zero_left hq₀, twoPointNorm_zero_left hp₀, abs_of_nonneg hρ] using h 0 1
    refine ⟨hρ₁, ?_⟩
    -- Otherwise the second-order expansions at `a = 1` and `b = t` contradict `h` for small `t`.
    by_contra! hlt
    set c := (ρ ^ 2 * (q - 1) - (p - 1)) / 2 with hc
    have hc₀ : 0 < c := by linarith
    have hρt : Tendsto (fun t : ℝ ↦ ρ * t) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_const_mul ρ).tendsto (0 : ℝ))
    have he := (((isLittleO_twoPointNorm_one_sub hq₀).comp_tendsto hρt).trans_isBigO
      (((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left (ρ ^ 2)).congr_left
        fun t ↦ by simp [mul_pow])).sub (isLittleO_twoPointNorm_one_sub hp₀)
    obtain ⟨t, ht, ht₀⟩ := ((he.def (half_pos hc₀)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
    have hct : 0 < c * t ^ 2 := mul_pos hc₀ (sq_pos_of_ne_zero ht₀)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs] at ht
    have hle := h 1 t
    have := (abs_le.1 ht).1
    nlinarith
  · rintro ⟨hρ₁, hρq⟩ a b
    have hq₁ : 1 ≤ q := by linarith
    rcases hq₁.eq_or_lt with rfl | hq₁
    · -- For `p = q = 1` the convex even function `c ↦ |a + c| + |a - c|` grows with `|c|`.
      obtain rfl : p = 1 := le_antisymm hpq hp
      have hρ' : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ₁⟩
      have hplus := norm_add_smul_le_of_abs_le hρ' a b
      have hminus := norm_add_smul_le_of_abs_le ((abs_neg ρ).trans_le hρ') a b
      simp only [Real.norm_eq_abs, smul_eq_mul, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add]
        at hplus hminus
      simp only [twoPointNorm_def, rpow_one, inv_one]
      linarith
    · exact twoPointNorm_mul_le hpq hq₁ hρq a b

end TauCeti
