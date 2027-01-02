/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.BigOperators.Expect

/-!
# Bobkov's inequality on the discrete cube

Let `I` be the Gaussian isoperimetric profile, `TauCeti.Probability.gaussianIsoperimetricProfile`.
Bobkov's two-point inequality bounds `I` at the midpoint of `a, b ∈ [0, 1]` by the average of
`√(I(a)² + ((a - b) / 2)²)` and `√(I(b)² + ((a - b) / 2)²)`. The inequality tensorizes: by
induction on the dimension and the triangle inequality in the plane, every function `f` on a finite
cube with values in `[0, 1]` satisfies `I(𝔼 f) ≤ 𝔼 √(I(f)² + |∇f|²)`, with `|∇f|` the discrete
gradient. The constants do not depend on the dimension, so the inequality passes to Gaussian space
by the central limit theorem; see `TauCeti.Probability.Distributions.Gaussian.Bobkov.Basic`.

## Main results

* `TauCeti.Probability.gaussianIsoperimetricProfile_midpoint_le`: the two-point inequality.
* `TauCeti.Probability.gaussianIsoperimetricProfile_expect_le`: the inequality on the cube
  `ι → ZMod 2` for a finite type `ι`.

## References

* Sergey G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of
  the isoperimetric inequality in Gauss space*, Annals of Probability 25 (1997), 206–214.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace TauCeti.Probability

local notation "I" => gaussianIsoperimetricProfile
local notation "Q" => Measure.quantile (gaussianReal 0 1)

variable {u : ℝ}

/-! ### The two-point inequality

Write `I` for the Gaussian isoperimetric profile and `Q` for the standard Gaussian quantile. On
`(0, 1)` the function `R(u) = I(u)² + u²` has derivative `2 (u - I(u) Q(u))` and second derivative
`2 Q(u)²`, and `Q²` is convex and symmetric about `1 / 2`. These facts bound the even and odd parts
of `R` about a centre `c ≤ 1 / 2`, and the two bounds combine algebraically to the two-point
inequality. -/

/-- The derivative of `I² + id²`. -/
private theorem hasDerivAt_profile_sq_add_sq (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v ↦ I v ^ 2 + v ^ 2) (2 * (u - I u * Q u)) u := by
  refine (((hasDerivAt_gaussianIsoperimetricProfile hu).pow 2).add
    (hasDerivAt_pow 2 u)).congr_deriv ?_
  push_cast
  ring

/-- The derivative of `u - I(u) Q(u)`, half the derivative of `I² + id²`. -/
private theorem hasDerivAt_sub_profile_mul_quantile (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v ↦ v - I v * Q v) (Q u ^ 2) u := by
  have hI := (gaussianIsoperimetricProfile_pos_iff.2 hu).ne'
  refine ((hasDerivAt_id u).sub ((hasDerivAt_gaussianIsoperimetricProfile hu).mul
    (hasDerivAt_quantile_gaussianReal 0 1 hu))).congr_deriv ?_
  rw [← gaussianIsoperimetricProfile_of_mem_Ioo hu, mul_inv_cancel₀ hI]
  ring

/-- The square of the standard Gaussian quantile is convex on `(0, 1)`. -/
private theorem convexOn_quantile_sq : ConvexOn ℝ (Ioo 0 1) fun v ↦ Q v ^ 2 := by
  have hφ (t : ℝ) := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hd {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun v ↦ Q v ^ 2) (2 * (Q v * (gaussianPDFReal 0 1 (Q v))⁻¹)) v := by
    refine ((hasDerivAt_quantile_gaussianReal 0 1 hv).pow 2).congr_deriv ?_
    push_cast
    ring
  -- `t / φ(t)` is increasing, with derivative `(1 + t²) / φ(t)`.
  have hmono : Monotone fun t ↦ t * (gaussianPDFReal 0 1 t)⁻¹ := by
    have h (t : ℝ) : HasDerivAt (fun t ↦ t * (gaussianPDFReal 0 1 t)⁻¹)
        ((1 + t ^ 2) * (gaussianPDFReal 0 1 t)⁻¹) t := by
      refine ((hasDerivAt_id t).mul
        ((hasDerivAt_gaussianPDFReal 0 1 t).inv (hφ t))).congr_deriv ?_
      have := hφ t
      simp only [id, Pi.inv_apply, NNReal.coe_one, sub_zero, div_one]
      field_simp
    refine monotone_of_deriv_nonneg (fun t ↦ (h t).differentiableAt) fun t ↦ ?_
    have hpos := gaussianPDFReal_pos 0 1 t one_ne_zero
    exact (h t).deriv ▸ by positivity
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1)
    (fun v hv ↦ (hd hv).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
  · exact fun v hv ↦ (hd hv).differentiableAt.differentiableWithinAt
  · intro v hv w hw hvw
    rw [(hd hv).deriv, (hd hw).deriv]
    exact mul_le_mul_of_nonneg_left
      (hmono (Measure.monotoneOn_quantile _ hv hw hvw)) zero_le_two

/-- A function on `[0, b]` with nonnegative derivative inside and nonnegative value at `0` is
nonnegative at `b`. -/
private theorem nonneg_of_hasDerivAt {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn f (Icc 0 b)) (h0 : 0 ≤ f 0) (hd : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Ioo 0 b, 0 ≤ f' t) : 0 ≤ f b := by
  rw [← interior_Icc] at hd hn
  exact h0.trans (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hc
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) hn (left_mem_Icc.2 hb) (right_mem_Icc.2 hb) hb)

section Centre

variable {c x : ℝ}

/-- Midpoint convexity of `Q²`. -/
private theorem two_mul_quantile_sq_le (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x < c) :
    2 * Q c ^ 2 ≤ Q (c + x) ^ 2 + Q (c - x) ^ 2 := by
  have h := convexOn_quantile_sq.2 (⟨by linarith, by linarith⟩ : c + x ∈ Ioo (0 : ℝ) 1)
    (⟨by linarith, by linarith⟩ : c - x ∈ Ioo (0 : ℝ) 1) (one_half_pos (α := ℝ)).le
    (one_half_pos (α := ℝ)).le (add_halves 1)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (c + x) + 1 / 2 * (c - x) = c by ring] at h
  linarith

/-- Of two points at the same distance from `c ≤ 1 / 2`, the left one has the larger `Q²`. -/
private theorem quantile_add_sq_le (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x < c) :
    Q (c + x) ^ 2 ≤ Q (c - x) ^ 2 := by
  have h₁ : c + x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h₂ : c - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle := Measure.monotoneOn_quantile (gaussianReal 0 1) h₂ h₁ (by linarith)
  have hge := Measure.monotoneOn_quantile (gaussianReal 0 1) h₁
    (b := 1 - (c - x)) ⟨by linarith, by linarith⟩ (by linarith)
  rw [quantile_gaussianReal_one_sub 0 1 h₂] at hge
  rw [← sq_abs (Q (c - x)), abs_of_nonpos (by linarith)]
  exact sq_le_sq' (by linarith) (by linarith)

/-- The even part of `R(u) = I(u)² + u²` about `c` grows at least like `Φ⁻¹(c)² x²`. -/
private theorem two_mul_add_le_even (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    2 * (I c ^ 2 + c ^ 2) + 2 * Q c ^ 2 * x ^ 2 ≤
      (I (c + x) ^ 2 + (c + x) ^ 2) + (I (c - x) ^ 2 + (c - x) ^ 2) := by
  have hcont := continuous_gaussianIsoperimetricProfile
  have key := nonneg_of_hasDerivAt (b := x)
    (f := fun t ↦ (I (c + t) ^ 2 + (c + t) ^ 2) + (I (c - t) ^ 2 + (c - t) ^ 2) -
      (2 * (I c ^ 2 + c ^ 2) + 2 * Q c ^ 2 * t ^ 2))
    (f' := fun t ↦ 2 * (((c + t) - I (c + t) * Q (c + t)) - ((c - t) - I (c - t) * Q (c - t)) -
      2 * Q c ^ 2 * t)) hx0 (by fun_prop) (by simp; linarith) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · linarith
  · have h₁ := HasDerivAt.comp_const_add c t
      (hasDerivAt_profile_sq_add_sq ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h₂ := HasDerivAt.comp_const_sub c t
      (hasDerivAt_profile_sq_add_sq ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ((h₁.add h₂).sub (((hasDerivAt_pow 2 t).const_mul (2 * Q c ^ 2)).const_add
      (2 * (I c ^ 2 + c ^ 2)))).congr_deriv ?_
    push_cast
    ring
  · refine mul_nonneg zero_le_two (nonneg_of_hasDerivAt (b := t)
      (f := fun s ↦ ((c + s) - I (c + s) * Q (c + s)) - ((c - s) - I (c - s) * Q (c - s)) -
        2 * Q c ^ 2 * s)
      (f' := fun s ↦ Q (c + s) ^ 2 + Q (c - s) ^ 2 - 2 * Q c ^ 2) ht.1.le ?_ (by simp) ?_ ?_)
    all_goals
      have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt
          (fun s ↦ ((c + s) - I (c + s) * Q (c + s)) - ((c - s) - I (c - s) * Q (c - s)) -
            2 * Q c ^ 2 * s) (Q (c + s) ^ 2 + Q (c - s) ^ 2 - 2 * Q c ^ 2) s := by
        have h₁ := HasDerivAt.comp_const_add c s
          (hasDerivAt_sub_profile_mul_quantile ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
        have h₂ := HasDerivAt.comp_const_sub c s
          (hasDerivAt_sub_profile_mul_quantile ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩)
        refine ((h₁.sub h₂).sub ((hasDerivAt_id s).const_mul (2 * Q c ^ 2))).congr_deriv ?_
        ring
    · exact fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ hd s (Ioo_subset_Icc_self hs)
    · exact fun s hs ↦ by linarith [two_mul_quantile_sq_le hc hs.1.le (by linarith [hs.2, ht.2])]

/-- The odd part of `R(u) = I(u)² + u²` about `c ≤ 1 / 2` grows at most linearly. -/
private theorem odd_le_four_mul (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    (I (c + x) ^ 2 + (c + x) ^ 2) - (I (c - x) ^ 2 + (c - x) ^ 2) ≤ 4 * x * (c - I c * Q c) := by
  have hcont := continuous_gaussianIsoperimetricProfile
  have key := nonneg_of_hasDerivAt (b := x)
    (f := fun t ↦ 4 * t * (c - I c * Q c) -
      ((I (c + t) ^ 2 + (c + t) ^ 2) - (I (c - t) ^ 2 + (c - t) ^ 2)))
    (f' := fun t ↦ 2 * (2 * (c - I c * Q c) - ((c + t) - I (c + t) * Q (c + t)) -
      ((c - t) - I (c - t) * Q (c - t)))) hx0 (by fun_prop) (by simp) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
  · linarith
  · have h₁ := HasDerivAt.comp_const_add c t
      (hasDerivAt_profile_sq_add_sq ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩)
    have h₂ := HasDerivAt.comp_const_sub c t
      (hasDerivAt_profile_sq_add_sq ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ((((hasDerivAt_id t).const_mul 4).mul_const (c - I c * Q c)).sub
      (h₁.sub h₂)).congr_deriv ?_
    ring
  · refine mul_nonneg zero_le_two (nonneg_of_hasDerivAt (b := t)
      (f := fun s ↦ 2 * (c - I c * Q c) - ((c + s) - I (c + s) * Q (c + s)) -
        ((c - s) - I (c - s) * Q (c - s)))
      (f' := fun s ↦ Q (c - s) ^ 2 - Q (c + s) ^ 2) ht.1.le ?_ (by simp; linarith) ?_ ?_)
    all_goals
      have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt
          (fun s ↦ 2 * (c - I c * Q c) - ((c + s) - I (c + s) * Q (c + s)) -
            ((c - s) - I (c - s) * Q (c - s))) (Q (c - s) ^ 2 - Q (c + s) ^ 2) s := by
        have h₁ := HasDerivAt.comp_const_add c s
          (hasDerivAt_sub_profile_mul_quantile
            ⟨by linarith [hs.1, ht.1, ht.2], by linarith [hs.2, ht.2]⟩)
        have h₂ := HasDerivAt.comp_const_sub c s
          (hasDerivAt_sub_profile_mul_quantile ⟨by linarith [hs.2, ht.2], by linarith [hs.1]⟩)
        convert (h₁.const_sub (2 * (c - I c * Q c))).sub h₂ using 1
        ring
    · exact fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ hd s (Ioo_subset_Icc_self hs)
    · exact fun s hs ↦ by linarith [quantile_add_sq_le hc hs.1.le (by linarith [hs.2, ht.2])]

/-- `I` is at least as large at `c + x` as at `c - x` when `c ≤ 1 / 2`. -/
private theorem profile_sub_le_add (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    I (c - x) ≤ I (c + x) := by
  have h := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.min_le_of_mem_Icc
    (x := c - x) (y := 1 - (c - x)) (z := c + x) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rwa [gaussianIsoperimetricProfile_one_sub, min_self] at h

/-- The two-point inequality at `c - x` and `c + x`, for a midpoint `c ≤ 1 / 2`. -/
private theorem two_mul_profile_le_of_le_half (hc : c ≤ 1 / 2) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    2 * I c ≤ √(I (c - x) ^ 2 + x ^ 2) + √(I (c + x) ^ 2 + x ^ 2) := by
  rcases (hx0.trans hxc).eq_or_lt with rfl | hc0
  · simp only [gaussianIsoperimetricProfile_zero, mul_zero]
    positivity
  have heven := two_mul_add_le_even hc0 hc hx0 hxc
  have hodd := odd_le_four_mul hc hx0 hxc
  have hmono := profile_sub_le_add hc hx0 hxc
  have hsq : I (c - x) ^ 2 ≤ I (c + x) ^ 2 :=
    pow_le_pow_left₀ (gaussianIsoperimetricProfile_nonneg _) hmono 2
  set A := I (c - x) ^ 2
  set B := I (c + x) ^ 2
  have hs := Real.sqrt_nonneg (A + x ^ 2)
  have ht := Real.sqrt_nonneg (B + x ^ 2)
  have hs2 : √(A + x ^ 2) ^ 2 = A + x ^ 2 := Real.sq_sqrt (by positivity)
  have ht2 : √(B + x ^ 2) ^ 2 = B + x ^ 2 := Real.sq_sqrt (by positivity)
  set s := √(A + x ^ 2)
  set t := √(B + x ^ 2)
  -- The odd part squared is at most `8 I(c)²` times the even part.
  have hBA : (B - A) ^ 2 ≤ (4 * x * (I c * Q c)) ^ 2 := by
    rw [← sq_abs (4 * x * (I c * Q c))]
    refine pow_le_pow_left₀ (by linarith) (le_trans ?_ (neg_le_abs _)) 2
    linarith
  have hAB : 2 * Q c ^ 2 * x ^ 2 ≤ A + B + 2 * x ^ 2 - 2 * I c ^ 2 := by linarith
  have hfac : 0 ≤ ((s + t) ^ 2 - (2 * I c) ^ 2) * ((2 * I c) ^ 2 - (t - s) ^ 2) := by
    have hprod : (t - s) * (s + t) = B - A := by linarith [mul_self_sub_mul_self t s]
    nlinarith [mul_le_mul_of_nonneg_left hAB (mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num)
      (sq_nonneg (I c))), congrArg (· ^ 2) hprod]
  by_contra! hlt
  have h₁ : (s + t) ^ 2 < (2 * I c) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  have h₂ : (t - s) ^ 2 ≤ (s + t) ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 (h₂.trans_lt h₁))]

end Centre

/-- **Bobkov's two-point inequality.** For `a` and `b` in `[0, 1]`, the Gaussian isoperimetric
profile `I` at the midpoint of `a` and `b` is at most the average over `{a, b}` of
`√(I(·)² + ((a - b) / 2)²)`. -/
theorem gaussianIsoperimetricProfile_midpoint_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile ((a + b) / 2) ≤
      (√(gaussianIsoperimetricProfile a ^ 2 + ((a - b) / 2) ^ 2) +
        √(gaussianIsoperimetricProfile b ^ 2 + ((a - b) / 2) ^ 2)) / 2 := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rwa [add_comm b a, ← neg_sub a b, neg_div, neg_sq, add_comm (√_)] at h
  wlog hc : (a + b) / 2 ≤ 1 / 2 generalizing a b
  · have h := this (a := 1 - b) (b := 1 - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith) (by linarith)
    rw [show (1 - b + (1 - a)) / 2 = 1 - (a + b) / 2 by ring,
      show (1 - b - (1 - a)) / 2 = (a - b) / 2 by ring] at h
    simp only [gaussianIsoperimetricProfile_one_sub] at h
    linarith
  have h := two_mul_profile_le_of_le_half (c := (a + b) / 2) (x := (b - a) / 2) hc (by linarith)
    (by linarith [ha.1])
  rw [show (a + b) / 2 - (b - a) / 2 = a by ring, show (a + b) / 2 + (b - a) / 2 = b by ring,
    show ((b - a) / 2) ^ 2 = ((a - b) / 2) ^ 2 by ring] at h
  linarith


/-! ### The discrete cube -/

/-- The triangle inequality in the plane for finite averages. -/
private theorem sqrt_sq_expect_add_sq_expect_le {α : Type*} [Fintype α] (g d : α → ℝ) :
    √((𝔼 a, g a) ^ 2 + (𝔼 a, d a) ^ 2) ≤ 𝔼 a, √(g a ^ 2 + d a ^ 2) := by
  have h := RCLike.norm_expect_le (K := ℂ) (s := univ) (f := fun a ↦ (g a + d a * Complex.I : ℂ))
  simpa only [expect_add_distrib, ← expect_mul, ← Complex.ofReal_expect,
    Complex.norm_add_mul_I] using h

/-- The average over the `(n + 1)`-dimensional cube splits off the first coordinate. -/
private theorem expect_cube_succ {n : ℕ} (F : (Fin (n + 1) → ZMod 2) → ℝ) :
    𝔼 x, F x = (𝔼 y, F (Fin.cons 0 y) + 𝔼 y, F (Fin.cons 1 y)) / 2 := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ ↦ ZMod 2)
    (fun p ↦ F (Fin.cons p.1 p.2)) F fun _ ↦ rfl, expect_prod_type,
    Fintype.expect_eq_sum_div_card (ι := ZMod 2), ZMod.card, Nat.cast_ofNat]
  exact congrArg (· / 2) (Fin.sum_univ_two fun s ↦ 𝔼 y, F (Fin.cons s y))

/-- Bobkov's inequality on the cube indexed by `Fin n`, by induction on `n`. -/
private theorem profile_expect_fin_le : ∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℝ),
    (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    I (𝔼 x, f x) ≤ 𝔼 x, √(I (f x) ^ 2 + ∑ i, ((f x - f (x + Pi.single i 1)) / 2) ^ 2)
  | 0, f, _ => by
    simp [Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _)]
  | n + 1, f, hf => by
    have hmem (s : ZMod 2) : 𝔼 y, f (Fin.cons s y) ∈ Icc (0 : ℝ) 1 :=
      ⟨expect_nonneg fun _ _ ↦ (hf _).1, expect_le univ_nonempty fun _ _ ↦ (hf _).2⟩
    -- One half-cube: apply the induction hypothesis and the triangle inequality in the plane.
    have hstep (s : ZMod 2) : √(I (𝔼 y, f (Fin.cons s y)) ^ 2 +
        ((𝔼 y, f (Fin.cons s y) - 𝔼 y, f (Fin.cons (s + 1) y)) / 2) ^ 2) ≤
        𝔼 y, √(I (f (Fin.cons s y)) ^ 2 +
          ∑ i, ((f (Fin.cons s y) - f (Fin.cons s y + Pi.single i 1)) / 2) ^ 2) := by
      rw [← expect_sub_distrib, expect_div]
      refine (Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀
        (gaussianIsoperimetricProfile_nonneg _)
        (profile_expect_fin_le (fun y ↦ f (Fin.cons s y)) fun y ↦ hf _) 2) _)).trans
        ((sqrt_sq_expect_add_sq_expect_le _ _).trans_eq ?_)
      refine expect_congr rfl fun y _ ↦ congrArg _ ?_
      rw [Real.sq_sqrt (by positivity), Fin.sum_univ_succ, add_assoc]
      congr 1
      rw [add_comm]
      have h0 : (Fin.cons s y : Fin (n + 1) → ZMod 2) + Pi.single 0 1 = Fin.cons (s + 1) y := by
        ext j; cases j using Fin.cases <;> simp
      have hi (i : Fin n) : (Fin.cons s y : Fin (n + 1) → ZMod 2) + Pi.single i.succ 1 =
          Fin.cons s (y + Pi.single i 1) := by
        ext j; cases j using Fin.cases <;> simp [Pi.single_apply]
      simp only [h0, hi]
    have h01 := hstep 0
    have h10 := hstep 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at h10
    rw [zero_add] at h01
    rw [expect_cube_succ f, expect_cube_succ]
    refine (gaussianIsoperimetricProfile_midpoint_le (hmem 0) (hmem 1)).trans ?_
    rw [← neg_sub, neg_div, neg_sq] at h10
    linarith

/-- **Bobkov's inequality on the discrete cube.** For `f` on the cube `ι → ZMod 2` with values in
`[0, 1]`, the Gaussian isoperimetric profile `I` satisfies `I(𝔼 f) ≤ 𝔼 √(I(f)² + |∇f|²)`, where
`|∇f|²` is the sum over the coordinates `i` of the squares of half the change of `f` when the
coordinate `i` is flipped. -/
theorem gaussianIsoperimetricProfile_expect_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (𝔼 x, f x) ≤
      𝔼 x, √(gaussianIsoperimetricProfile (f x) ^ 2 +
        ∑ i, ((f x - f (x + Pi.single i 1)) / 2) ^ 2) := by
  let e := Fintype.equivFin ι
  let e' : (ι → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) := e.arrowCongr (Equiv.refl _)
  have h := profile_expect_fin_le (fun y ↦ f (e'.symm y)) fun y ↦ hf _
  rw [← Fintype.expect_equiv e' f _ fun x ↦ by simp,
    ← Fintype.expect_equiv e' _ _ fun x ↦ rfl] at h
  refine h.trans_eq (expect_congr rfl fun x _ ↦ ?_)
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  have hi (i : ι) : e'.symm (e' x + Pi.single (e i) 1) = x + Pi.single i 1 := by
    ext j
    simp [e', Pi.single_apply]
  simp only [hi]

end TauCeti.Probability
