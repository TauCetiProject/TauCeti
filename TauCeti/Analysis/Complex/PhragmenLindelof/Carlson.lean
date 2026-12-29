/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Carlson's theorem

Let `f` be holomorphic on the open right half-plane, continuous on its closure and of exponential
type there. If `‖f (i y)‖ ≤ C exp (c |y|)` on the imaginary axis for some `c < π`, and `f` vanishes
at all large natural numbers, then `f` vanishes identically. The function `z ↦ sin (π z)` shows
that the condition `c < π` cannot be weakened to `c ≤ π`.

Carlson's theorem extends an identity known at the natural numbers to a half-plane. It is used in
this way for Selberg's integral, whose dependence on a parameter `γ` is first found for `γ ∈ ℕ`.

## Main results

* `TauCeti.PhragmenLindelof.norm_le_mul_exp_re_add_abs_im_of_norm_le_exp`: a function of
  exponential type on the right half-plane with `‖f x‖ ≤ C exp (a x)` on the positive real axis and
  `‖f (i y)‖ ≤ C exp (c |y|)` on the imaginary axis satisfies
  `‖f z‖ ≤ C exp (a Re z + c |Im z|)` on the closed half-plane.
* `Complex.eq_zero_of_carlson`: **Carlson's theorem**.

## Proof

The first result is the Phragmén–Lindelöf principle in the two quadrants. By it, and since
`‖sin (π z)‖` is comparable to `exp (π |Im z|)` away from the integers, the quotient
`f z / sin (π z)` is bounded by a multiple of `exp (τ Re z - (π - c) |Im z|)`. Near an integer this
bound comes from the maximum modulus principle on a rectangle. After multiplication by
`exp (-A z)` for large `A` the quotient is exponentially small in every direction of a half-plane,
so it vanishes by `TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.8.1 and the remark on p. 110.
-/

public section

open Complex Filter Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {z : ℂ}

namespace TauCeti.PhragmenLindelof

/-! ### Exponential bounds on the right half-plane -/

private theorem norm_exp_mul_smul (a b : ℝ) (w : ℂ) (v : E) :
    ‖Complex.exp ((-a + b * I) * w) • v‖ = Real.exp (-(a * w.re) - b * w.im) * ‖v‖ := by
  rw [norm_smul, Complex.norm_exp]
  congr 2
  simp [mul_re, sub_eq_add_neg]

private theorem isBigO_exp_mul_smul {τ B : ℝ} {s : Set ℂ}
    (hB : ∀ w ∈ s, ‖f w‖ ≤ B * Real.exp (τ * ‖w‖)) (a b : ℝ) :
    (fun w ↦ Complex.exp ((-a + b * I) * w) • f w) =O[Bornology.cobounded ℂ ⊓ 𝓟 s]
      fun w ↦ Real.exp ((|a| + |b| + τ) * ‖w‖ ^ (1 : ℝ)) := by
  refine .of_bound B (eventually_inf_principal.2 <| .of_forall fun w hw ↦ ?_)
  have ha : -(a * w.re) ≤ |a| * ‖w‖ := (neg_le_abs _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg a)
  have hb : -(b * w.im) ≤ |b| * ‖w‖ := (neg_le_abs _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_im_le_norm w) (abs_nonneg b)
  rw [norm_exp_mul_smul, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(a * w.re) - b * w.im) * ‖f w‖
      ≤ Real.exp ((|a| + |b|) * ‖w‖) * (B * Real.exp (τ * ‖w‖)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hB w hw) (norm_nonneg _) (Real.exp_pos _).le
    _ = B * Real.exp ((|a| + |b| + τ) * ‖w‖) := by
        rw [mul_left_comm, ← Real.exp_add, ← add_mul]

/-- **Exponential bound on the right half-plane.** Let `f` be holomorphic on the open right
half-plane, continuous on its closure and of exponential type. If `‖f x‖ ≤ C exp (a x)` on the
positive real axis and `‖f (i y)‖ ≤ C exp (c |y|)` on the imaginary axis, then
`‖f z‖ ≤ C exp (a Re z + c |Im z|)` on the closed right half-plane. -/
theorem norm_le_mul_exp_re_add_abs_im_of_norm_le_exp {τ B C a c : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.re})
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B * Real.exp (τ * ‖z‖))
    (hre : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * Real.exp (a * x))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (c * |y|)) (hz : 0 ≤ z.re) :
    ‖f z‖ ≤ C * Real.exp (a * z.re + c * |z.im|) := by
  have hd (b : ℝ) : DiffContOnCl ℂ (fun w ↦ Complex.exp ((-a + b * I) * w) • f w) {z | 0 < z.re} :=
    (differentiable_id.const_mul _).cexp.diffContOnCl.smul hf
  have hreal (b x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp ((-a + b * I) * x) • f x‖ ≤ C := by
    rw [norm_exp_mul_smul, ofReal_re, ofReal_im, mul_zero, sub_zero, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    rcases hx.eq_or_lt with rfl | hx
    · simpa using him 0
    · exact hre x hx
  have himag (b y : ℝ) (hy : b * y = c * |y|) :
      ‖Complex.exp ((-a + b * I) * (y * I)) • f (y * I)‖ ≤ C := by
    rw [norm_exp_mul_smul, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_zero, neg_zero,
      zero_sub, mul_one, hy, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
      mul_comm (Real.exp _)]
    exact him y
  -- It suffices to bound the twisted function with `b = ± c`, according to the sign of `Im z`.
  have hconcl (b : ℝ) (hb : b * z.im = c * |z.im|)
      (h : ‖Complex.exp ((-a + b * I) * z) • f z‖ ≤ C) :
      ‖f z‖ ≤ C * Real.exp (a * z.re + c * |z.im|) := by
    rwa [norm_exp_mul_smul, hb, sub_eq_add_neg, ← neg_add, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at h
  rcases le_total 0 z.im with h | h
  · refine hconcl c (by rw [abs_of_nonneg h]) <| _root_.PhragmenLindelof.quadrant_I
      ((hd c).mono fun w hw ↦ hw.1)
      ⟨1, one_lt_two, _, isBigO_exp_mul_smul (fun w hw ↦ hB w (mem_reProdIm.1 hw).1) a c⟩
      (hreal c) (fun y hy ↦ himag c y (by rw [abs_of_nonneg hy])) hz h
  · refine hconcl (-c) (by rw [abs_of_nonpos h]; ring) <| _root_.PhragmenLindelof.quadrant_IV
      ((hd (-c)).mono fun w hw ↦ hw.1)
      ⟨1, one_lt_two, _, isBigO_exp_mul_smul (fun w hw ↦ hB w (mem_reProdIm.1 hw).1) a (-c)⟩
      (hreal (-c)) (fun y hy ↦ himag (-c) y (by rw [abs_of_nonpos hy]; ring)) hz h

end TauCeti.PhragmenLindelof

namespace Complex

/-! ### Division by `sin (π z)` -/

/-- On the horizontal lines at height at least `1`, and on the vertical lines halfway between
integers, `‖sin (π z)‖` is at least `exp (π |Im z|) / 4`. -/
private theorem exp_div_four_le_norm_sin_pi_mul
    (hz : 1 ≤ |z.im| ∨ ∃ n : ℤ, z.re = n + 1 / 2) :
    Real.exp (π * |z.im|) / 4 ≤ ‖sin (π * z)‖ := by
  rcases hz with hz | ⟨n, hn⟩
  · refine le_trans ?_ (abs_sinh_im_le_norm_sin (π * z))
    rw [im_ofReal_mul, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq]
    have h1 : 1 ≤ π * |z.im| := by nlinarith [Real.two_le_pi]
    have h2 : 2 ≤ Real.exp (π * |z.im|) := by linarith [Real.add_one_le_exp (π * |z.im|)]
    have h3 : Real.exp (-(π * |z.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · have h := abs_sin_re_mul_cosh_im_le_norm_sin (π * z)
    have hsin : |Real.sin (π * (n + 1 / 2))| = 1 := by
      rw [show π * ((n : ℝ) + 1 / 2) = n * π + π / 2 by ring, Real.sin_add_pi_div_two,
        Real.abs_cos_int_mul_pi]
    rw [re_ofReal_mul, im_ofReal_mul, hn, hsin, one_mul] at h
    refine le_trans ?_ h
    have := Real.exp_le_two_mul_cosh |π * z.im|
    rw [Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos] at this
    linarith [Real.exp_pos (π * |z.im|)]

/-- The bound for the quotient by `sin (π z)` at the points covered by
`exp_div_four_le_norm_sin_pi_mul`. -/
private theorem norm_le_of_norm_sin_pi_mul_smul_le {v : E} {C t c : ℝ}
    (hz : 1 ≤ |z.im| ∨ ∃ n : ℤ, z.re = n + 1 / 2)
    (hv : ‖sin (π * z) • v‖ ≤ C * Real.exp (t + c * |z.im|)) :
    ‖v‖ ≤ 4 * C * Real.exp (t - (π - c) * |z.im|) := by
  rw [norm_smul] at hv
  have h := (mul_le_mul_of_nonneg_right (exp_div_four_le_norm_sin_pi_mul hz)
    (norm_nonneg v)).trans hv
  rw [div_mul_eq_mul_div, div_le_iff₀ four_pos, ← le_div_iff₀' (Real.exp_pos _)] at h
  refine h.trans_eq ?_
  rw [mul_right_comm, mul_div_assoc, ← Real.exp_sub, mul_comm C]
  congr 2
  ring

/-- **The quotient by `sin (π z)`.** Let `h` be holomorphic with `f z = sin (π z) • h z` on the
half-plane `n₀ - 1 / 2 < Re z`, for an integer `n₀`. If `‖f z‖ ≤ C exp (τ Re z + c |Im z|)` there,
with `0 ≤ τ` and `c ≤ π`, then `‖h z‖` is at most a constant multiple of
`exp (τ Re z - (π - c) |Im z|)` for `n₀ + 1 / 2 < Re z`. -/
private theorem norm_le_of_eq_sin_pi_mul_smul {h : ℂ → E} {C τ c : ℝ} {n₀ : ℤ} (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (hc : c ≤ π) (hh : DifferentiableOn ℂ h {z | n₀ - 1 / 2 < z.re})
    (hfh : ∀ z ∈ {z : ℂ | n₀ - 1 / 2 < z.re}, f z = sin (π * z) • h z)
    (hf : ∀ z ∈ {z : ℂ | n₀ - 1 / 2 < z.re}, ‖f z‖ ≤ C * Real.exp (τ * z.re + c * |z.im|))
    (hz : n₀ + 1 / 2 < z.re) :
    ‖h z‖ ≤ 4 * C * Real.exp (τ + (π - c)) * Real.exp (τ * z.re - (π - c) * |z.im|) := by
  -- The bound away from the integers.
  have hfar (w : ℂ) (hw : n₀ - 1 / 2 < w.re) (hw' : 1 ≤ |w.im| ∨ ∃ n : ℤ, w.re = n + 1 / 2) :
      ‖h w‖ ≤ 4 * C * Real.exp (τ * w.re - (π - c) * |w.im|) :=
    norm_le_of_norm_sin_pi_mul_smul_le hw' (hfh w hw ▸ hf w hw)
  have hexp : 1 ≤ Real.exp (τ + (π - c)) := Real.one_le_exp (by linarith)
  rcases le_or_gt 1 |z.im| with him | him
  · refine (hfar z (by linarith) (.inl him)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hexp)
      (Real.exp_pos _).le
  -- For `|Im z| < 1` apply the maximum modulus principle on a rectangle around `z`.
  set m : ℤ := ⌊z.re - 1 / 2⌋
  have hm1 : (m : ℝ) + 1 / 2 ≤ z.re := by linarith [Int.floor_le (z.re - 1 / 2)]
  have hm2 : z.re < m + 1 + 1 / 2 := by linarith [Int.lt_floor_add_one (z.re - 1 / 2)]
  have hm0 : (n₀ : ℝ) ≤ m := Int.cast_le.2 (Int.le_floor.2 (by linarith))
  let R : Set ℂ := Ioo (m + 1 / 2 : ℝ) (m + 1 + 1 / 2) ×ℂ Ioo (-1) 1
  have hcl : closure R = Icc (m + 1 / 2 : ℝ) (m + 1 + 1 / 2) ×ℂ Icc (-1) 1 := by
    rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
  have hsub : closure R ⊆ {z : ℂ | n₀ - 1 / 2 < z.re} := fun w hw ↦ by
    rw [hcl, mem_reProdIm] at hw
    change (n₀ : ℝ) - 1 / 2 < w.re
    linarith [hw.1.1, hm0]
  have hzR : z ∈ closure R := by
    rw [hcl]; exact ⟨⟨hm1, hm2.le⟩, abs_le.1 him.le⟩
  have hmax := norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
    (hh.mono hsub).diffContOnCl (C := 4 * C * Real.exp (τ * (z.re + 1))) (fun w hw ↦ ?_) hzR
  · refine hmax.trans ?_
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 him.le)]
  · have hwcl : w ∈ closure R := frontier_subset_closure hw
    have hwre : w.re ≤ z.re + 1 := by
      rw [hcl, mem_reProdIm] at hwcl
      linarith [hwcl.1.2]
    refine (hfar w (hsub hwcl) ?_).trans ?_
    · rw [frontier_reProdIm, frontier_Ioo (by linarith), frontier_Ioo (by norm_num)] at hw
      rcases hw with ⟨-, h1 | h1⟩ | ⟨h1 | h1, -⟩
      · exact .inl (by rw [h1]; norm_num)
      · exact .inl (by rw [h1]; norm_num)
      · exact .inr ⟨m, h1⟩
      · exact .inr ⟨m + 1, by rw [h1]; push_cast; ring⟩
    · gcongr
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (abs_nonneg w.im), mul_le_mul_of_nonneg_left hwre hτ]

/-! ### Carlson's theorem -/

/-- A holomorphic function on `n₀ - 1 / 2 < Re z` that vanishes at the integers `n ≥ n₀` is
holomorphically divisible there by `sin (π z)`. -/
private theorem exists_differentiableOn_eq_sin_pi_mul_smul {f : ℂ → ℂ} {n₀ : ℤ}
    (hf : DifferentiableOn ℂ f {z | n₀ - 1 / 2 < z.re}) (hzero : ∀ n : ℤ, n₀ ≤ n → f n = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {z | n₀ - 1 / 2 < z.re} ∧
      ∀ z ∈ {z : ℂ | n₀ - 1 / 2 < z.re}, f z = sin (π * z) • h z := by
  classical
  -- The zeros of `sin (π z)` in the half-plane are the integers `n ≥ n₀`, and they are simple.
  have hint (a : ℂ) (ha : n₀ - 1 / 2 < a.re) (hsin : sin (π * a) = 0) :
      ∃ k : ℤ, a = k ∧ f a = 0 := by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
    obtain rfl : a = k := by
      rw [mul_comm] at hk
      exact mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) hk
    rw [intCast_re] at ha
    have hk' : (n₀ : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
    exact ⟨k, rfl, hzero k (Int.lt_add_one_iff.1 (Int.cast_lt.1 hk'))⟩
  refine ⟨_, fun a ha ↦ (TauCeti.differentiableAt_ite_deriv_div (f := f)
    (g := fun w ↦ sin (π * w)) (hf.analyticAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds ha)) (by fun_prop) (fun hsin ↦ ?_)
      fun hsin ↦ (hint a ha hsin).choose_spec.2).differentiableWithinAt, fun a ha ↦ ?_⟩
  · obtain ⟨k, rfl, -⟩ := hint a ha hsin
    rw [deriv_sin_pi_mul_intCast]
    exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  · by_cases hsin : sin (π * a) = 0
    · rw [(hint a ha hsin).choose_spec.2, hsin, zero_smul]
    · rw [ite_eq_right hsin, smul_eq_mul, mul_div_cancel₀ _ hsin]

/-- A holomorphic function on a half-plane bounded by `K exp (τ Re z - δ |Im z|)` with `δ > 0`
vanishes: multiplied by `exp (-(τ + δ) z)` it is exponentially small. -/
private theorem eqOn_zero_of_norm_le_mul_exp_sub {h : ℂ → E} {a K τ δ : ℝ} (ha : 0 ≤ a)
    (hδ : 0 < δ) (hh : DifferentiableOn ℂ h {z | a < z.re})
    (hb : ∀ z : ℂ, a < z.re → ‖h z‖ ≤ K * Real.exp (τ * z.re - δ * |z.im|)) :
    EqOn h 0 {z | a < z.re} := by
  have h0 : EqOn (fun w ↦ Complex.exp (-((τ + δ : ℝ) : ℂ) * w) • h w) 0 {w | a < w.re} := by
    refine TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm hδ (K := K)
      (DifferentiableOn.smul (by fun_prop) hh) fun w hw ↦ ?_
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb w hw)) (Real.exp_pos _)
    rw [norm_smul, norm_exp, ← ofReal_neg, re_ofReal_mul]
    refine (mul_le_mul_of_nonneg_left (hb w hw) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have := mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im w) hδ.le
    rw [abs_of_pos (by linarith)] at this
    linarith
  exact fun w hw ↦ (smul_eq_zero.1 (h0 hw)).resolve_left (exp_ne_zero _)

private theorem eq_zero_of_carlson_aux {f : ℂ → ℂ} {τ B C c : ℝ} (hc : c < π)
    (hf : DiffContOnCl ℂ f {z | 0 < z.re})
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B * Real.exp (τ * ‖z‖))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (c * |y|))
    (hzero : ∀ᶠ n : ℕ in atTop, f n = 0) (hz : 0 ≤ z.re) : f z = 0 := by
  -- Enlarge the constants, so that a single one serves on both axes and the type is nonnegative.
  set M := max B C
  have hM : 0 ≤ M := by
    have h0 := (norm_nonneg _).trans (him 0)
    rw [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact h0.trans (le_max_right _ _)
  have hbound (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ M * Real.exp (|τ| * w.re + c * |w.im|) := by
    refine TauCeti.PhragmenLindelof.norm_le_mul_exp_re_add_abs_im_of_norm_le_exp hf hB
      (fun x hx ↦ (hB x (by simpa using hx)).trans ?_) (fun y ↦ (him y).trans ?_) hw
    · rw [norm_real, Real.norm_of_nonneg hx.le]
      gcongr
      exacts [le_max_left _ _, le_abs_self τ]
    · gcongr
      exact le_max_right _ _
  -- Divide by `sin (π z)` to the right of all exceptional natural numbers.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzero
  set n₀ : ℤ := N + 1
  have hn₀ : (1 : ℝ) ≤ n₀ := by simp [n₀]
  have hpos : {w : ℂ | n₀ - 1 / 2 < w.re} ⊆ {w | 0 < w.re} := fun w (hw : _ < _) ↦
    show 0 < w.re by linarith
  obtain ⟨h, hh, hfh⟩ := exists_differentiableOn_eq_sin_pi_mul_smul
    (hf.differentiableOn.mono hpos) fun n hn ↦ by
      lift n to ℕ using by omega
      simpa using hN n (by omega)
  -- The quotient is exponentially small, hence zero.
  have hh0 : EqOn h 0 {w | n₀ + 1 / 2 < w.re} :=
    eqOn_zero_of_norm_le_mul_exp_sub (by linarith) (sub_pos.2 hc)
      (hh.mono fun w (hw : _ < _) ↦ show _ < w.re by linarith) fun w hw ↦
        norm_le_of_eq_sin_pi_mul_smul hM (abs_nonneg τ) hc.le hh hfh
          (fun w hw ↦ hbound w (hpos hw).le) hw
  -- Hence `f` vanishes far to the right, and so everywhere.
  have hf0 : EqOn f 0 {w | 0 < w.re} := by
    refine hf.differentiableOn.eqOn_of_frequently_ofReal_eq (differentiableOn_const 0)
      (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
      (t₀ := n₀ + 1) (show 0 < (((n₀ + 1 : ℝ) : ℂ)).re by rw [ofReal_re]; linarith) ?_
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [lt_mem_nhds (show (n₀ : ℝ) + 1 / 2 < n₀ + 1 by linarith)] with t ht
    rw [hfh t (show _ < _ by rw [ofReal_re]; linarith), hh0 (x := t) (by simpa using ht),
      Pi.zero_apply, smul_zero]
  exact (hf0.of_subset_closure hf.continuousOn continuousOn_const subset_closure subset_rfl)
    (by simpa using hz)

/-- **Carlson's theorem.** Let `f` be holomorphic on the open right half-plane, continuous on its
closure and of exponential type there, and suppose that `‖f (i y)‖ ≤ C exp (c |y|)` on the
imaginary axis for some `c < π`. If `f` vanishes at all large natural numbers, then `f` vanishes on
the closed right half-plane.

The function `z ↦ sin (π z)` satisfies all hypotheses except `c < π`: for it `c = π`. -/
theorem eq_zero_of_carlson {τ B C c : ℝ} (hc : c < π) (hf : DiffContOnCl ℂ f {z | 0 < z.re})
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B * Real.exp (τ * ‖z‖))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (c * |y|))
    (hzero : ∀ᶠ n : ℕ in atTop, f n = 0) (hz : 0 ≤ z.re) : f z = 0 := by
  -- It suffices to treat the scalar functions `φ ∘ f` for continuous linear functionals `φ`.
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ ↦ ?_
  refine eq_zero_of_carlson_aux (f := fun w ↦ φ (f w)) (τ := τ) (B := ‖φ‖ * B) (C := ‖φ‖ * C) hc
    (φ.differentiable.comp_diffContOnCl hf) (fun w hw ↦ ?_) (fun y ↦ ?_)
    (hzero.mono fun n hn ↦ by rw [hn, map_zero]) hz
  · rw [mul_assoc]
    exact φ.le_opNorm_of_le (hB w hw)
  · rw [mul_assoc]
    exact φ.le_opNorm_of_le (him y)

/-- The condition `c < π` in Carlson's theorem is sharp: `z ↦ sin (π z)` satisfies every other
hypothesis with `c = π`, vanishes at the natural numbers, and is not zero at `1 / 2`. -/
example : DiffContOnCl ℂ (fun z : ℂ ↦ sin (π * z)) {z | 0 < z.re} ∧
    (∀ z : ℂ, ‖sin (π * z)‖ ≤ 1 * Real.exp (π * ‖z‖)) ∧
    (∀ y : ℝ, ‖sin (π * (y * I))‖ ≤ 1 * Real.exp (π * |y|)) ∧
    (∀ n : ℕ, sin (π * n) = 0) ∧ sin (π * (1 / 2 : ℂ)) ≠ 0 := by
  have h (z : ℂ) : ‖sin (π * z)‖ ≤ 1 * Real.exp (π * |z.im|) := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using norm_sin_le_exp_abs_im (π * z)
  refine ⟨(by fun_prop : Differentiable ℂ fun z : ℂ ↦ sin (π * z)).diffContOnCl,
    fun z ↦ (h z).trans ?_, fun y ↦ by simpa using h (y * I), fun n ↦ ?_, ?_⟩
  · gcongr
    exact abs_im_le_norm z
  · rw [mul_comm, sin_nat_mul_pi]
  · rw [mul_one_div, sin_pi_div_two]
    exact one_ne_zero

end Complex
