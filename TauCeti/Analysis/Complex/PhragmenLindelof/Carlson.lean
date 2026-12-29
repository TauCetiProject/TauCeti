/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Carlson's theorem

Let `f` be holomorphic on the open right half-plane, continuous on its closure and of exponential
type there. If `‖f (i y)‖ ≤ C exp (c |y|)` on the imaginary axis for some `c < π`, and `f` vanishes
at all large natural numbers, then `f` vanishes on the closed right half-plane. The function
`z ↦ sin (π z)` shows that the condition `c < π` cannot be weakened to `c ≤ π`.

Carlson's theorem extends an identity known at the natural numbers to a half-plane. It is used in
this way for Selberg's integral, whose dependence on a parameter `γ` is first found for `γ ∈ ℕ`.

## Main results

* `Complex.eq_zero_of_carlson`: **Carlson's theorem**.

## Proof

By `TauCeti.PhragmenLindelof.norm_le_mul_exp_re_add_abs_im_of_norm_le_exp`, `‖f z‖` is bounded by a
multiple of `exp (τ Re z + c |Im z|)`. Since `‖sin (π z)‖` is comparable to `exp (π |Im z|)` away
from the integers, the quotient `f z / sin (π z)` is bounded by a multiple of
`exp (τ Re z - (π - c) |Im z|)`. Near an integer this bound comes from the maximum modulus principle
on a rectangle. Hence the quotient vanishes on a half-plane by
`TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_re_sub_abs_im`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.8.1 and the remark on p. 110.
-/

public section

open Complex Filter Set
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {z : ℂ}

namespace Complex

/-! ### Division by `sin (π z)` -/

/-- A bound for the quotient by `sin (π z)` on the horizontal lines at height at least `1`, and on
the vertical lines halfway between integers. -/
private theorem norm_le_of_norm_sin_pi_mul_smul_le {v : E} {C t c : ℝ}
    (hz : 1 ≤ |z.im| ∨ ∃ n : ℤ, z.re = n + 1 / 2)
    (hv : ‖sin (π * z) • v‖ ≤ C * Real.exp (t + c * |z.im|)) :
    ‖v‖ ≤ 4 * C * Real.exp (t - (π - c) * |z.im|) := by
  have him : |(π * z).im| = π * |z.im| := by rw [im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]
  have hsin : Real.exp (π * |z.im|) / 4 ≤ ‖sin (π * z)‖ := by
    rw [← him]
    rcases hz with hz | ⟨n, hn⟩
    · refine exp_abs_im_div_four_le_norm_sin ?_
      rw [him]
      nlinarith [Real.two_le_pi, Real.log_le_sub_one_of_pos two_pos]
    · have hcos : Real.cos (π * z).re = 0 := by
        rw [re_ofReal_mul, hn]
        exact Real.cos_eq_zero_iff.2 ⟨n, by ring⟩
      have hsin : |Real.sin (π * z).re| = 1 := by
        rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, hcos]
        simp
      have h := abs_sin_re_mul_exp_abs_im_div_two_le_norm_sin (π * z)
      rw [hsin, one_mul] at h
      linarith [Real.exp_pos |(π * z).im|]
  have hexp : Real.exp (t + c * |z.im|) =
      Real.exp (π * |z.im|) * Real.exp (t - (π - c) * |z.im|) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_smul] at hv
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (π * |z.im|))
  calc Real.exp (π * |z.im|) * ‖v‖ = 4 * (Real.exp (π * |z.im|) / 4 * ‖v‖) := by ring
    _ ≤ 4 * (‖sin (π * z)‖ * ‖v‖) := by gcongr
    _ ≤ 4 * (C * Real.exp (t + c * |z.im|)) := by gcongr
    _ = Real.exp (π * |z.im|) * (4 * C * Real.exp (t - (π - c) * |z.im|)) := by
        rw [hexp]
        ring

/-- **The quotient by `sin (π z)`.** Let `h` be holomorphic with `f z = sin (π z) • h z` on the
half-plane `n₀ - 1 / 2 < Re z`, for an integer `n₀`. If `‖f z‖ ≤ C exp (τ Re z + c |Im z|)` there,
with `0 ≤ τ` and `c ≤ π`, then `‖h z‖` is at most a constant multiple of
`exp (τ Re z - (π - c) |Im z|)` for `n₀ + 1 / 2 < Re z`. -/
private theorem norm_le_of_eq_sin_pi_mul_smul {h : ℂ → E} {C τ c : ℝ} {n₀ : ℤ} (hτ : 0 ≤ τ)
    (hc : c ≤ π) (hh : DifferentiableOn ℂ h {z | n₀ - 1 / 2 < z.re})
    (hfh : ∀ z ∈ {z : ℂ | n₀ - 1 / 2 < z.re}, f z = sin (π * z) • h z)
    (hf : ∀ z ∈ {z : ℂ | n₀ - 1 / 2 < z.re}, ‖f z‖ ≤ C * Real.exp (τ * z.re + c * |z.im|))
    (hz : n₀ + 1 / 2 < z.re) :
    ‖h z‖ ≤ 4 * C * Real.exp (τ + (π - c)) * Real.exp (τ * z.re - (π - c) * |z.im|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hf z (by rw [mem_ofPred_eq]; linarith))) (Real.exp_pos _)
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
    rw [mem_ofPred_eq]
    linarith [hw.1.1, hm0]
  have hzR : z ∈ closure R := by
    rw [hcl, mem_reProdIm]
    exact ⟨⟨hm1, hm2.le⟩, abs_le.1 him.le⟩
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
  have hint (a : ℂ) (ha : a ∈ {z : ℂ | n₀ - 1 / 2 < z.re}) (hsin : sin (π * a) = 0) :
      ∃ k : ℤ, n₀ ≤ k ∧ a = k := by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
    obtain rfl : a = k := by
      rw [mul_comm] at hk
      exact mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) hk
    rw [mem_ofPred_eq, intCast_re] at ha
    have hk' : (n₀ : ℝ) < (k + 1 : ℤ) := by push_cast; linarith
    exact ⟨k, Int.lt_add_one_iff.1 (Int.cast_lt.1 hk'), rfl⟩
  have hfzero (a : ℂ) (ha : a ∈ {z : ℂ | n₀ - 1 / 2 < z.re}) (hsin : sin (π * a) = 0) :
      f a = 0 := by
    obtain ⟨k, hk, rfl⟩ := hint a ha hsin
    exact hzero k hk
  have hderiv (a : ℂ) (ha : a ∈ {z : ℂ | n₀ - 1 / 2 < z.re}) (hsin : sin (π * a) = 0) :
      deriv (fun w ↦ sin (π * w)) a ≠ 0 := by
    obtain ⟨k, -, rfl⟩ := hint a ha hsin
    rw [deriv_sin_pi_mul_intCast]
    exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  refine ⟨_, fun a ha ↦ (TauCeti.differentiableAt_ite_deriv_div (f := f)
    (g := fun w ↦ sin (π * w)) (hf.analyticAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds ha)) (by fun_prop) (hderiv a ha)
      (hfzero a ha)).differentiableWithinAt, fun a ha ↦ ?_⟩
  · by_cases hsin : sin (π * a) = 0
    · rw [hfzero a ha hsin, hsin, zero_smul]
    · rw [ite_eq_right hsin, smul_eq_mul, mul_div_cancel₀ _ hsin]

private theorem eq_zero_of_carlson_aux {f : ℂ → ℂ} {τ B C c : ℝ} (hc : c < π)
    (hf : DiffContOnCl ℂ f {z | 0 < z.re})
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B * Real.exp (τ * ‖z‖))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (c * |y|))
    (hzero : ∀ᶠ n : ℕ in atTop, f n = 0) (hz : 0 ≤ z.re) : f z = 0 := by
  -- Enlarge the constants, so that a single one serves on both axes and the type is nonnegative.
  set M := max B C
  have hM : 0 ≤ M := by
    have h0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (him 0)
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
  have hpos : {w : ℂ | n₀ - 1 / 2 < w.re} ⊆ {w | 0 < w.re} :=
    ofPred_subset_ofPred.2 fun w hw ↦ by linarith
  obtain ⟨h, hh, hfh⟩ := exists_differentiableOn_eq_sin_pi_mul_smul
    (hf.differentiableOn.mono hpos) fun n hn ↦ by
      lift n to ℕ using by omega
      simpa using hN n (by omega)
  -- The quotient is exponentially small, hence zero.
  have hh0 : EqOn h 0 {w | n₀ + 1 / 2 < w.re} :=
    TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_re_sub_abs_im (sub_pos.2 hc)
      (hh.mono (ofPred_subset_ofPred.2 fun w hw ↦ by linarith)) fun w hw ↦
        norm_le_of_eq_sin_pi_mul_smul (abs_nonneg τ) hc.le hh hfh
          (fun w hw ↦ hbound w (hpos hw).le) hw
  -- Hence `f` vanishes far to the right, and so everywhere.
  have hf0 : EqOn f 0 {w | 0 < w.re} := by
    refine hf.differentiableOn.eqOn_of_frequently_ofReal_eq (differentiableOn_const 0)
      (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
      (t₀ := n₀ + 1) (by rw [mem_ofPred_eq, ofReal_re]; linarith) ?_
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [lt_mem_nhds (by linarith : (n₀ : ℝ) + 1 / 2 < n₀ + 1)] with t ht
    have hht : h t = 0 := hh0 (by rwa [mem_ofPred_eq, ofReal_re])
    rw [hfh t (by rw [mem_ofPred_eq, ofReal_re]; linarith), hht, smul_zero, Pi.zero_apply]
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
