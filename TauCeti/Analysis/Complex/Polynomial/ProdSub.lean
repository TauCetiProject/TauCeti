/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Normed.Ring.Multiset

/-!
# The product of the linear factors over a multiset of points

For a multiset `s` of points of a normed field, the function `w ↦ ∏_{a ∈ s} (w - a)` is the
monic polynomial with root multiset `s`. This file records elementary estimates for it:

* `TauCeti.differentiable_prod_sub`: it is differentiable;
* `TauCeti.one_le_norm_prod_sub`: `1 ≤ |∏ (w - a)|` when every factor has norm at least one;
* `TauCeti.sq_norm_prod_sub_le_pow_mul_prod`: `|∏_{a ∈ N} (w - a)|²` is at most
  `(M + C) ^ card (N + F) ∏_{a ∈ N + F} |w - a|² / (|w - a|² + C)` when the points of `N` are at
  distance at most `√M` from `w` and those of `F` at distance at least one;
* `TauCeti.prod_sub_ne_zero_of_mem_ball`: it does not vanish on a ball avoiding `s`;
* `TauCeti.exp_add_log_norm_prod_sub_mul`, `TauCeti.exp_two_mul_add_log_norm_prod_sub_mul_sq`:
  absorbing the nonvanishing factor over `F` of `∏_{a ∈ N + F} (w - a)` into an exponential
  `exp (u + log |∏_{a ∈ F} (w - a)|)`;
* `TauCeti.norm_deriv_prod_sub_le`: **Cauchy's estimate**, for complex points within `R` of `z₀`,
  bounds its derivative at `z₀` by `(2 R) ^ card s / R`;
* `TauCeti.contDiffAt_log_norm_prod_sub`, `TauCeti.harmonicAt_log_norm_prod_sub`: over `ℂ`, off
  the points of `s`, `log |∏ (w - a)|` is smooth and harmonic;
* `TauCeti.exists_norm_iteratedFDeriv_sq_norm_prod_sub_le`: over `ℂ`, the derivatives of order at
  most `n` of `|∏ (w - a)|²` at a point `w` within `r` of every point of `s` are at most
  `Q ^ card s`, for a constant `Q` depending only on `n` and `r`.
-/

public section

noncomputable section

namespace TauCeti

open Metric
open scoped ContDiff InnerProductSpace Laplacian

section NormedField

variable {𝕜 : Type*}

/-- The polynomial `w ↦ ∏_{a ∈ s} (w - a)` is differentiable. -/
theorem differentiable_prod_sub [NontriviallyNormedField 𝕜] (s : Multiset 𝕜) :
    Differentiable 𝕜 fun w ↦ (s.map fun a ↦ w - a).prod :=
  funext (Polynomial.eval_multiset_prod_X_sub_C s) ▸ Polynomial.differentiable _

variable [NormedField 𝕜] {s : Multiset 𝕜} {z₀ w : 𝕜}

/-- `1 ≤ ‖∏_{a ∈ s} (w - a)‖` when every factor has norm at least one. -/
theorem one_le_norm_prod_sub (h : ∀ a ∈ s, 1 ≤ ‖w - a‖) : 1 ≤ ‖(s.map fun a ↦ w - a).prod‖ := by
  rw [Multiset.norm_prod, Multiset.map_map]
  exact Multiset.one_le_prod_map fun a ha ↦ h a ha

/-- Let `C > 0` and `M ≥ 1`. If the points of `N` are at distance at most `√M` from `w` and those of
`F` at distance at least one, then
`|∏_{a ∈ N} (w - a)|² ≤ (M + C) ^ card (N + F) ∏_{a ∈ N + F} |w - a|² / (|w - a|² + C)`. -/
theorem sq_norm_prod_sub_le_pow_mul_prod {N F : Multiset 𝕜} {C M : ℝ}
    (hC : 0 < C) (hM : 1 ≤ M) (hN : ∀ a ∈ N, ‖w - a‖ ^ 2 ≤ M) (hF : ∀ a ∈ F, 1 ≤ ‖w - a‖) :
    ‖(N.map fun a ↦ w - a).prod‖ ^ 2 ≤ (M + C) ^ Multiset.card (N + F) *
      ((N + F).map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod := by
  have hpos (a : 𝕜) : 0 < ‖w - a‖ ^ 2 + C := by positivity
  -- Near factors: `|w - a|² ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hNle := Multiset.prod_map_le_pow_mul_prod_map (s := N) (g := fun a ↦ ‖w - a‖ ^ 2)
    (c := M + C) (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ by positivity)
    fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a)]
      nlinarith [hN a ha, sq_nonneg ‖w - a‖]
  -- Far factors: `1 ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hFle := Multiset.prod_map_le_pow_mul_prod_map (s := F) (g := fun _ ↦ (1 : ℝ))
    (c := M + C) (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ zero_le_one)
    fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a), one_mul]
      have h1 : 1 ≤ ‖w - a‖ ^ 2 := one_le_pow₀ (hF a ha)
      nlinarith
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow] at hFle
  rw [Multiset.norm_prod, Multiset.map_map, ← Multiset.prod_map_pow]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.card_add, pow_add]
  have hq : 0 ≤ (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod :=
    Multiset.prod_map_nonneg fun a _ ↦ by positivity
  calc _ = (N.map fun a ↦ ‖w - a‖ ^ 2).prod := by simp
    _ ≤ (M + C) ^ Multiset.card N * (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod * 1 := by
        rw [mul_one]; exact hNle
    _ ≤ _ := by
        rw [mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left hFle (mul_nonneg (by positivity) hq)

/-- `∏_{a ∈ s} (w - a)` does not vanish at distance less than `ρ` from `z₀` when the points of `s`
are at distance at least `ρ` from `z₀`. -/
theorem prod_sub_ne_zero_of_mem_ball {ρ : ℝ} (hs : ∀ a ∈ s, ρ ≤ ‖z₀ - a‖) (hw : w ∈ ball z₀ ρ) :
    (s.map fun a ↦ w - a).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨a, ha, hwa⟩
  rw [sub_eq_zero] at hwa
  rw [mem_ball_iff_norm', hwa] at hw
  linarith [hs a ha]

/-- Absorbing the factor over `F` into an exponential:
`exp (u + log |∏_{a ∈ F} (w - a)|) |∏_{a ∈ N} (w - a)| = exp u |∏_{a ∈ N + F} (w - a)|` where
`∏_{a ∈ F} (w - a) ≠ 0`. -/
theorem exp_add_log_norm_prod_sub_mul {N F : Multiset 𝕜} {u : ℝ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Real.exp (u + Real.log ‖(F.map fun a ↦ w - a).prod‖) * ‖(N.map fun a ↦ w - a).prod‖ =
      Real.exp u * ‖((N + F).map fun a ↦ w - a).prod‖ := by
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 hw), Multiset.map_add, Multiset.prod_add,
    norm_mul]
  ring

/-- The squared form of `exp_add_log_norm_prod_sub_mul`:
`exp (2 (u + log |∏_{a ∈ F} (w - a)|)) |∏_{a ∈ N} (w - a)|² = exp (2 u) |∏_{a ∈ N + F} (w - a)|²`
where `∏_{a ∈ F} (w - a) ≠ 0`. -/
theorem exp_two_mul_add_log_norm_prod_sub_mul_sq {N F : Multiset 𝕜} {u : ℝ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Real.exp (2 * (u + Real.log ‖(F.map fun a ↦ w - a).prod‖)) *
        ‖(N.map fun a ↦ w - a).prod‖ ^ 2 =
      Real.exp (2 * u) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2 := by
  have hsq (v : ℝ) : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  rw [hsq, hsq, ← mul_pow, ← mul_pow, exp_add_log_norm_prod_sub_mul hw]

end NormedField

section Complex

variable {s : Multiset ℂ} {w : ℂ}

/-- **Cauchy's estimate for `∏ (w - a)`.** If every point of `s` is within `R` of `z₀`, the
derivative of `w ↦ ∏_{a ∈ s} (w - a)` at `z₀` is at most `(2 R) ^ card s / R`. -/
theorem norm_deriv_prod_sub_le {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hs : ∀ a ∈ s, ‖z₀ - a‖ ≤ R) :
    ‖deriv (fun w ↦ (s.map fun a ↦ w - a).prod) z₀‖ ≤ (2 * R) ^ Multiset.card s / R :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (differentiable_prod_sub s).diffContOnCl
    fun w hw ↦ s.norm_prod_map_le_pow_card (fun a ↦ w - a) fun a ha ↦ by
      have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
      rw [mem_sphere_iff_norm.1 hw] at this
      linarith [hs a ha]

/-- Off the points of `s`, `log |∏_{a ∈ s} (w - a)|` is smooth. -/
theorem contDiffAt_log_norm_prod_sub (hw : (s.map fun a ↦ w - a).prod ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log ‖(s.map fun a ↦ w - a).prod‖) w :=
  ((((differentiable_prod_sub s).contDiff (n := ∞)).restrict_scalars ℝ).contDiffAt.norm ℝ hw).log
    (norm_ne_zero_iff.2 hw)

/-- Off the points of `s`, `log |∏_{a ∈ s} (w - a)|` is harmonic. -/
theorem harmonicAt_log_norm_prod_sub (hw : (s.map fun a ↦ w - a).prod ≠ 0) :
    InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖(s.map fun a ↦ w - a).prod‖) w :=
  ((differentiable_prod_sub s).analyticAt w).harmonicAt_log_norm hw

/-- If the derivatives of order at most `n` of `v ↦ ‖v‖ ^ 2` on the closed disc of radius `r` about
the origin are at most `Q ≥ 1`, and every point of `s` is within `r` of `w`, then the derivatives of
order at most `n` of `w ↦ |∏_{a ∈ s} (w - a)|²` at `w` are at most `(2 ^ n Q) ^ card s`, by the
Leibniz rule applied to `|∏_{a ∈ s} (w - a)|² = ∏_{a ∈ s} ‖w - a‖ ^ 2`. -/
private theorem norm_iteratedFDeriv_sq_norm_prod_sub_le {n : ℕ} {r Q : ℝ} (hQ : 1 ≤ Q)
    (hb : ∀ i ≤ n, ∀ v ∈ closedBall (0 : ℂ) r,
      ‖iteratedFDeriv ℝ i (fun v : ℂ ↦ ‖v‖ ^ 2) v‖ ≤ Q)
    (s : Multiset ℂ) {w : ℂ} (hs : ∀ a ∈ s, ‖w - a‖ ≤ r) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w ↦ ‖(s.map fun a ↦ w - a).prod‖ ^ 2) w‖ ≤
      (2 ^ n * Q) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i _
    simp only [Multiset.map_zero, Multiset.prod_zero, norm_one, one_pow, Multiset.card_zero,
      pow_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [iteratedFDeriv_const_of_ne hi.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one
  | cons a s ih =>
    intro i hi
    have heq : (fun w ↦ ‖((a ::ₘ s).map fun a ↦ w - a).prod‖ ^ 2) =
        fun w ↦ ‖w - a‖ ^ 2 * ‖(s.map fun a ↦ w - a).prod‖ ^ 2 := by
      funext w
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow]
    rw [heq, Multiset.card_cons, pow_succ']
    have hfa : ContDiff ℝ i (fun w : ℂ ↦ ‖w - a‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have hfs : ContDiff ℝ i (fun w ↦ ‖(s.map fun a ↦ w - a).prod‖ ^ 2) :=
      ((((differentiable_prod_sub s).contDiff (n := ∞)).restrict_scalars ℝ).norm_sq ℝ).of_le
        (by simp)
    have hA (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j (fun w : ℂ ↦ ‖w - a‖ ^ 2) w‖ ≤ Q := by
      rw [iteratedFDeriv_comp_sub (f := fun v : ℂ ↦ ‖v‖ ^ 2)]
      exact hb j (hj.trans hi) _ (mem_closedBall_zero_iff.2 (hs a (Multiset.mem_cons_self a s)))
    have hB (j : ℕ) (hj : j ≤ i) :=
      ih (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)) j (hj.trans hi)
    have h := norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_univ (Set.mem_univ w)
      hfa.contDiffOn hfs.contDiffOn hA hB i le_rfl
    simp only [smul_eq_mul] at h
    refine h.trans ?_
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ (2 ^ n * Q) ^ Multiset.card s := by positivity
    calc (2 : ℝ) ^ i * Q * (2 ^ n * Q) ^ Multiset.card s ≤
          2 ^ n * Q * (2 ^ n * Q) ^ Multiset.card s := by gcongr
      _ = _ := by ring

/-- **Uniform bounds on the derivatives of `|∏ (w - a)|²`.** For an order `n` and a radius `r`
there is `Q ≥ 1` such that, for every multiset `s` of points within `r` of `w`, the derivatives of
order at most `n` of `w ↦ |∏_{a ∈ s} (w - a)|²` at `w` are at most `Q ^ card s`. -/
theorem exists_norm_iteratedFDeriv_sq_norm_prod_sub_le (n : ℕ) (r : ℝ) :
    ∃ Q, 1 ≤ Q ∧ ∀ (s : Multiset ℂ) (w : ℂ), (∀ a ∈ s, ‖w - a‖ ≤ r) → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (fun w ↦ ‖(s.map fun a ↦ w - a).prod‖ ^ 2) w‖ ≤
        Q ^ Multiset.card s := by
  have hsq : ContDiffOn ℝ n (fun v : ℂ ↦ ‖v‖ ^ 2) Set.univ := (contDiff_norm_sq ℝ).contDiffOn
  obtain ⟨Q₁, -, hQ₁⟩ := hsq.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (isCompact_closedBall (0 : ℂ) r) (Set.subset_univ _)
  exact ⟨2 ^ n * max 1 Q₁, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_max_left _ _), fun s w hs ↦ norm_iteratedFDeriv_sq_norm_prod_sub_le (le_max_left _ _)
      (fun j hj v hv ↦ (hQ₁ j hj v hv).trans (le_max_right _ _)) s hs⟩

end Complex

end TauCeti
