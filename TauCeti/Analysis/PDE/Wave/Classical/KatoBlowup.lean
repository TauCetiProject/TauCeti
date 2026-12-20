/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Kato's blow-up theorem for `∂ₜ²u - Δu = |u|^q`

On a finite-dimensional real inner product space `E` of dimension `d`, let `u : ℝ → E → ℝ` be a
jointly `C²` solution of `∂ₜ²u - Δu = |u|^q` for all `t > 0`, with `q > 1`, which vanishes
outside the cone `{‖x‖ ≤ R + t}` for `t ≥ 0`. If `∫ ∂ₜu(0, x) dx > 0` and `(d - 1)(q - 1) < 2`,
no such global solution exists. In one space dimension the condition holds for every `q > 1`.

## Main statements

* `TauCeti.not_forall_mul_rpow_le_of_linear_growth`: Kato's ordinary differential inequality. If
  `F' = P`, `P' = Q` and `F(t) ≥ δ (R + t)` with `δ > 0` on `[a, ∞)`, then
  `Q(t) ≥ C (R + t)^(-k) F(t)^q` cannot hold on all of `[a, ∞)` when `C > 0`, `q > 1` and
  `k < q + 1`.
* `TauCeti.not_forall_wave_eq_abs_rpow`: Kato's blow-up theorem in the range
  `(d - 1)(q - 1) < 2`, for any additive Haar measure on `E`.
* `TauCeti.not_forall_wave_eq_abs_rpow_of_finrank_eq_one`: in one space dimension every `q > 1`
  is allowed.

## The argument

Let `F(t) = ∫ u(t, x) dx` and `P(t) = ∫ ∂ₜu(t, x) dx`. On the fixed compact balls that contain
the supports, differentiation under the integral sign gives `F' = P` and
`P' = ∫ ∂ₜ²u = ∫ Δu + ∫ |u|^q = ∫ |u|^q`, since the integral of the Laplacian of a compactly
supported `C²` function vanishes. So `P` is nondecreasing, `P ≥ P(0) > 0` and `F` grows at least
linearly. Jensen's inequality on the closed ball of radius `R + t`, whose measure is
`(R + t)^d` times that of the unit ball, gives `P' ≥ C (R + t)^(-d(q - 1)) |F|^q`. The exponent
`k = d(q - 1)` is below `q + 1` exactly when `(d - 1)(q - 1) < 2`.

For the ordinary differential inequality, multiplying `P' ≥ C (R + T)^(-k) F^q` by `P = F'` on
`[a, T]` and integrating bounds `P(T)^2` below by a multiple of `(R + T)^(-k) F(T)^(q + 1)`
once `F(T)^(q + 1) ≥ 2 F(a)^(q + 1)`. With the linear growth of `F` this gives
`P F^(-1-e) ≥ c (R + t)^(j - 1)` with `e, j > 0`, so `F^(-e) + (e c / j) (R + t)^j` is
nonincreasing, which contradicts its growth to `∞`.

## Provenance

Adapted from `not_weighted_second_order_on_Ici`, `energy_lower_bound`,
`energy_lower_bound_of_double`, `velocity_lower_bound`, `weighted_power_velocity_lower_bound`,
`not_power_velocity_lower_bound`, `ball_volume_mass_bound`, `radius_mass_bound` and
`not_global_cauchy_solution` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Hyperbolic/NonlinearWave/SmallData/` (`Kato.lean`, `KatoEnergy.lean`,
`KatoVelocity.lean`, `KatoPower.lean`, `Holder.lean`, `Mass.lean`, `Growth.lean`,
`Inequality.lean`, `Nonexistence.lean`), Apache-2.0. PDEAtlas works on `ℝ^(n + 1)` with Lebesgue
measure and coordinate derivatives; here space is any finite-dimensional inner product space with
any additive Haar measure, the solution is a function of time and space, the radius `R` may have
any sign, and the ordinary differential inequality no longer assumes `P ≥ 0`, `k ≥ 0` or
`R + a > 0`.

## References

* T. Kato, *Blow-up of solutions of some nonlinear hyperbolic equations*, Comm. Pure Appl. Math.
  33 (1980), 501–505, the Theorem, p. 502, and Lemma 2, pp. 504–505.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §12.5.2, Theorem 2 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Function Module
open scoped Laplacian Topology ContDiff

/-! ### Kato's ordinary differential inequality -/

section ODE

/-- Multiplying `Q ≥ C (R + s)^(-k) F^q` by `P = F' ≥ 0` and integrating over `[a, t]`, with the
weight frozen at `t`. -/
private theorem sq_add_mul_le_sq {F P Q : ℝ → ℝ} {C R a k q t : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    (hk : 0 ≤ k) (hRa : 0 < R + a) (hat : a ≤ t) (hF : ∀ s ∈ Icc a t, HasDerivAt F (P s) s)
    (hP : ∀ s ∈ Icc a t, HasDerivAt P (Q s) s) (hpos : ∀ s ∈ Icc a t, 0 < F s)
    (hP₀ : ∀ s ∈ Icc a t, 0 ≤ P s)
    (hineq : ∀ s ∈ Icc a t, C * (R + s) ^ (-k) * F s ^ q ≤ Q s) :
    P a ^ 2 + 2 * C / (q + 1) * (R + t) ^ (-k) * (F t ^ (q + 1) - F a ^ (q + 1)) ≤ P t ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * C / (q + 1) * (R + t) ^ (-k) := ⟨_, rfl⟩
  rw [← hA]
  have hq1 : q + 1 ≠ 0 := by linarith
  have hE (s : ℝ) (hs : s ∈ Icc a t) : HasDerivAt (fun s ↦ P s ^ 2 - A * F s ^ (q + 1))
      (2 * P s * (Q s - C * (R + t) ^ (-k) * F s ^ q)) s := by
    have hd := ((hP s hs).pow 2).sub
      (((hF s hs).rpow_const (p := q + 1) (Or.inl (hpos s hs).ne')).const_mul A)
    convert hd using 1
    rw [add_sub_cancel_right, hA]
    field_simp
    ring
  have hmono : MonotoneOn (fun s ↦ P s ^ 2 - A * F s ^ (q + 1)) (Icc a t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a t)
      (fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs
      exact (hE s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs' := Ioo_subset_Icc_self hs
      rw [(hE s hs').deriv]
      have hw : (R + t) ^ (-k) ≤ (R + s) ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs.2]) (neg_nonpos.2 hk)
      have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
        (Real.rpow_nonneg (hpos s hs').le q)).trans (hineq s hs')
      exact mul_nonneg (mul_nonneg zero_le_two (hP₀ s hs')) (sub_nonneg.2 h)
  have h := hmono (left_mem_Icc.2 hat) (right_mem_Icc.2 hat) hat
  simp only at h
  linarith

/-- A lower bound `P F^(-1-e) ≥ c (R + t)^(j - 1)` with `e, j > 0` on a half-line is impossible:
`F^(-e) + (e c / j) (R + t)^j` would be nonincreasing and tend to `∞`. -/
private theorem not_forall_mul_rpow_le_mul_rpow {F P : ℝ → ℝ} {R a c e j : ℝ} (hc : 0 < c)
    (he : 0 < e) (hj : 0 < j) (hRa : 0 < R + a) (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t)
    (hpos : ∀ t, a ≤ t → 0 < F t) :
    ¬ ∀ t, a ≤ t → c * (R + t) ^ (j - 1) ≤ P t * F t ^ (-1 - e) := by
  intro hlower
  have hG (t : ℝ) (ht : a ≤ t) : HasDerivAt (fun s ↦ F s ^ (-e) + e * c / j * (R + s) ^ j)
      (e * (c * (R + t) ^ (j - 1) - P t * F t ^ (-1 - e))) t := by
    have hRt : 0 < R + t := by linarith
    have htime : HasDerivAt (fun s : ℝ ↦ (R + s) ^ j) (1 * j * (R + t) ^ (j - 1)) t :=
      ((hasDerivAt_id' t).const_add R).rpow_const (Or.inl hRt.ne')
    have h := ((hF t ht).rpow_const (p := -e) (Or.inl (hpos t ht).ne')).add
      (htime.const_mul (e * c / j))
    convert h using 1
    rw [show -e - 1 = -1 - e by ring]
    field_simp
    ring
  have hanti : AntitoneOn (fun s ↦ F s ^ (-e) + e * c / j * (R + s) ^ j) (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Ici] at ht
      exact (hG t ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hG t ht.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.2 (hlower t ht.le))
  have htend : Tendsto (fun t : ℝ ↦ e * c / j * (R + t) ^ j) atTop atTop :=
    ((tendsto_rpow_atTop hj).comp (tendsto_atTop_add_const_left atTop R tendsto_id)).const_mul_atTop
      (by positivity)
  obtain ⟨t, hta, htG⟩ := ((eventually_ge_atTop a).and
    (htend.eventually (eventually_gt_atTop (F a ^ (-e) + e * c / j * (R + a) ^ j)))).exists
  have hbound := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hta) hta
  have hnonneg := Real.rpow_nonneg (hpos t hta).le (-e)
  simp only at hbound htG
  linarith

/-- `(x ^ (b / 2)) ^ 2 = x ^ b` for `x ≥ 0`. -/
private theorem rpow_div_two_sq {x : ℝ} (hx : 0 ≤ x) (b : ℝ) : (x ^ (b / 2)) ^ 2 = x ^ b := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

/-- Kato's ordinary differential inequality, with `P ≥ 0`, `k ≥ 0` and `R + a > 0`. -/
private theorem not_forall_mul_rpow_le_of_nonneg {F P Q : ℝ → ℝ} {C R a k q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hk : 0 ≤ k) (hkq : k < q + 1) (hδ : 0 < δ) (hRa : 0 < R + a)
    (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t) (hP : ∀ t, a ≤ t → HasDerivAt P (Q t) t)
    (hP₀ : ∀ t, a ≤ t → 0 ≤ P t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ¬ ∀ t, a ≤ t → C * (R + t) ^ (-k) * F t ^ q ≤ Q t := by
  intro hineq
  have hpos (t : ℝ) (ht : a ≤ t) : 0 < F t := (mul_pos hδ (by linarith)).trans_le (hlin t ht)
  have hFtop : Tendsto F atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop a).mono hlin)
      ((tendsto_atTop_add_const_left atTop R tendsto_id).const_mul_atTop hδ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (by linarith : 0 < q + 1)).comp
    hFtop).eventually (eventually_ge_atTop (2 * F a ^ (q + 1))))
  obtain ⟨e, he, he'⟩ := exists_between
    (lt_min (by linarith : 0 < (q - 1) / 2) (by linarith : 0 < (q + 1 - k) / 2))
  have heq : e ≤ (q - 1) / 2 := he'.le.trans (min_le_left _ _)
  have hek : e < (q + 1 - k) / 2 := he'.trans_le (min_le_right _ _)
  have hA : 0 < C / (q + 1) := div_pos hC (by linarith)
  refine not_forall_mul_rpow_le_mul_rpow (F := F) (P := P) (R := R) (a := max a b)
    (c := √(C / (q + 1)) * δ ^ ((q - 1) / 2 - e)) (j := (q + 1 - k) / 2 - e) (by positivity) he
    (by linarith) (by linarith [le_max_left a b]) (fun t ht ↦ hF t ((le_max_left a b).trans ht))
    (fun t ht ↦ hpos t ((le_max_left a b).trans ht)) fun t ht ↦ ?_
  have hat : a ≤ t := (le_max_left a b).trans ht
  have hRt : 0 < R + t := by linarith
  have hFt := hpos t hat
  have hE := sq_add_mul_le_sq hC.le hq hk hRa hat (fun s hs ↦ hF s hs.1) (fun s hs ↦ hP s hs.1)
    (fun s hs ↦ hpos s hs.1) (fun s hs ↦ hP₀ s hs.1) (fun s hs ↦ hineq s hs.1)
  -- Once `F(t)^(q + 1) ≥ 2 F(a)^(q + 1)`, the energy bound controls all of `F(t)^(q + 1)`.
  have hsq : (√(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q + 1) / 2)) ^ 2 ≤ P t ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, rpow_div_two_sq hRt.le, rpow_div_two_sq hFt.le]
    have h2 : 2 * F a ^ (q + 1) ≤ F t ^ (q + 1) := hb t ((le_max_right a b).trans ht)
    have hw : 0 ≤ C / (q + 1) * (R + t) ^ (-k) := by positivity
    have h2C : 2 * C / (q + 1) = 2 * (C / (q + 1)) := by ring
    rw [h2C] at hE
    nlinarith [mul_nonneg hw (sub_nonneg.2 h2), sq_nonneg (P a)]
  have hv := (sq_le_sq₀ (by positivity) (hP₀ t hat)).1 hsq
  -- The linear growth of `F` converts part of the power of `F` into a power of `R + t`.
  have hz : 0 ≤ (q - 1) / 2 - e := sub_nonneg.2 heq
  have hpow : (δ * (R + t)) ^ ((q - 1) / 2 - e) ≤ F t ^ ((q - 1) / 2 - e) :=
    Real.rpow_le_rpow (by positivity) (hlin t hat) hz
  calc √(C / (q + 1)) * δ ^ ((q - 1) / 2 - e) * (R + t) ^ ((q + 1 - k) / 2 - e - 1)
      = √(C / (q + 1)) * (R + t) ^ (-k / 2) * (δ * (R + t)) ^ ((q - 1) / 2 - e) := by
        rw [Real.mul_rpow hδ.le hRt.le,
          show (q + 1 - k) / 2 - e - 1 = -k / 2 + ((q - 1) / 2 - e) by ring, Real.rpow_add hRt]
        ring
    _ ≤ √(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q - 1) / 2 - e) := by gcongr
    _ = √(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q + 1) / 2) * F t ^ (-1 - e) := by
        rw [mul_assoc (√(C / (q + 1)) * (R + t) ^ (-k / 2)), ← Real.rpow_add hFt]
        congr 2
        ring
    _ ≤ P t * F t ^ (-1 - e) := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hFt.le _)

/-- If `F' = P` on `[a, ∞)` and `F` grows at least linearly, then `P` is somewhere nonnegative on
`[a, ∞)`: otherwise `F` would be nonincreasing. -/
private theorem exists_le_and_nonneg {F P : ℝ → ℝ} {R a δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ∃ b, a ≤ b ∧ 0 ≤ P b := by
  by_contra! hneg
  have hanti : AntitoneOn F (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Ici] at ht
      exact (hF t ht.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hF t ht.le).deriv]
      exact (hneg t ht.le).le
  obtain ⟨t, ht⟩ : ∃ t, t = max a (F a / δ - R + 1) := ⟨_, rfl⟩
  have hat : a ≤ t := ht ▸ le_max_left _ _
  have h₁ : F a / δ - R + 1 ≤ t := ht ▸ le_max_right _ _
  have h₂ : δ * (F a / δ) = F a := by field_simp
  nlinarith [hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hat) hat, hlin t hat,
    mul_le_mul_of_nonneg_left h₁ hδ.le]

/-- **Kato's ordinary differential inequality.** Let `F' = P` and `P' = Q` on `[a, ∞)`, and let
`F` grow at least linearly, `F(t) ≥ δ (R + t)` with `δ > 0`. Then `Q(t) ≥ C (R + t)^(-k) F(t)^q`
cannot hold on all of `[a, ∞)` when `C > 0`, `q > 1` and `k < q + 1`. -/
theorem not_forall_mul_rpow_le_of_linear_growth {F P Q : ℝ → ℝ} {C R a k q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hkq : k < q + 1) (hδ : 0 < δ) (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t)
    (hP : ∀ t, a ≤ t → HasDerivAt P (Q t) t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ¬ ∀ t, a ≤ t → C * (R + t) ^ (-k) * F t ^ q ≤ Q t := by
  intro hineq
  -- Move `a` to the right so that `R + a ≥ 1`.
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = max a (1 - R) := ⟨_, rfl⟩
  have ha : a ≤ a₁ := ha₁ ▸ le_max_left _ _
  have hRa : 1 ≤ R + a₁ := by linarith [ha₁ ▸ le_max_right a (1 - R)]
  have hpos (t : ℝ) (ht : a₁ ≤ t) : 0 < F t :=
    (mul_pos hδ (by linarith)).trans_le (hlin t (ha.trans ht))
  have hQ (t : ℝ) (ht : a₁ ≤ t) : 0 ≤ Q t := (mul_nonneg (mul_nonneg hC.le
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (hpos t ht).le _)).trans
      (hineq t (ha.trans ht))
  have hPmono : MonotoneOn P (Ici a₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a₁)
      (fun t ht ↦ (hP t (ha.trans ht)).continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
      fun t ht ↦ ?_
    · rw [interior_Ici] at ht
      exact (hP t (ha.trans ht.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hP t (ha.trans ht.le)).deriv]
      exact hQ t ht.le
  obtain ⟨b, hb, hPb⟩ := exists_le_and_nonneg hδ (fun t ht ↦ hF t (ha.trans ht))
    fun t ht ↦ hlin t (ha.trans ht)
  have hP₀ (t : ℝ) (ht : b ≤ t) : 0 ≤ P t := hPb.trans (hPmono (mem_Ici.2 hb)
    (mem_Ici.2 (hb.trans ht)) ht)
  have hF' (t : ℝ) (ht : b ≤ t) := hF t (ha.trans (hb.trans ht))
  have hP' (t : ℝ) (ht : b ≤ t) := hP t (ha.trans (hb.trans ht))
  have hlin' (t : ℝ) (ht : b ≤ t) := hlin t (ha.trans (hb.trans ht))
  rcases le_or_gt 0 k with hk | hk
  · exact not_forall_mul_rpow_le_of_nonneg hC hq hk hkq hδ (by linarith) hF' hP' hP₀ hlin'
      fun t ht ↦ hineq t (ha.trans (hb.trans ht))
  -- For `k < 0` the weight is bounded below by its value at `b`.
  refine not_forall_mul_rpow_le_of_nonneg (k := 0) (C := C * (R + b) ^ (-k))
    (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)) hq le_rfl (by linarith) hδ (by linarith)
    hF' hP' hP₀ hlin' fun t ht ↦ ?_
  rw [neg_zero, Real.rpow_zero, mul_one]
  refine le_trans ?_ (hineq t (ha.trans (hb.trans ht)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hC.le)
    (Real.rpow_nonneg (hpos t (hb.trans ht)).le _)

/-- If `F' = P` and `P' = Q ≥ 0` at positive times, and `F`, `P` are continuous on every
`[0, T]`, then `F(t) ≥ F(0) + P(0) t` for `t ≥ 0`. -/
private theorem le_and_add_mul_le {F P Q : ℝ → ℝ} (hFc : ∀ T, ContinuousOn F (Icc 0 T))
    (hPc : ∀ T, ContinuousOn P (Icc 0 T)) (hF : ∀ t, 0 < t → HasDerivAt F (P t) t)
    (hP : ∀ t, 0 < t → HasDerivAt P (Q t) t) (hQ : ∀ t, 0 < t → 0 ≤ Q t) {t : ℝ} (ht : 0 ≤ t) :
    F 0 + P 0 * t ≤ F t := by
  have hP₀ (t : ℝ) (ht : 0 ≤ t) : P 0 ≤ P t := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hPc t) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    · rw [interior_Icc] at hs
      exact (hP s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hP s hs.1).deriv]
      exact hQ s hs.1
  have hG (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s ↦ F s - P 0 * s) (P s - P 0 * 1) s :=
    (hF s hs).sub ((hasDerivAt_id' s).const_mul _)
  have h := monotoneOn_of_deriv_nonneg (f := fun s ↦ F s - P 0 * s) (convex_Icc 0 t)
    ((hFc t).sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hG s hs.1).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hG s hs.1).deriv, mul_one, sub_nonneg]
      exact hP₀ s hs.1.le)
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [mul_zero, sub_zero] at h
  linarith

end ODE

/-! ### The mass of a solution with support in a forward cone -/

section Mass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : ℝ}

/-- The time slices of a jointly `Cⁿ` function of time and space are `Cⁿ`. -/
private theorem contDiff_slice {n : WithTop ℕ∞} {w : ℝ → E → ℝ} (hw : ContDiff ℝ n (uncurry w))
    (t : ℝ) : ContDiff ℝ n (w t) :=
  hw.comp (contDiff_const.prodMk contDiff_id)

/-- The time curves of a jointly `Cⁿ` function of time and space are `Cⁿ`. -/
private theorem contDiff_curve {n : WithTop ℕ∞} {w : ℝ → E → ℝ} (hw : ContDiff ℝ n (uncurry w))
    (x : E) : ContDiff ℝ n (fun s ↦ w s x) :=
  hw.comp (contDiff_id.prodMk contDiff_const)

/-- The time derivative of a `Cᵏ` function of time and space is `Cⁿ` when `n + 1 ≤ k`. -/
private theorem contDiff_uncurry_deriv {n k : WithTop ℕ∞} {w : ℝ → E → ℝ}
    (hw : ContDiff ℝ k (uncurry w)) (hn : n + 1 ≤ k) :
    ContDiff ℝ n (uncurry fun t x ↦ deriv (fun s ↦ w s x) t) := by
  have h := hw.differentiable (zero_lt_one.trans_le (le_add_self.trans hn)).ne'
  have heq : (uncurry fun t x ↦ deriv (fun s ↦ w s x) t) =
      fun p : ℝ × E ↦ fderiv ℝ (uncurry w) p (1, 0) :=
    funext fun p ↦ (hasDerivAt_parameterCurve_uncurry (h (p.1, p.2))).deriv
  rw [heq]
  exact (hw.fderiv_right hn).clm_apply contDiff_const

/-- If `w` vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0`, so does `∂ₜw`. -/
private theorem deriv_eq_zero_of_support {w : ℝ → E → ℝ} (hw : ContDiff ℝ 1 (uncurry w))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) :
    ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → deriv (fun s ↦ w s x) t = 0 := by
  intro t ht x hx
  have hzero : Ioo t (‖x‖ - R) ⊆ {s | deriv (fun s ↦ w s x) s = 0} := by
    intro s hst
    have h : (fun r ↦ w r x) =ᶠ[𝓝 s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hst.1 hst.2) fun r hr ↦
        hs r (ht.trans hr.1.le) x (by linarith [hr.2])
    change deriv (fun s ↦ w s x) s = 0
    rw [h.deriv_eq]
    exact deriv_const s 0
  have hc : Continuous fun s ↦ deriv (fun r ↦ w r x) s :=
    (contDiff_uncurry_deriv (n := 0) hw (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const)
  refine (isClosed_eq hc continuous_const).closure_subset_iff.2 hzero ?_
  rw [closure_Ioo (by linarith : t ≠ ‖x‖ - R)]
  exact left_mem_Icc.2 (by linarith)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The mass of a jointly `C¹` function with support in a forward cone has derivative the mass of
its time derivative at positive times. -/
private theorem hasDerivAt_integral_of_support {w : ℝ → E → ℝ} (hw : ContDiff ℝ 1 (uncurry w))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ ∫ x, w t x ∂μ) (∫ x, deriv (fun s ↦ w s x) t₀ ∂μ) t₀ := by
  have hsupp : ∀ t ∈ Ioo 0 (t₀ + 1), ∀ x ∉ closedBall (0 : E) (R + (t₀ + 1)), w t x = 0 :=
    fun t ht x hx ↦ hs t ht.1.le x ((by linarith [ht.2] : R + t < R + (t₀ + 1)).trans
      (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))
  exact hasDerivAt_integral_of_compact_support (Ioo_mem_nhds ht₀ (by linarith))
    (isCompact_closedBall _ _) (fun t _ ↦ (contDiff_slice hw t).continuous)
    (contDiff_uncurry_deriv (n := 0) hw (by simp)).continuous.continuousOn
    (fun t _ x ↦ ((contDiff_curve hw x).differentiable one_ne_zero t).hasDerivAt) hsupp

/-- The mass of a continuous function with support in a forward cone is continuous on `[0, T]`. -/
private theorem continuousOn_integral_of_support {w : ℝ → E → ℝ} (hw : Continuous (uncurry w))
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → w t x = 0) (T : ℝ) :
    ContinuousOn (fun t ↦ ∫ x, w t x ∂μ) (Icc 0 T) :=
  continuousOn_integral_of_compact_support (isCompact_closedBall (0 : E) (R + T))
    hw.continuousOn fun t x ht hx ↦ hs t ht.1 x
      ((by linarith [ht.2] : R + t ≤ R + T).trans_lt
        (not_le.1 (mt mem_closedBall_zero_iff.2 hx)))

/-- For a solution of `∂ₜ²u - Δu = |u|^q` with compact support at time `t`, the mass of `∂ₜ²u`
is the mass of `|u|^q`. -/
private theorem integral_abs_rpow_eq {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (uncurry u)) {q t : ℝ}
    (hq : 0 < q) (hs : ∀ x, R + t < ‖x‖ → u t x = 0)
    (hwave : ∀ x, deriv (deriv fun s ↦ u s x) t - Δ (u t) x = |u t x| ^ q) :
    ∫ x, |u t x| ^ q ∂μ = ∫ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t ∂μ := by
  have hc : HasCompactSupport (u t) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + t))
      fun x hx ↦ hs x (not_le.1 (mt mem_closedBall_zero_iff.2 hx))
  have hut := contDiff_slice hu t
  have hΔ : Integrable (Δ (u t)) μ :=
    hut.continuous_laplacian.integrable_of_hasCompactSupport hc.laplacian
  have hpow : Integrable (fun x ↦ |u t x| ^ q) μ :=
    (hut.continuous.abs.rpow_const fun _ ↦ Or.inr hq.le).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun y : ℝ ↦ |y| ^ q) (by simp [Real.zero_rpow hq.ne']))
  calc ∫ x, |u t x| ^ q ∂μ = ∫ x, (|u t x| ^ q + Δ (u t) x) ∂μ := by
        rw [integral_add hpow hΔ, integral_laplacian_eq_zero_of_hasCompactSupport hut hc, add_zero]
    _ = _ := integral_congr_ae (ae_of_all _ fun x ↦ (sub_eq_iff_eq_add.1 (hwave x)).symm)

/-- **Jensen's inequality on a ball.** For a continuous `f` vanishing outside the closed ball of
radius `r > 0` and `q ≥ 1`, `|∫ f|^q ≤ V^(q - 1) ∫ |f|^q`, with `V = r^d V₁` the measure of the
ball and `V₁` that of the unit ball. -/
private theorem mul_abs_integral_rpow_le {f : E → ℝ} {r q : ℝ} (hf : Continuous f) (hr : 0 < r)
    (hq : 1 ≤ q) (hs : ∀ x, r < ‖x‖ → f x = 0) :
    μ.real (closedBall 0 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) *
      |∫ x, f x ∂μ| ^ q ≤ ∫ x, |f x| ^ q ∂μ := by
  have hK : IsCompact (closedBall (0 : E) r) := isCompact_closedBall _ _
  have hμ0 : μ (closedBall (0 : E) r) ≠ 0 := (measure_closedBall_pos μ _ hr).ne'
  have hμ : μ (closedBall (0 : E) r) ≠ ⊤ := hK.measure_lt_top.ne
  have hV : 0 < μ.real (closedBall (0 : E) r) := ENNReal.toReal_pos hμ0 hμ
  have hq0 : 0 ≤ q := by linarith
  have hgc : Continuous fun y : ℝ ↦ y ^ q := continuous_id.rpow_const fun _ ↦ Or.inr hq0
  have hj := (convexOn_rpow hq).map_set_average_le (μ := μ) (t := closedBall (0 : E) r)
    (f := fun x ↦ |f x|) hgc.continuousOn isClosed_Ici hμ0 hμ
    (ae_of_all _ fun x ↦ abs_nonneg (f x)) (hf.abs.continuousOn.integrableOn_compact hK)
    ((hgc.comp hf.abs).continuousOn.integrableOn_compact hK)
  have hzero (x : E) (hx : x ∉ closedBall (0 : E) r) : f x = 0 :=
    hs x (not_le.1 (mt mem_closedBall_zero_iff.2 hx))
  simp only [setAverage_eq, smul_eq_mul] at hj
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hzero x hx, Real.zero_rpow (by linarith : q ≠ 0)]] at hj
  have hpow : μ.real (closedBall (0 : E) r) ^ (1 - q) =
      μ.real (closedBall 0 1) ^ (1 - q) * r ^ (-((finrank ℝ E : ℝ) * (q - 1))) := by
    rw [Measure.addHaar_real_closedBall' μ 0 hr.le,
      Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast r,
      ← Real.rpow_mul hr.le, mul_comm, show (finrank ℝ E : ℝ) * (1 - q) =
        -((finrank ℝ E : ℝ) * (q - 1)) by ring]
  have hI : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← hpow]
  calc μ.real (closedBall (0 : E) r) ^ (1 - q) * |∫ x, f x ∂μ| ^ q
      ≤ μ.real (closedBall (0 : E) r) ^ (1 - q) * (∫ x, |f x| ∂μ) ^ q := by
        gcongr
        exact abs_integral_le_integral_abs
    _ = μ.real (closedBall (0 : E) r) *
          ((μ.real (closedBall (0 : E) r))⁻¹ * ∫ x, |f x| ∂μ) ^ q := by
        rw [Real.mul_rpow (inv_nonneg.2 hV.le) hI, Real.inv_rpow hV.le, Real.rpow_sub hV,
          Real.rpow_one]
        ring
    _ ≤ μ.real (closedBall (0 : E) r) *
          ((μ.real (closedBall (0 : E) r))⁻¹ * ∫ x, |f x| ^ q ∂μ) :=
        mul_le_mul_of_nonneg_left hj hV.le
    _ = ∫ x, |f x| ^ q ∂μ := mul_inv_cancel_left₀ hV.ne' _

end Mass

/-! ### Kato's blow-up theorem -/

section Blowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Kato's blow-up theorem for a positive radius. -/
private theorem not_forall_wave_eq_abs_rpow_of_pos {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (uncurry u)) {q R : ℝ} (hR : 0 < R) (hq : 1 < q)
    (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) < 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, deriv (fun s ↦ u s x) 0 ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, deriv (deriv fun s ↦ u s x) t - Δ (u t) x = |u t x| ^ q := by
  intro hwave
  have hu₁ : ContDiff ℝ 1 (uncurry fun t x ↦ deriv (fun s ↦ u s x) t) :=
    contDiff_uncurry_deriv hu (by norm_num)
  have hs₁ := deriv_eq_zero_of_support (hu.of_le one_le_two) hs
  set F : ℝ → ℝ := fun t ↦ ∫ x, u t x ∂μ
  set P : ℝ → ℝ := fun t ↦ ∫ x, deriv (fun s ↦ u s x) t ∂μ
  set Q : ℝ → ℝ := fun t ↦ ∫ x, |u t x| ^ q ∂μ
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (P t) t :=
    hasDerivAt_integral_of_support (hu.of_le one_le_two) hs ht
  have hP (t : ℝ) (ht : 0 < t) : HasDerivAt P (Q t) t := by
    convert hasDerivAt_integral_of_support (μ := μ) hu₁ hs₁ ht using 1
    exact integral_abs_rpow_eq hu (by linarith) (hs t ht.le) (hwave t ht)
  have hFlin (t : ℝ) (ht : 0 ≤ t) : F 0 + P 0 * t ≤ F t :=
    le_and_add_mul_le (continuousOn_integral_of_support hu.continuous hs)
      (continuousOn_integral_of_support hu₁.continuous hs₁) hF hP
      (fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ht
  -- Kato's differential inequality on `[a, ∞)`.
  have hH : 0 < P 0 := hg
  obtain ⟨a, ha⟩ : ∃ a, a = max 1 (R + 2 * |F 0| / P 0) := ⟨_, rfl⟩
  have ha₀ : 0 < a := ha ▸ zero_lt_one.trans_le (le_max_left _ _)
  have hlin (t : ℝ) (ht : a ≤ t) : P 0 / 2 * (R + t) ≤ F t := by
    have hta : R + 2 * |F 0| / P 0 ≤ t := (ha ▸ le_max_right _ _).trans ht
    have h2 : P 0 * (2 * |F 0| / P 0) = 2 * |F 0| := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hta hH.le, neg_abs_le (F 0), hFlin t (by linarith)]
  have hC : 0 < μ.real (closedBall (0 : E) 1) ^ (1 - q) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne) _
  have hkq : (finrank ℝ E : ℝ) * (q - 1) < q + 1 := by
    have : ((finrank ℝ E : ℝ) - 1) * (q - 1) = (finrank ℝ E : ℝ) * (q - 1) - (q - 1) := by ring
    linarith
  refine not_forall_mul_rpow_le_of_linear_growth (F := F) (P := P) (Q := Q) (R := R) (a := a)
    hC hq hkq (half_pos hH) (fun t ht ↦ hF t (by linarith)) (fun t ht ↦ hP t (by linarith)) hlin
    fun t ht ↦ ?_
  have hFt : 0 < F t := (mul_pos (half_pos hH) (by linarith)).trans_le (hlin t ht)
  have h := mul_abs_integral_rpow_le (μ := μ) (contDiff_slice hu t).continuous
    (by linarith : 0 < R + t) hq.le (hs t (by linarith))
  rwa [abs_of_pos hFt] at h

/-- **Kato's blow-up theorem.** On a finite-dimensional real inner product space `E` of
dimension `d`, let `q > 1` with `(d - 1)(q - 1) < 2`. A jointly `C²` function `u : ℝ → E → ℝ`
that vanishes outside the forward cone `{‖x‖ ≤ R + t}` for `t ≥ 0` and has
`∫ ∂ₜu(0, x) dx > 0` does not solve `∂ₜ²u - Δu = |u|^q` at all positive times. The integral is
against any additive Haar measure on `E`. -/
theorem not_forall_wave_eq_abs_rpow {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (uncurry u)) {q R : ℝ}
    (hq : 1 < q) (hcrit : ((finrank ℝ E : ℝ) - 1) * (q - 1) < 2)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, deriv (fun s ↦ u s x) 0 ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, deriv (deriv fun s ↦ u s x) t - Δ (u t) x = |u t x| ^ q :=
  not_forall_wave_eq_abs_rpow_of_pos hu (lt_max_of_lt_right one_pos) hq hcrit
    (fun t ht x hx ↦ hs t ht x (by linarith [le_max_left R 1])) hg

/-- **Kato's blow-up theorem in one space dimension.** If `E` has dimension one and `q > 1`, a
jointly `C²` function `u : ℝ → E → ℝ` that vanishes outside the forward cone `{‖x‖ ≤ R + t}`
for `t ≥ 0` and has `∫ ∂ₜu(0, x) dx > 0` does not solve `∂ₜ²u - Δu = |u|^q` at all positive
times. -/
theorem not_forall_wave_eq_abs_rpow_of_finrank_eq_one (hE : finrank ℝ E = 1) {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (uncurry u)) {q R : ℝ} (hq : 1 < q)
    (hs : ∀ t, 0 ≤ t → ∀ x, R + t < ‖x‖ → u t x = 0)
    (hg : 0 < ∫ x, deriv (fun s ↦ u s x) 0 ∂μ) :
    ¬ ∀ t, 0 < t → ∀ x, deriv (deriv fun s ↦ u s x) t - Δ (u t) x = |u t x| ^ q :=
  not_forall_wave_eq_abs_rpow hu hq (by simp [hE]) hs hg

end Blowup

end TauCeti
