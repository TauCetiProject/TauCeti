/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Taylor.DSlope

/-!
# Rapid decay of normalized Taylor coefficients in a logarithmic region

A holomorphic function with polylogarithmic growth just to the left of the line `Re z = 1`
has small normalized Taylor coefficients of its divided difference at `1`, when the degree
and center are chosen as in the Post–Widder method. The estimate supplies the analytic half
of a quantitative Laplace Tauberian argument: the normalization is the one for which the
coefficients of a Laplace transform are Gamma averages. The disc estimate comes from
`TauCeti.Complex.norm_scaled_taylorCoeff_dslope_le_exp`.

The target estimate is `New.norm_taylorCoeff_dslope_le_inv_pow` in lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
`grh/src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` at revision `72fead1`. We use a disc
extending `1 / √u` to the left of `1`, independent of the logarithmic exponent.
-/

open Filter Metric Asymptotics

namespace TauCeti

private theorem eventually_on_postWidder_disc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {A P : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ z : ℂ, 1 - 1 / l ^ A ≤ z.re → ‖z‖ ≤ Real.exp l →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ l ^ A) :
    ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, H ≤ u ^ (P + 1) →
      ∀ z ∈ closedBall (1 + (H : ℂ)) (H + 1 / √u),
        DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ √u := by
  have hlog : Tendsto (fun u : ℝ ↦ ↑(P + 2) * Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  have hsmall := IsLittleO.const_mul_left
    (isLittleO_log_rpow_rpow_atTop (A : ℝ) (by norm_num : 0 < (1 / 2 : ℝ)))
    ((↑(P + 2) : ℝ) ^ A)
  filter_upwards [hlog.eventually hF, hsmall.eventuallyLE,
    eventually_ge_atTop (4 : ℝ)] with u hF hu h₄ H hHu z hz
  have hl : 0 < Real.log u := Real.log_pos (by linarith)
  rw [Real.rpow_natCast, ← mul_pow, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hu
  let c : ℂ := 1 + (H : ℂ)
  let η : ℝ := 1 / √u
  have hu₀ : 0 < u := by linarith
  have hs : 0 < √u := Real.sqrt_pos.2 hu₀
  have hη₁ : η ≤ 1 := (div_le_iff₀ hs).2 (by simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ u))
  have hz' : ‖z - c‖ ≤ H + η := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre := Complex.re_le_norm (c - z)
  rw [norm_sub_rev] at hre
  have hleft : 1 - η ≤ z.re := by simp [c] at hre; linarith
  have hnorm : ‖z‖ ≤ u ^ (P + 2) := calc
    ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
    _ ≤ (H + η) + (1 + H) := by
      have hnonneg : 0 ≤ 1 + H := by linarith [norm_nonneg (z - c)]
      have hc : ‖c‖ = 1 + H := by
        simp only [c, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg hnonneg]
      rw [hc]
      gcongr
    _ ≤ u ^ (P + 2) := by
      have hp : 1 ≤ u ^ (P + 1) := one_le_pow₀ (by linarith : 1 ≤ u)
      rw [pow_succ]
      nlinarith
  have h := hF z (le_trans (by dsimp [η]; gcongr) hleft) (by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    exact hnorm)
  exact ⟨h.1, h.2.trans hu⟩

/-- For a complex Banach-valued holomorphic continuation with polylogarithmic growth,
the normalized Taylor coefficient of `dslope F 1` at `1 + H` has rapid decay as `u → ∞`.
Here the degree is `k = ⌊u ^ (P + 1)⌋₊` and the rate is `H = (k + 1) / u`;
the sign of the normalization is chosen for use with Laplace derivatives. -/
public theorem eventually_norm_normalized_iteratedDeriv_dslope_le_inv_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ z : ℂ, 1 - 1 / l ^ A ≤ z.re → ‖z‖ ≤ Real.exp l →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ l ^ A) (P B : ℕ) :
    ∀ᶠ u : ℝ in atTop,
      let k := ⌊u ^ (P + 1)⌋₊
      let H : ℝ := (k + 1 : ℝ) / u
      ‖((-(H : ℂ)) ^ k * H / k.factorial) • iteratedDeriv k (dslope F 1) (1 + (H : ℂ))‖ ≤
        (u ^ B)⁻¹ := by
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))
    (-(↑(2 * (P + 2 + B)) : ℝ))).const_mul_left 4
  filter_upwards [eventually_on_postWidder_disc (P := P) hF,
    Real.tendsto_sqrt_atTop.eventually hdecay.eventuallyLE,
    eventually_ge_atTop (2 : ℝ)] with u hdisc hexp hu
  dsimp only
  set k := ⌊u ^ (P + 1)⌋₊
  set H : ℝ := (k + 1 : ℝ) / u
  let η : ℝ := 1 / √u
  have hu₀ : 0 < u := by linarith
  have hη : 0 < η := by positivity
  have hup : u ≤ u ^ (P + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero P)
  have hH : 1 ≤ H := (one_le_div₀ hu₀).2 (hup.trans (Nat.lt_floor_add_one _).le)
  have hHu : H ≤ u ^ (P + 1) := by
    have hfloor : (k : ℝ) ≤ u ^ (P + 1) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hu₀]; nlinarith
  have hηH : η ≤ H := ((div_le_one (Real.sqrt_pos.2 hu₀)).2 (by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ u))).trans hH
  have hd : dist (1 : ℂ) (1 + (H : ℂ)) = H := by
    simp [dist_eq_norm, abs_of_nonneg (zero_le_one.trans hH)]
  have ha : (1 : ℂ) ∈ ball (1 + (H : ℂ)) (H + η) := by rw [mem_ball, hd]; linarith
  have hdiff : DifferentiableOn ℂ F (closedBall (1 + (H : ℂ)) (H + η)) :=
    fun z hz ↦ (hdisc H hHu z hz).1.differentiableWithinAt
  have hc := TauCeti.Complex.norm_scaled_taylorCoeff_dslope_le_exp ha
    (hdiff.diffContOnCl_ball (fun _ hz ↦ hz))
    (fun z hz ↦ (hdisc H hHu z (sphere_subset_closedBall hz)).2) k
  simp only [hd, add_sub_cancel_left] at hc
  have hs : u * η = √u := by rw [mul_one_div, Real.div_sqrt]
  have he : √u / 2 ≤ (k + 1 : ℝ) * (η / (H + η)) := by
    have hku : (k : ℝ) + 1 = H * u := (div_mul_cancel₀ _ hu₀.ne').symm
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < H + η), hku, mul_assoc, hs]
    nlinarith [mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr hηH)]
  rw [Real.rpow_neg (Real.sqrt_nonneg u), Real.rpow_natCast, pow_mul, Real.sq_sqrt hu₀.le,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hexp
  refine (le_of_eq ?_).trans (hc.trans ?_)
  · simp [pow_succ, norm_smul, norm_pow]
  calc
    _ = u * (2 * (H + η)) * Real.exp (-(k + 1) * (η / (H + η))) := by
      congr 1
      exact (div_eq_iff hη.ne').2 (by rw [← hs]; ring)
    _ ≤ (u ^ (P + 2) * 4) * Real.exp (-(1 / 2) * √u) := by
      gcongr 1
      · rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hηH hu₀.le, mul_le_mul_of_nonneg_left hHu hu₀.le]
      · rw [Real.exp_le_exp]; linarith
    _ ≤ (u ^ B)⁻¹ := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq ?_
      rw [pow_add u (P + 2) B, mul_inv_rev, mul_comm ((u ^ B)⁻¹)]
      exact mul_inv_cancel_left₀ (pow_ne_zero _ hu₀.ne') _

end TauCeti
