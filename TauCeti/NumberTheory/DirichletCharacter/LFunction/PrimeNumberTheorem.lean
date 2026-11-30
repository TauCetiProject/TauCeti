/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Tail
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.PrimeNumberTransfer
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Remainder
import TauCeti.NumberTheory.LSeries.SmoothedSum.ZeroFreeRegion

/-!
# The prime number theorem for a fixed Dirichlet character

The sum of `χ(n) Λ(n)` up to `x` has main term `x` for the principal character and `0`
otherwise. The pole-cleared logarithmic derivative supplies Ingham's transfer theorem with a
width proportional to `1 / (log (|Im s| + 3))^25`; this yields an error of size
`x exp (-c (log x)^(1/26))`, and in particular saves every fixed power of `log x`.

For a nonprincipal character, dividing the first Riesz remainder identity by `x` shows that the
logarithmic sum `∑_{1 ≤ n ≤ x} χ(n) Λ(n) / n` converges to `-(L′/L)(1, χ)` as `x → ∞`.

The logarithmic-derivative input is the fixed-character region of
`grh/src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` of lsernau/grh-lean at `72fead1`.
The transfer follows the classical zero-free-region route (Ingham, *The Distribution of Prime
Numbers*, Chapter II), as used for `ζ` in
`Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt Topology

namespace DirichletCharacter

open Classical in
/-- The prime number theorem for a fixed Dirichlet character, with an error of size
`x exp (-c (log x)^(1/26))`. No uniformity in the modulus or character is asserted. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : ℝ, 3 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)) - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * x * Real.exp (-c * Real.log x ^ (1 / 26 : ℝ)) := by
  classical
  obtain ⟨a, ha, B, hreg⟩ := χ.exists_entireLFunction_ne_zero_and_norm_logDeriv_le_log_pow
  let η : ℝ → ℝ := fun t ↦ a / Real.log t ^ 25
  have hlog {t : ℝ} (ht : t ∈ Ici (3 : ℝ)) : 0 < Real.log t :=
    Real.log_pos (by linarith [mem_Ici.1 ht])
  have hηc : ContinuousOn η (Ici 3) := continuousOn_const.div
    ((Real.continuousOn_log.mono fun t ht ↦ mem_compl_singleton_iff.2
      (by linarith [mem_Ici.1 ht] : 0 < t).ne').pow 25) fun _ ht ↦ pow_ne_zero _ (hlog ht).ne'
  have hηa : AntitoneOn η (Ici 3) := fun s hs t _ hst ↦
    div_le_div_of_nonneg_left ha.le (pow_pos (hlog hs) _) (pow_le_pow_left₀ (hlog hs).le
      (Real.log_le_log (by linarith [mem_Ici.1 hs]) hst) _)
  have hηlow (t : ℝ) (ht : 3 ≤ t) : a * Real.log t ^ (-(25 : ℝ)) ≤ η t := by
    simp only [η, Real.rpow_neg (hlog ht).le, Real.rpow_ofNat, div_eq_mul_inv, le_refl]
  have hcoeff (n : ℕ) (hn : 1 ≤ n) : ‖χ n * (Λ n : ℂ)‖ ≤ 1 * Real.log (n + 1) := by
    rw [one_mul]
    exact (χ.norm_mul_vonMangoldt_le n).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn) (by linarith)))
  obtain ⟨c, hc, C, hC⟩ := TauCeti.LSeries.norm_sum_sub_mul_le_of_zeroFreeRegion
    hηc hηa ha hηlow hcoeff (U := {s | χ.entireLFunction s ≠ 0}) (fun s hs ↦ (hreg s hs).1)
    (G := fun s ↦ -logDeriv χ.entireLFunction s)
    (fun s hs ↦ ((χ.analyticAt_entireLFunction s).logDeriv hs).fun_neg.differentiableAt
      |>.differentiableWithinAt)
    (r := if χ = 1 then 1 else 0)
    (fun s hs ↦ by rw [(χ.LSeriesHasSum_twist_vonMangoldt hs).LSeries_eq]; ring)
    (C₀ := B) (B' := 25) (fun s hs ↦ by simpa only [norm_neg, Real.rpow_ofNat] using (hreg s hs).2)
  refine ⟨c * a ^ (1 / 26 : ℝ), by positivity, max C 1, by positivity, fun x hx ↦ ?_⟩
  have hω := TauCeti.le_inghamExponent_of_mul_log_rpow_le ha.le
    (by norm_num : (0 : ℝ) ≤ 25) hηlow (by linarith : 1 ≤ x)
  have hexponent : (1 : ℝ) / (1 + 25) = 1 / 26 := by norm_num
  rw [hexponent] at hω
  have he : Real.exp (-c * TauCeti.inghamExponent η x) ≤
      Real.exp (-(c * a ^ (1 / 26 : ℝ)) * Real.log x ^ (1 / 26 : ℝ)) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hω hc.le
  have hmain : (if χ = 1 then (1 : ℂ) else 0) * x = (if χ = 1 then (x : ℂ) else 0) := by
    split <;> simp
  rw [← hmain]
  exact (hC x hx).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    he (Real.exp_nonneg _) (by positivity))

open Classical in
/-- For each fixed Dirichlet character the twisted von Mangoldt summatory error saves
any prescribed power of the logarithm. -/
theorem exists_norm_sum_mul_vonMangoldt_sub_le_div_log_pow {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 3 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (Λ n : ℂ)) - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * x / Real.log x ^ k := by
  obtain ⟨c, hc, C, hC₀, hC⟩ := χ.exists_norm_sum_mul_vonMangoldt_sub_le
  obtain ⟨D, -, hD⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (σ := 26 * (k : ℝ)) (by positivity) hc
  have hD₀ : 0 < D := (Real.exp_pos (-c)).trans_le (by simpa using hD 1 zero_le_one)
  refine ⟨C * D, mul_pos hC₀ hD₀, fun x hx ↦ (hC x hx).trans ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : (Real.log x ^ (1 / 26 : ℝ)) ^ (26 * (k : ℝ)) = Real.log x ^ k := by
    rw [← Real.rpow_mul hlog.le, show (1 / 26 : ℝ) * (26 * (k : ℝ)) = k by ring,
      Real.rpow_natCast]
  have hb := hD (Real.log x ^ (1 / 26 : ℝ)) (by positivity)
  rw [hpow, ← neg_mul] at hb
  rw [le_div_iff₀ (pow_pos hlog _)]
  calc
    _ = C * x * (Real.log x ^ k * Real.exp (-c * Real.log x ^ (1 / 26 : ℝ))) := by ac_rfl
    _ ≤ C * x * D := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- For a nonprincipal Dirichlet character `χ` of positive level, the logarithmic twisted von
Mangoldt sum `∑_{1 ≤ n ≤ x} χ(n) Λ(n) / n` converges to `-(L′/L)(1, χ)` as `x → ∞`. -/
theorem tendsto_sum_mul_vonMangoldt_div {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n) atTop
      (𝓝 (-logDeriv χ.LFunction 1)) := by
  obtain ⟨C, _, hC⟩ := χ.exists_norm_sum_mul_vonMangoldt_sub_le_div_log_pow 2
  simp only [hχ, ↓reduceIte, sub_zero] at hC
  let c : ℕ → ℂ := fun n ↦ χ n * (Λ n : ℂ)
  let S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n
  have hsmall : IntegrableOn (fun t : ℝ ↦ S t / (t : ℂ) ^ 2) (Ioc 1 3) := by
    have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ 2) (Icc (1 : ℝ) 3) :=
      (continuous_ofReal.continuousOn.inv₀ fun t (ht : t ∈ Icc (1 : ℝ) 3) ↦
        ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne').pow 2
    have hmul := (integrableOn_mul_sum_Icc (m := 1) c zero_le_one hc.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [S, div_eq_inv_mul, inv_pow]
  have hlarge : IntegrableOn (fun t : ℝ ↦ S t / (t : ℂ) ^ 2) (Ioi 3) := by
    have hSmeas : AEStronglyMeasurable S (volume.restrict (Ioi 3)) :=
      ((measurable_of_countable (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, c n)).comp
        Nat.measurable_floor).aestronglyMeasurable
    have hbound := TauCeti.integrableOn_Ioi_inv_sq_smul_of_log_rpow (x := 3) (b := 1) (C := C)
      (by norm_num) zero_lt_one hSmeas fun t ht ↦ ?_
    · refine hbound.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul, mul_comm]
    · have hexp : (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (Real.log_pos (by linarith [mem_Ioi.1 ht])).le, Real.rpow_natCast,
        ← div_eq_mul_inv]
      exact hC t (mem_Ioi.1 ht).le
  have hint : IntegrableOn (fun t : ℝ ↦ S t / (t : ℂ) ^ 2) (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 3)]
    exact hsmall.union hlarge
  have hSdiv : Tendsto (fun x : ℝ ↦ S x / (x : ℂ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop
        ((tendsto_pow_atTop (two_ne_zero)).comp Real.tendsto_log_atTop))
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx₀ : 0 < x := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx₀.le, div_le_iff₀ hx₀]
    exact (hC x hx).trans_eq (by dsimp; ring)
  have htail : Tendsto (fun x : ℝ ↦ ∫ t in Ioi x, S t / (t : ℂ) ^ 2) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun t : ℝ ↦ S t / (t : ℂ) ^ 2) tendsto_id
  have hlim := (hSdiv.sub htail).sub_const (logDeriv χ.LFunction 1)
  simp only [sub_self, zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hriesz : TauCeti.rieszSum c x =
      (x : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n / n) - S x := by
    simp only [TauCeti.rieszSum_def, S, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_div_left_comm]
  have htr := χ.rieszSum_add_mul_logDeriv_eq_neg_mul_integral hχ hint hx
  rw [hriesz] at htr
  rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  dsimp only [c, S] at htr ⊢
  field_simp [hx₀]
  linear_combination -htr

end DirichletCharacter
