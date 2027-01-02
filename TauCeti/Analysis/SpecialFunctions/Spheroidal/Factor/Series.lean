/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Data.Nat.Choose.Cast

/-!
# The power series solutions of the spheroidal factor equation

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

Its solutions analytic at `0` are the power series `∑ g_k z ^ k` with
`(k + 1) (k + 2) g_{k+2} = ((m + k) (m + k + 1) - γ² - λ) g_k + γ² g_{k-2}`. This file defines the
even solution with `g₀ = 1`, `g₁ = 0` (parity `j = 0`) and the odd one with `g₀ = 0`, `g₁ = 1`
(parity `j = 1`). For `j ≥ 2` all the coefficients are zero, and the results below hold trivially.

The coefficients grow at most polynomially: for a natural number `K ≥ m` with
`‖λ‖ + 2 ‖γ²‖ ≤ K` one has `‖g_k‖ ≤ choose (k + K) K`. This bound is uniform on bounded sets of
parameters, so the series converges on the unit disc and is analytic there jointly in
`(λ, γ², z)`.

## Main definitions

* `TauCeti.factorCoeff`: the coefficients `g_k`.
* `TauCeti.factorSeries`: the sum of the power series.

## Main results

* `TauCeti.factorCoeff_add_two`: the recurrence, for every `k`.
* `TauCeti.norm_factorCoeff_le`: the bound of the coefficients.
* `TauCeti.hasFPowerSeriesOnBall_factorSeries`: the power series converges on the unit disc.
* `TauCeti.analyticOnNhd_factorSeries`: joint analyticity in `(λ, γ², z)`.
* `TauCeti.factorSeries_ode`: the factor equation on the unit disc.
* `TauCeti.factorSeries_neg`: the series of parity `j` is even for `j = 0` and odd for `j = 1`.
* `TauCeti.factorSeries_spec`: convergence, joint analyticity, the equation and the initial values
  together.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.3, (30.3.6), and
  §30.4, (30.4.5).
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF) (private),
  `DLMF/Spheroidal/Existence.lean`, `DLMF/Spheroidal/Spectrum/` and
  `DLMF/Spheroidal/Angular/FirstKind.lean` guided the work on the spectrum and the case
  `γ² = 0`. No proofs were ported.
-/

public section

open Metric Set

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficients `g_k` of the power series solution `∑ g_k z ^ k` of the spheroidal factor
equation `(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`, with `lam = λ` and
`c2 = γ²`:
`(k + 1) (k + 2) g_{k+2} = ((m + k) (m + k + 1) - γ² - λ) g_k + γ² g_{k-2}`, with `g_{-2} = 0` and
`g_{-1} = 0`. The initial values are `g₀ = 1`, `g₁ = 0` for `j = 0`, the even solution, and
`g₀ = 0`, `g₁ = 1` for `j = 1`, the odd one. For `j ≥ 2` all coefficients are `0`. -/
noncomputable def factorCoeff (m : ℕ) (lam c2 : ℂ) (j : ℕ) : ℕ → ℂ
  | 0 => if j = 0 then 1 else 0
  | 1 => if j = 1 then 1 else 0
  | 2 => ((m : ℂ) * ((m : ℂ) + 1) - c2 - lam) * factorCoeff m lam c2 j 0 / 2
  | 3 => (((m : ℂ) + 1) * ((m : ℂ) + 2) - c2 - lam) * factorCoeff m lam c2 j 1 / 6
  | k + 4 => ((((m : ℂ) + k + 2) * ((m : ℂ) + k + 3) - c2 - lam) * factorCoeff m lam c2 j (k + 2) +
      c2 * factorCoeff m lam c2 j k) / (((k : ℂ) + 3) * ((k : ℂ) + 4))

variable (m : ℕ) (lam c2 : ℂ) (j : ℕ)

/-- The coefficient of index `0` is `1` for the even solution and `0` otherwise. -/
@[simp]
theorem factorCoeff_zero : factorCoeff m lam c2 j 0 = if j = 0 then 1 else 0 := by
  rw [factorCoeff]

/-- The coefficient of index `1` is `1` for the odd solution and `0` otherwise. -/
@[simp]
theorem factorCoeff_one : factorCoeff m lam c2 j 1 = if j = 1 then 1 else 0 := by
  rw [factorCoeff]

/-- **The recurrence of the coefficients**, with the term `γ² g_{k-2}` absent for `k < 2`. -/
theorem factorCoeff_add_two (k : ℕ) :
    ((k : ℂ) + 1) * (k + 2) * factorCoeff m lam c2 j (k + 2) =
      (((m : ℂ) + k) * (m + k + 1) - c2 - lam) * factorCoeff m lam c2 j k +
        if 2 ≤ k then c2 * factorCoeff m lam c2 j (k - 2) else 0 := by
  match k with
  | 0 =>
    rw [factorCoeff.eq_3, ite_eq_right (by lia)]
    push_cast
    ring
  | 1 =>
    rw [factorCoeff.eq_4, ite_eq_right (by lia)]
    push_cast
    ring
  | k + 2 =>
    have h3 : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (k + 2).succ_ne_zero
    have h4 : (k : ℂ) + 4 ≠ 0 := by exact_mod_cast (k + 3).succ_ne_zero
    rw [factorCoeff, ite_eq_left (by lia), Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The even solution (`j = 0`) has `g₂ = (m (m + 1) - γ² - λ) / 2`. -/
theorem factorCoeff_two :
    factorCoeff m lam c2 0 2 = ((m : ℂ) * (m + 1) - c2 - lam) / 2 := by
  simp [factorCoeff]

/-- The odd solution (`j = 1`) has `g₃ = ((m + 1) (m + 2) - γ² - λ) / 6`. -/
theorem factorCoeff_three :
    factorCoeff m lam c2 1 3 = (((m : ℂ) + 1) * (m + 2) - c2 - lam) / 6 := by
  simp [factorCoeff]

variable {m lam c2 j} in
/-- The coefficients of the wrong parity vanish. -/
theorem factorCoeff_eq_zero_of_odd_add {k : ℕ} (hk : Odd (k + j)) :
    factorCoeff m lam c2 j k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [factorCoeff_zero, ite_eq_right (by rintro rfl; simp at hk)]
    | 1 => rw [factorCoeff_one, ite_eq_right (by rintro rfl; exact absurd hk (by decide))]
    | k + 2 =>
      have h := factorCoeff_add_two m lam c2 j k
      have hk' : Odd (k + j) := by grind
      rw [ih k (by lia) hk', mul_zero, zero_add, ite_eq_right_iff.2 fun h2 ↦ ?_] at h
      · refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero ?_ ?_)
        · exact_mod_cast k.succ_ne_zero
        · exact_mod_cast (k + 1).succ_ne_zero
      · rw [ih (k - 2) (by lia) (by grind), mul_zero]

/-- The norm of the right side of the recurrence, when `g_k` and `g_{k-2}` are bounded by `B`. -/
private theorem norm_recurrence_le {k : ℕ} {B : ℝ} (hk : ‖factorCoeff m lam c2 j k‖ ≤ B)
    (hk2 : 2 ≤ k → ‖factorCoeff m lam c2 j (k - 2)‖ ≤ B) :
    ((k : ℝ) + 1) * (k + 2) * ‖factorCoeff m lam c2 j (k + 2)‖ ≤
      (((m : ℝ) + k) * (m + k + 1) + (‖lam‖ + 2 * ‖c2‖)) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hk
  have hleft : ‖((k : ℂ) + 1) * (k + 2)‖ = ((k : ℝ) + 1) * (k + 2) := by
    exact_mod_cast Complex.norm_natCast ((k + 1) * (k + 2))
  have hcoef : ‖((m : ℂ) + k) * (m + k + 1)‖ = ((m : ℝ) + k) * (m + k + 1) := by
    exact_mod_cast Complex.norm_natCast ((m + k) * (m + k + 1))
  have hold : ‖if 2 ≤ k then c2 * factorCoeff m lam c2 j (k - 2) else 0‖ ≤ ‖c2‖ * B := by
    split
    · rename_i h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hk2 h) (norm_nonneg _)
    · rw [norm_zero]
      positivity
  rw [← hleft, ← norm_mul, factorCoeff_add_two]
  calc _ ≤ (((m : ℝ) + k) * (m + k + 1) + ‖c2‖ + ‖lam‖) * B + ‖c2‖ * B := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hold)
        rw [norm_mul]
        refine mul_le_mul ?_ hk (norm_nonneg _) (by positivity)
        rw [← hcoef]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ = _ := by ring

variable {m lam c2} in
/-- **The coefficients grow at most polynomially.** If `K ≥ m` is a natural number with
`‖λ‖ + 2 ‖γ²‖ ≤ K`, then `‖g_k‖ ≤ choose (k + K) K` for all `k`. -/
theorem norm_factorCoeff_le {K : ℕ} (hm : m ≤ K) (hK : ‖lam‖ + 2 * ‖c2‖ ≤ K) (k : ℕ) :
    ‖factorCoeff m lam c2 j k‖ ≤ ((k + K).choose K : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [factorCoeff_zero]; split <;> simp
    | 1 =>
      have h1 : (1 : ℝ) ≤ ((1 + K).choose K : ℝ) :=
        Nat.one_le_cast.2 (Nat.choose_pos (Nat.le_add_left K 1))
      rw [factorCoeff_one]
      split
      · rwa [norm_one]
      · rw [norm_zero]
        exact zero_le_one.trans h1
    | k + 2 =>
      have hmK : (m : ℝ) ≤ K := by exact_mod_cast hm
      refine le_of_mul_le_mul_left ((norm_recurrence_le m lam c2 j (ih k (by lia)) fun _ ↦
        (ih (k - 2) (by lia)).trans ?_).trans ?_) (by positivity : (0 : ℝ) < (k + 1) * (k + 2))
      · exact_mod_cast Nat.choose_le_choose K (by lia)
      calc _ ≤ ((k + 1 + K) * (k + 2 + K)) * ((k + K).choose K : ℝ) := by
            gcongr
            nlinarith [mul_le_mul hmK hmK m.cast_nonneg K.cast_nonneg,
              mul_le_mul_of_nonneg_left hmK (k.cast_nonneg (α := ℝ))]
        _ = ((k : ℝ) + 1) * (k + 2) * ((k + 2 + K).choose K : ℝ) := by
            have hk := Nat.le_add_right k K
            have h := Nat.cast_choose_add_two_div_cast_choose (K := ℝ) hk
            rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)) (by positivity),
              add_right_comm k K 2, Nat.choose_symm_add, Nat.choose_symm_add] at h
            push_cast at h
            linear_combination -h

/-! ### The power series -/

/-- The sum of the power series `∑ g_k z ^ k` with the coefficients `TauCeti.factorCoeff`. It
converges for `‖z‖ < 1`. For `j ≥ 2` it is the zero function. -/
noncomputable def factorSeries (m : ℕ) (lam c2 : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' k, factorCoeff m lam c2 j k * z ^ k

/-- The defining formula of `TauCeti.factorSeries`. -/
theorem factorSeries_def (z : ℂ) :
    factorSeries m lam c2 j z = ∑' k, factorCoeff m lam c2 j k * z ^ k := by
  rw [factorSeries]

/-- The power series `∑ g_k z ^ k` represents `TauCeti.factorSeries` on the unit disc. -/
theorem hasFPowerSeriesOnBall_factorSeries :
    HasFPowerSeriesOnBall (factorSeries m lam c2 j)
      (.ofScalars ℂ (factorCoeff m lam c2 j)) 0 1 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max (m : ℝ) (‖lam‖ + 2 * ‖c2‖))
  have hle := norm_factorCoeff_le (m := m) (lam := lam) (c2 := c2) j
    (by exact_mod_cast (le_max_left _ _).trans hK) ((le_max_right _ _).trans hK)
  have hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ (factorCoeff m lam c2 j)).radius :=
    (one_le_ofScalars_choose_radius ℂ ℂ K).trans (FormalMultilinearSeries.radius_le_of_le fun k ↦ by
      simpa only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast] using hle k)
  exact hasFPowerSeriesOnBall_tsum_mul_pow _ one_pos hrad

variable {m lam c2 j} in
/-- The power series `∑ g_k z ^ k` converges to `TauCeti.factorSeries` for `‖z‖ < 1`. -/
theorem hasSum_factorSeries {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k ↦ factorCoeff m lam c2 j k * z ^ k) (factorSeries m lam c2 j z) :=
  (hasFPowerSeriesOnBall_factorSeries m lam c2 j).hasSum_ofScalars
    (by rwa [← ENNReal.ofReal_one, eNorm_lt_ofReal_iff])

/-- The value at `0`: `1` for the even solution, and `0` otherwise. -/
@[simp]
theorem factorSeries_zero : factorSeries m lam c2 j 0 = if j = 0 then 1 else 0 := by
  rw [factorSeries_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- The derivative at `0`: `1` for the odd solution, and `0` otherwise. -/
@[simp]
theorem deriv_factorSeries_zero :
    deriv (factorSeries m lam c2 j) 0 = if j = 1 then 1 else 0 := by
  rw [(hasFPowerSeriesOnBall_factorSeries m lam c2 j).hasFPowerSeriesAt.deriv]
  simp

variable {j} in
/-- The even and the odd power series solutions are not the zero function. -/
theorem factorSeries_ne_zero (hj : j < 2) : factorSeries m lam c2 j ≠ 0 := by
  intro h
  have h0 := factorSeries_zero m lam c2 j
  have h1 := deriv_factorSeries_zero m lam c2 j
  rw [h] at h0 h1
  obtain rfl | rfl : j = 0 ∨ j = 1 := by lia
  · simp at h0
  · simp at h1

/-- **Parity.** The solution is even for `j = 0` and odd for `j = 1`. -/
theorem factorSeries_neg (z : ℂ) :
    factorSeries m lam c2 j (-z) = (-1) ^ j * factorSeries m lam c2 j z := by
  simp only [factorSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rcases Nat.even_or_odd (k + j) with h | h
  · rw [neg_pow, neg_one_pow_congr (Nat.even_add.1 h)]
    ring
  · simp [factorCoeff_eq_zero_of_odd_add h]

variable {m lam c2 j} in
/-- **The factor equation.** On the unit disc the power series solves
`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`. -/
theorem factorSeries_ode {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z ^ 2) * deriv (deriv (factorSeries m lam c2 j)) z -
        2 * (m + 1) * z * deriv (factorSeries m lam c2 j) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorSeries m lam c2 j z = 0 := by
  have hf := hasFPowerSeriesOnBall_factorSeries m lam c2 j
  have hz' : ‖z‖ₑ < 1 := by rwa [← ENNReal.ofReal_one, eNorm_lt_ofReal_iff]
  have h0 := hasSum_factorSeries (m := m) (lam := lam) (c2 := c2) (j := j) hz
  have h1 := hf.hasSum_mul_deriv_ofScalars hz'
  have h2 := hf.hasSum_sq_mul_deriv_deriv_ofScalars hz'
  have h3 := hf.deriv_ofScalars.deriv_ofScalars.hasSum_ofScalars hz'
  -- the series of `γ² z² g`
  have h4 : HasSum (fun k ↦ (if 2 ≤ k then c2 * factorCoeff m lam c2 j (k - 2) else 0) * z ^ k)
      (c2 * z ^ 2 * factorSeries m lam c2 j z) := by
    refine (hasSum_nat_add_iff' 2).1 ?_
    convert h0.mul_left (c2 * z ^ 2) using 1
    · ext k
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
      ring
    · simp [Finset.sum_range_succ]
  have h := ((h3.sub h2).sub (h1.mul_left (2 * ((m : ℂ) + 1)))).add
    ((h0.mul_left (lam - m * (m + 1) + c2)).sub h4)
  have hzero := h.unique ((hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k ↦ ?_)
  · linear_combination hzero
  · have hrec := factorCoeff_add_two m lam c2 j k
    push_cast
    linear_combination z ^ k * hrec

/-- The power series solution is holomorphic in the unit disc. -/
theorem differentiableOn_factorSeries_ball :
    DifferentiableOn ℂ (factorSeries m lam c2 j) (ball 0 1) := by
  simpa [← Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_factorSeries m lam c2 j).differentiableOn

open Filter Topology in
/-- The power series solution solves the factor equation near `0`. -/
theorem eventually_factorSeries_ode : ∀ᶠ z in 𝓝 (0 : ℂ),
    (1 - z ^ 2) * deriv (deriv (factorSeries m lam c2 j)) z -
        2 * (m + 1) * z * deriv (factorSeries m lam c2 j) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorSeries m lam c2 j z = 0 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact factorSeries_ode (mem_ball_zero_iff.1 hz)

/-! ### Joint analyticity -/

/-- Each coefficient is jointly complex differentiable in `(λ, γ²)`. -/
theorem differentiable_factorCoeff (k : ℕ) :
    Differentiable ℂ fun p : ℂ × ℂ ↦ factorCoeff m p.1 p.2 j k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 =>
      simp only [factorCoeff]
      fun_prop
    | 3 =>
      simp only [factorCoeff]
      fun_prop
    | k + 4 =>
      have h := ih k (by lia)
      have h' := ih (k + 2) (by lia)
      rw [funext fun p : ℂ × ℂ ↦ factorCoeff.eq_5 m p.1 p.2 j k]
      fun_prop

/-- **Joint analyticity.** The power series is analytic in `(λ, γ², z)` for `‖z‖ < 1`. -/
theorem analyticOnNhd_factorSeries :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ factorSeries m p.1 p.2.1 j p.2.2)
      (univ ×ˢ univ ×ˢ ball 0 1) := by
  rintro ⟨lam₀, c₀, z₀⟩ ⟨-, -, hz₀⟩
  have hz₀' : ‖z₀‖ < 1 := by simpa using hz₀
  obtain ⟨r, hzr, hr⟩ := exists_between hz₀'
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hzr.le
  obtain ⟨K, hK⟩ := exists_nat_ge (max (m : ℝ) (‖lam₀‖ + 1 + 2 * (‖c₀‖ + 1)))
  have hmK : m ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hopen : IsOpen {p : ℂ × ℂ × ℂ | ‖p.1‖ < ‖lam₀‖ + 1 ∧ ‖p.2.1‖ < ‖c₀‖ + 1 ∧ ‖p.2.2‖ < r} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.norm continuous_const))
  refine (analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional
    (F := fun k (p : ℂ × ℂ × ℂ) ↦ factorCoeff m p.1 p.2.1 j k * p.2.2 ^ k)
    (u := fun k ↦ ((k + K).choose K : ℝ) * r ^ k)
    (summable_choose_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr0]))
    (fun k ↦ ?_) hopen ?_ (lam₀, c₀, z₀) ⟨by simp, by simp, hzr⟩).congr
    (.of_forall fun p ↦ (factorSeries_def m p.1 p.2.1 j p.2.2).symm)
  · have h : Differentiable ℂ fun p : ℂ × ℂ × ℂ ↦ factorCoeff m p.1 p.2.1 j k :=
      (differentiable_factorCoeff m j k).comp (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ × ℂ ↦
        (p.1, p.2.1))
    exact (h.mul (by fun_prop)).differentiableOn
  · rintro k ⟨lam, c2, z⟩ ⟨hlam, hc2, hz⟩
    rw [norm_mul, norm_pow]
    have h := (le_max_right _ _).trans hK
    dsimp only at hlam hc2 hz ⊢
    gcongr
    exact norm_factorCoeff_le j hmK (by linarith) k

/-- **The power series solutions of the factor equation.** The series `TauCeti.factorSeries`
converges on the unit disc, is analytic there jointly in `(λ, γ², z)`, solves the factor equation,
and has the initial values of its parity. For `j ≥ 2`, both initial values vanish. -/
theorem factorSeries_spec :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ factorSeries m p.1 p.2.1 j p.2.2)
        (univ ×ˢ univ ×ˢ ball 0 1) ∧
      ∀ lam c2 : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun k ↦ factorCoeff m lam c2 j k * z ^ k) (factorSeries m lam c2 j z) ∧
        (1 - z ^ 2) * deriv (deriv (factorSeries m lam c2 j)) z -
            2 * (m + 1) * z * deriv (factorSeries m lam c2 j) z +
          (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorSeries m lam c2 j z = 0 ∧
        factorSeries m lam c2 j 0 = (if j = 0 then 1 else 0) ∧
        deriv (factorSeries m lam c2 j) 0 = (if j = 1 then 1 else 0) :=
  ⟨analyticOnNhd_factorSeries m j, fun lam c2 _ hz ↦
    have hz := mem_ball_zero_iff.1 hz
    ⟨hasSum_factorSeries hz, factorSeries_ode hz, factorSeries_zero m lam c2 j,
      deriv_factorSeries_zero m lam c2 j⟩⟩

/-! ### The case `γ² = 0` -/

open Filter Topology

variable {m lam c2}

/-- If a multiple of the power series `TauCeti.factorSeries` agrees near `0` with an entire
function, then the multiple converges to that function in the whole plane. -/
private theorem hasSum_mul_factorCoeff_of_eventuallyEq {j : ℕ} {g : ℂ → ℂ} {a : ℂ}
    (hg : Differentiable ℂ g) (h : g =ᶠ[𝓝 0] fun z ↦ a * factorSeries m lam c2 j z) (z : ℂ) :
    HasSum (fun k ↦ a * (factorCoeff m lam c2 j k * z ^ k)) (g z) := by
  have hp := (((hasFPowerSeriesOnBall_factorSeries m lam c2 j).hasFPowerSeriesAt.const_smul
    (c := a)).congr h.symm).hasFPowerSeriesOnBall_of_differentiableOn (r := ⊤)
    hg.differentiableOn ENNReal.zero_lt_top
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm, mul_left_comm] using
    hp.hasSum (y := z) (by simp)

/-- The recurrence of the coefficients for `γ² = 0`. -/
private theorem factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℂ) + 1) * (k + 2) * factorCoeff m lam 0 j (k + 2) =
      ((m + k) * (m + k + 1) - lam) * factorCoeff m lam 0 j k := by
  simpa using factorCoeff_add_two m lam 0 j k

/-- The recurrence of the norms of the coefficients for `γ² = 0`. -/
private theorem norm_factorCoeff_add_two_of_zero (j k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * ‖factorCoeff m lam 0 j (k + 2)‖ =
      ‖(m + k) * (m + k + 1) - lam‖ * ‖factorCoeff m lam 0 j k‖ := by
  have hleft : ‖((k : ℂ) + 1) * (k + 2)‖ = ((k : ℝ) + 1) * (k + 2) := by
    exact_mod_cast Complex.norm_natCast ((k + 1) * (k + 2))
  rw [← hleft, ← norm_mul, ← norm_mul, factorCoeff_add_two_of_zero]

/-- For `γ² = 0` and `λ = (m + n) (m + n + 1)` the power series solution with the parity of `n` is a
polynomial: its coefficients with index greater than `n` vanish. -/
theorem factorCoeff_zero_param_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k = 0 := by
  rcases Nat.even_or_odd (k + n % 2) with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, k = n + 2 * i + 2 := ⟨(k - n) / 2 - 1, by grind⟩
    clear hk h
    have hstep (i : ℕ) (h : ((m + (n + 2 * i : ℕ)) * (m + (n + 2 * i : ℕ) + 1) -
        ((m : ℂ) + n) * (m + n + 1)) *
          factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i) = 0) :
        factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) (n + 2 * i + 2) = 0 := by
      rw [← factorCoeff_add_two_of_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (by positivity :
        (n + 2 * i + 1) * (n + 2 * i + 2) ≠ 0))
    induction i with
    | zero => exact hstep 0 (by simp)
    | succ i ih => exact hstep (i + 1) (mul_eq_zero_of_right _ ih)
  · exact factorCoeff_eq_zero_of_odd_add h

/-- For `γ² = 0`, if a power series solution with `j < 2` is entire, then `λ = (m + k) (m + k + 1)`
for some `k` of parity `j`. -/
private theorem exists_eq_of_differentiable_factorSeries_zero {j : ℕ} (hj : j < 2)
    (h : Differentiable ℂ (factorSeries m lam 0 j)) :
    ∃ k : ℕ, k % 2 = j ∧ lam = (m + k) * (m + k + 1) := by
  by_contra! hne
  -- By convergence at `z = 2` the terms `u i = ‖g_{j + 2 i}‖ 2 ^ (j + 2 i)` tend to `0`; by the
  -- recurrence they do not vanish and are eventually nondecreasing.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = ‖factorCoeff m lam 0 j (j + 2 * i)‖ * 2 ^ (j + 2 * i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hlim : Tendsto u atTop (𝓝 0) := by
    have hsum := (hasSum_mul_factorCoeff_of_eventuallyEq (a := 1) h
      (.of_forall fun z ↦ (one_mul _).symm) 2).summable.tendsto_atTop_zero.norm
    have hcomp := hsum.comp (tendsto_atTop_mono (fun i ↦ (by lia : i ≤ j + 2 * i)) tendsto_id)
    simpa [funext hu, Function.comp_def] using hcomp
  have hrec (i : ℕ) : (((j + 2 * i : ℕ) : ℝ) + 1) * ((j + 2 * i : ℕ) + 2) * u (i + 1) =
      4 * ‖((m + (j + 2 * i : ℕ)) * (m + (j + 2 * i : ℕ) + 1) - lam : ℂ)‖ * u i := by
    rw [hu, hu, mul_add 2 i 1, mul_one, ← add_assoc, pow_add 2 (j + 2 * i) 2]
    linear_combination 4 * 2 ^ (j + 2 * i) *
      norm_factorCoeff_add_two_of_zero (m := m) (lam := lam) j (j + 2 * i)
  have hpos (i : ℕ) : 0 < u i := by
    induction i with
    | zero =>
      rw [hu]
      interval_cases j <;> simp
    | succ i ih =>
      have hM := norm_pos_iff.2 (sub_ne_zero.2 (hne (j + 2 * i) (by omega)).symm)
      exact pos_of_mul_pos_right ((by positivity : (0 : ℝ) < _).trans_eq (hrec i).symm)
        (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖lam‖ + 1)
  have hmono (i : ℕ) (hi : N ≤ i) : u i ≤ u (i + 1) := by
    refine le_of_mul_le_mul_left (le_of_le_of_eq ?_ (hrec i).symm)
      (by positivity : (0 : ℝ) < ((j + 2 * i : ℕ) + 1) * ((j + 2 * i : ℕ) + 2))
    refine mul_le_mul_of_nonneg_right ?_ (hpos i).le
    have hk : 2 * ‖lam‖ + 1 ≤ (j + 2 * i : ℕ) := hN.trans (by exact_mod_cast (by lia))
    generalize j + 2 * i = k at hk ⊢
    have hM : ‖((m + k) * (m + k + 1) : ℂ)‖ = ((m : ℝ) + k) * (m + k + 1) := by
      exact_mod_cast Complex.norm_natCast ((m + k) * (m + k + 1))
    have hsub := norm_sub_norm_le ((m + k) * (m + k + 1) : ℂ) lam
    rw [hM] at hsub
    have := norm_nonneg lam
    nlinarith [m.cast_nonneg (α := ℝ), mul_nonneg m.cast_nonneg (k.cast_nonneg (α := ℝ))]
  exact (hpos N).not_ge (ge_of_tendsto hlim (eventually_atTop.2 ⟨N, fun i hi ↦
    monotoneOn_nat_Ici_of_le_succ hmono self_mem_Ici hi hi⟩))

/-- At `γ² = 0` and `λ = (m + n) (m + n + 1)`, the series of parity `n % 2` terminates at `n`. -/
theorem factorSeries_zero_param_eq_sum (m n : ℕ) (z : ℂ) :
    factorSeries m ((m + n) * (m + n + 1)) 0 (n % 2) z =
      ∑ k ∈ Finset.range (n + 1), factorCoeff m ((m + n) * (m + n + 1)) 0 (n % 2) k * z ^ k := by
  rw [factorSeries_def, tsum_eq_sum fun k hk ↦ ?_]
  rw [factorCoeff_zero_param_eq_zero_of_lt (by simpa using hk), zero_mul]

/-- At `γ² = 0` the series of parity `j < 2` is entire exactly for the values
`λ = (m + k) (m + k + 1)` with `k` of parity `j`. -/
theorem differentiable_factorSeries_zero_param_iff {j : ℕ} (hj : j < 2) :
    Differentiable ℂ (factorSeries m lam 0 j) ↔
      ∃ k : ℕ, k % 2 = j ∧ lam = (m + k) * (m + k + 1) := by
  refine ⟨exists_eq_of_differentiable_factorSeries_zero hj, ?_⟩
  rintro ⟨k, rfl, rfl⟩
  rw [funext (factorSeries_zero_param_eq_sum m k)]
  fun_prop

end TauCeti
