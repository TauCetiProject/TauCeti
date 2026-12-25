/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.StationaryProcess.SpectralMeasure
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletSineSum
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Band-limited sampling for stationary processes

A continuous-time stationary family `X : ℝ → E` in a complex inner product space, continuous at `0`,
whose spectral measure is carried by the open frequency band `(-W, W)` is reconstructed in norm from
its samples on any shifted critical grid `α + k / (2 W)`:

`∑_{k = -N}^N sinc (π (2 W (t - α) - k)) • X (α + k / (2 W)) → X t` as `N → ∞`

(`TauCeti.IsInnerStationary.tendsto_sum_sinc`). Completeness of `E` is not needed, nor is a strict
positivity assumption on `W`: when `W ≤ 0` the open band `(-W, W)` is empty, forcing the spectral
measure and hence `‖X s‖` to vanish identically.

## Method of proof

For any finite linear combination of samples, the spectral representation of the autocovariance
identifies the squared norm of the sampling error with the spectral integral of
`|S_N(x, ξ / W) - exp (π i x ξ / W)|²`, where `x = 2 W (t - α)` and
`S_N(x, θ) = ∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)` is the symmetric Fourier partial sum of
`θ ↦ exp (π i x θ)` on `[-1, 1]`. Subtracting `i sin (π x) θ` cancels the jump at `θ = ±1` and
produces a continuous function whose Fourier coefficients decay like `O(k⁻²)`, hence are absolutely
summable (`TauCeti.hasSum_fourier_smul_fourierCoeffOn`). The linear remainder reduces to the
sawtooth sine partial sums `∑_{k = 1}^N sin (k (π θ + π)) / k`, which are uniformly bounded
(`TauCeti.abs_sum_Icc_sin_div_le`) and converge pointwise to `-(π θ) / 2` on `(-1, 1)`
(`Real.tendsto_sum_Icc_sin_mul_div`). This yields both a uniform bound
(`TauCeti.exists_bound_sum_Icc_sinc_mul_exp`) and pointwise convergence on `(-1, 1)`
(`TauCeti.tendsto_sum_Icc_sinc_mul_exp`), and dominated convergence against the finite spectral
measure concludes.

## Main results

* `TauCeti.exists_bound_sum_Icc_sinc_mul_exp`: the symmetric cardinal-sine partial sums
  `∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)` are bounded uniformly in `N` and `θ`.
* `TauCeti.tendsto_sum_Icc_sinc_mul_exp`: for every `θ ∈ (-1, 1)`, these partial sums converge to
  `exp (π i x θ)`.
* `TauCeti.IsInnerStationary.tendsto_sum_sinc`: the band-limited sampling theorem for stationary
  families in a complex seminormed inner product space.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:12, p. 119 (in angular frequency with sample spacing `π / ω₀`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace Topology

namespace TauCeti

/-! ### Cardinal-sine Fourier expansion of `θ ↦ exp (π i x θ)` on `(-1, 1)` -/

/-- The `k`-th Fourier coefficient on `[-1, 1]` of `θ ↦ exp (π i x θ)` is `sinc (π (x - k))`. -/
private theorem fourierCoeffOn_exp_pi_mul (x : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
        (fun θ : ℝ ↦ cexp (π * x * θ * I)) k =
      (Real.sinc (π * (x - k)) : ℂ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hlen : (1 : ℝ) - -1 = 2 := by norm_num
  have hfn : ∀ θ : ℝ,
      AddCircle.fourier (-k) (↑θ : AddCircle ((1 : ℝ) - -1)) • cexp (π * x * θ * I) =
      cexp (((π * (x - k)) * θ : ℝ) * I) := fun θ ↦ by
    rw [smul_eq_mul, AddCircle.fourier_coe_apply, hlen, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hfn, hlen]
  rcases eq_or_ne (π * (x - k)) 0 with h0 | h0
  · rw [h0]
    simp [Complex.real_smul]
    norm_num
  · have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ cexp (t * I)) h0 (a := -1) (b := 1)
    simp only [mul_neg_one, mul_one, integral_exp_mul_I_eq_sinc] at hsub
    rw [eq_inv_smul_iff₀ h0, Complex.real_smul] at hsub
    have hint : ∫ x_1 in (-1 : ℝ)..1, cexp (((π * (x - k)) * x_1 : ℝ) * I) =
        2 * (Real.sinc (π * (x - k)) : ℂ) :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr h0) (by rw [hsub]; ring)
    rw [hint, Complex.real_smul]
    push_cast
    ring

/-- The `k`-th Fourier coefficient of `θ ↦ θ` on `[-1, 1]`. -/
private def sawtoothCoeff (k : ℤ) : ℂ :=
  if k = 0 then 0 else I * (-1 : ℂ) ^ k / (π * k)

/-- The `k`-th Fourier coefficient on `[-1, 1]` of `θ ↦ (θ : ℂ)` is `sawtoothCoeff k`. -/
private theorem fourierCoeffOn_ofReal_Icc (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun θ : ℝ ↦ (θ : ℂ)) k =
      sawtoothCoeff k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [sawtoothCoeff, ↓reduceIte, AddCircle.fourierCoeffOn_eq_integral, neg_zero,
      AddCircle.fourier_zero, one_smul]
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  · have h1 : AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
        (fun _ : ℝ ↦ (1 : ℂ)) k = 0 := by
      have h0 := fourierCoeffOn_exp_pi_mul 0 k
      simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, zero_sub] at h0
      rw [h0, show π * -(k : ℝ) = π * ((-k : ℤ) : ℝ) by push_cast; ring,
        Real.sinc_pi_mul_intCast (neg_ne_zero.mpr hk), ofReal_zero]
    have hderiv : ∀ θ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := fun θ _ ↦ by
      simpa using (hasDerivAt_id' θ).ofReal_comp
    have hibp := AddCircle.fourierCoeffOn_of_hasDerivAt (by norm_num : (-1 : ℝ) < 1) hk hderiv
      intervalIntegrable_const
    have hf : AddCircle.fourier (-k) (↑(-1 : ℝ) : AddCircle ((1 : ℝ) - -1)) = (-1 : ℂ) ^ k := by
      rw [AddCircle.fourier_coe_apply, show (1 : ℝ) - -1 = 2 by norm_num]
      have hexp : 2 * ↑π * I * ↑(-k) * ↑(-1 : ℝ) / ↑(2 : ℝ) = ↑k * (↑π * I) := by
        push_cast; field_simp
      rw [hexp, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [hibp, h1, hf, sawtoothCoeff, ite_eq_right hk]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- Pairing the `±m` terms of the sawtooth Fourier series gives the `m`-th shifted sine term. -/
private theorem sawtooth_pair_term (m : ℕ) (hm : m ≠ 0) (θ : ℝ) :
    sawtoothCoeff m * cexp (π * m * θ * I) + sawtoothCoeff (-m) * cexp (π * (-m : ℤ) * θ * I) =
      ((-(2 / π) * (Real.sin (m * (π * θ + π)) / m) : ℝ) : ℂ) := by
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  have hneg : (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ (m : ℤ) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsin : Real.sin (m * (π * θ + π)) = (-1 : ℝ) ^ m * Real.sin (m * (π * θ)) := by
    rw [mul_add, Real.sin_add_nat_mul_pi]
  have hcsin : cexp (π * m * θ * I) - cexp (-(π * m * θ * I)) =
      2 * I * (Real.sin (m * (π * θ)) : ℂ) := by
    rw [ofReal_sin, Complex.sin]
    have harg : ((m * (π * θ) : ℝ) : ℂ) * I = π * m * θ * I := by push_cast; ring
    have harg' : -((m * (π * θ) : ℝ) : ℂ) * I = -(π * m * θ * I) := by push_cast; ring
    rw [harg, harg']
    linear_combination -(cexp (-(π * m * θ * I)) - cexp (π * m * θ * I)) * I_sq
  have hpow : (-1 : ℂ) ^ (m : ℤ) = ((-1 : ℝ) ^ m : ℂ) := by simp
  rw [sawtoothCoeff, ite_eq_right hmZ, sawtoothCoeff, ite_eq_right (neg_ne_zero.mpr hmZ), hneg,
    hsin]
  have heq : (π : ℂ) * ((-m : ℤ) : ℂ) * θ * I = -(π * m * θ * I) := by push_cast; ring
  have hdenom : (π : ℂ) * ((-m : ℤ) : ℂ) = -(π * m) := by push_cast; ring
  rw [heq, hdenom, Int.cast_natCast, div_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, hcsin, hpow]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_ofNat, ofReal_pow, ofReal_one,
    ofReal_natCast]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Step formula for symmetric integer intervals `Finset.Icc (-N) N`. -/
private theorem sum_Icc_neg_succ {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f k =
      f ((N + 1 : ℕ) : ℤ) + f (-((N + 1 : ℕ) : ℤ)) + ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k := by
  have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ)
        (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
      insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) N := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, add_assoc]

/-- Symmetric partial sums of the sawtooth Fourier series equal `-(2 / π)` times the shifted
Dirichlet sine sum. -/
private theorem sum_Icc_sawtoothCoeff_mul_exp (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, sawtoothCoeff k * cexp (π * k * θ * I) =
      ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ) := by
  induction N with
  | zero => simp [sawtoothCoeff]
  | succ N ih =>
    rw [sum_Icc_neg_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), mul_add, ofReal_add,
      ← sawtooth_pair_term (N + 1) (Nat.succ_ne_zero N) θ]
    push_cast
    ring

/-- The continuous periodic part obtained by subtracting the linear jump `i sin (π x) θ` from
`exp (π i x θ)`. -/
private def periodicPart (x θ : ℝ) : ℂ :=
  cexp (π * x * θ * I) - I * (Real.sin (π * x) : ℂ) * θ

/-- Formula for the Fourier coefficients of `periodicPart x` on `[-1, 1]`. -/
private theorem fourierCoeffOn_periodicPart (x : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k =
      (Real.sinc (π * (x - k)) : ℂ) - I * (Real.sin (π * x) : ℂ) * sawtoothCoeff k := by
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ cexp (π * x * θ * I)) volume (-1) 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ cexp (π * x * θ * I)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ I * (Real.sin (π * x) : ℂ) * θ) volume (-1) 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ I * (Real.sin (π * x) : ℂ) * θ).intervalIntegrable _ _
  have hdef : periodicPart x =
      fun θ : ℝ ↦ cexp (π * x * θ * I) - I * (Real.sin (π * x) : ℂ) * θ := rfl
  rw [hdef, TauCeti.fourierCoeffOn_sub (by norm_num : (-1 : ℝ) < 1) hi1 hi2,
    fourierCoeffOn_exp_pi_mul, AddCircle.fourierCoeffOn_const_mul, fourierCoeffOn_ofReal_Icc]

/-- Off `k = 0` and `k = x`, the `k`-th Fourier coefficient of `periodicPart x` simplifies to
`(-1)^k sin (π x) x / (π k (x - k))`. -/
private theorem fourierCoeffOn_periodicPart_of_ne (x : ℝ) {k : ℤ} (hk0 : k ≠ 0)
    (hkx : (k : ℝ) ≠ x) :
    AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k =
      (-1 : ℂ) ^ k * (Real.sin (π * x) : ℂ) * x / (π * k * (x - k)) := by
  have hxmk : π * (x - k) ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hkx.symm)
  have hsin : Real.sin (π * (x - k)) = (-1 : ℝ) ^ k * Real.sin (π * x) := by
    rw [show π * (x - k) = π * x - k * π by ring, Real.sin_sub_int_mul_pi]
  rw [fourierCoeffOn_periodicPart, Real.sinc_of_ne_zero hxmk, hsin, sawtoothCoeff,
    ite_eq_right hk0]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  have hxmkC : (x : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkx.symm)
  simp only [ofReal_div, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one, ofReal_sub,
    ofReal_intCast]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Tail bound `‖c_k(periodicPart x)‖ ≤ (2 |x| / π) / k²` for `2 |x| + 1 ≤ |k|`. -/
private theorem norm_fourierCoeffOn_periodicPart_le (x : ℝ) {k : ℤ}
    (hge : 2 * |x| + 1 ≤ |(k : ℝ)|) :
    ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ ≤
      (2 * |x| / π) * (1 / (k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < |(k : ℝ)| := by linarith [abs_nonneg x]
  have hk0 : k ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp hkpos)
  have hxmk_ge : |(k : ℝ)| / 2 ≤ |x - (k : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub (k : ℝ) x
    rw [abs_sub_comm] at htri
    linarith [abs_nonneg x]
  have hkx : (k : ℝ) ≠ x := fun heq ↦ by
    have : |x - (k : ℝ)| = 0 := by rw [heq, sub_self, abs_zero]
    linarith
  rw [fourierCoeffOn_periodicPart_of_ne x hk0 hkx]
  simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Complex.ofReal_intCast,
    ← Complex.ofReal_sub]
  calc |Real.sin (π * x)| * |x| / (π * |(k : ℝ)| * |x - (k : ℝ)|)
      ≤ 1 * |x| / (π * |(k : ℝ)| * (|(k : ℝ)| / 2)) := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = (2 * |x| / π) * (1 / (k : ℝ) ^ 2) := by
        rw [← sq_abs (k : ℝ)]
        field_simp [Real.pi_ne_zero, hkpos.ne']

/-- The Fourier coefficients of `periodicPart x` on `[-1, 1]` are absolutely summable, since
they decay like `O(k⁻²)`. -/
private theorem summable_norm_fourierCoeffOn_periodicPart (x : ℝ) :
    Summable fun k : ℤ ↦
      ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ := by
  have hmaj : Summable fun k : ℤ ↦ (2 * |x| / π) * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (2 * |x| / π)
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Filter.eventually_cofinite]
  have hfin : (Set.Icc (-⌈2 * |x| + 1⌉) ⌈2 * |x| + 1⌉ : Set ℤ).Finite := Set.finite_Icc _ _
  refine hfin.subset fun k hk ↦ ?_
  by_contra hnot
  apply hk
  rw [norm_norm]
  refine norm_fourierCoeffOn_periodicPart_le x ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · have h1 : (k : ℝ) < -(2 * |x| + 1) := by
      have ha : (k : ℝ) < (-⌈2 * |x| + 1⌉ : ℤ) := by exact_mod_cast hlt
      have hb : 2 * |x| + 1 ≤ (⌈2 * |x| + 1⌉ : ℝ) := Int.le_ceil _
      push_cast at ha; linarith
    rw [abs_of_neg (show (k : ℝ) < 0 by linarith [abs_nonneg x])]
    linarith
  · have h1 : 2 * |x| + 1 < (k : ℝ) := lt_of_le_of_lt (Int.le_ceil _) (by exact_mod_cast hgt)
    rw [abs_of_pos (show (0 : ℝ) < k by linarith [abs_nonneg x])]
    linarith

/-- Decomposition of the cardinal-sine partial sum into the `periodicPart` partial sum and the
shifted Dirichlet sine sum. -/
private theorem sum_Icc_sinc_mul_exp_eq (x : ℝ) (N : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I) =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
            cexp (π * k * θ * I)) +
        I * (Real.sin (π * x) : ℂ) *
          ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ) := by
  rw [← sum_Icc_sawtoothCoeff_mul_exp N θ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierCoeffOn_periodicPart x k]
  ring

/-- **Uniform bound on the cardinal-sine partial sums.** For every `x : ℝ`, the symmetric Fourier
partial sums `∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)` are bounded in norm uniformly in both
`N : ℕ` and `θ : ℝ`. -/
theorem exists_bound_sum_Icc_sinc_mul_exp (x : ℝ) :
    ∃ C : ℝ, ∀ (N : ℕ) (θ : ℝ),
      ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I)‖ ≤ C := by
  have hsum := summable_norm_fourierCoeffOn_periodicPart x
  refine ⟨(∑' k : ℤ, ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖) +
    |Real.sin (π * x)| * (2 / π * (1 + 2 * π)), fun N θ ↦ ?_⟩
  rw [sum_Icc_sinc_mul_exp_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
              cexp (π * k * θ * I)‖
        = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (π : ℂ) * k * θ * I = ((π * k * θ : ℝ) : ℂ) * I := by push_cast; ring
          rw [norm_mul, harg, norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ∑' k : ℤ,
            ‖AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k‖ :=
          hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  · simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos two_pos Real.pi_pos)]
    gcongr
    exact TauCeti.abs_sum_Icc_sin_div_le N (π * θ + π)

/-- **Pointwise convergence of the cardinal-sine Fourier series on `(-1, 1)`.** For every `x : ℝ`
and `θ ∈ (-1, 1)`, the symmetric partial sums `∑_{k = -N}^N sinc (π (x - k)) exp (π i k θ)`
converge to `exp (π i x θ)`. The open interval is sharp: at `x = 1 / 2` and `θ = 1`, the partial
sums converge to `0 ≠ i`. -/
theorem tendsto_sum_Icc_sinc_mul_exp (x : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * θ * I)) atTop
      (𝓝 (cexp (π * x * θ * I))) := by
  simp_rw [sum_Icc_sinc_mul_exp_eq]
  have hcont : ContinuousOn (periodicPart x) (Set.Icc (-1) 1) := by
    unfold periodicPart; fun_prop
  have hhas := TauCeti.hasSum_fourier_smul_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) hcont
    (summable_norm_fourierCoeffOn_periodicPart x) (Set.Ioo_subset_Icc_self hθ)
  have h1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (periodicPart x) k *
        cexp (π * k * θ * I))
      atTop (𝓝 (periodicPart x θ)) := by
    refine (hhas.comp Finset.tendsto_Icc_neg).congr fun N ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply, show (1 : ℝ) - -1 = 2 by norm_num]
    congr 2
    push_cast; field_simp
  have harg : π * θ + π ∈ Set.Ioo 0 (2 * π) := by
    obtain ⟨hlo, hhi⟩ := hθ
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2 : Tendsto (fun N : ℕ ↦
      ((-(2 / π) * ∑ k ∈ Finset.Icc 1 N, Real.sin (k * (π * θ + π)) / k : ℝ) : ℂ))
      atTop (𝓝 (θ : ℂ)) := by
    have hr := (Real.tendsto_sum_Icc_sin_mul_div harg).const_mul (-(2 / π))
    have hval : -(2 / π) * ((π - (π * θ + π)) / 2) = θ := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at hr
    exact (Complex.continuous_ofReal.tendsto θ).comp hr
  have hlim : periodicPart x θ + I * (Real.sin (π * x) : ℂ) * θ = cexp (π * x * θ * I) := by
    simp [periodicPart]
  rw [← hlim]
  exact h1.add (h2.const_mul _)

/-! ### The sampling theorem for band-limited stationary processes -/

/-- Expansion of `‖∑ i ∈ s, a i * exp (2 π i ξ τ i)‖²` as a double sum over `s × s`. -/
private theorem ofReal_norm_sum_mul_exp_sq {ι : Type*} (s : Finset ι) (a : ι → ℂ) (τ : ι → ℝ)
    (ξ : ℝ) :
    ((‖∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * cexp (2 * π * ξ * ((τ j - τ i : ℝ) : ℂ) * I) := by
  rw [ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
    RCLike.inner_apply, mul_comm, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hphase : conj (cexp (2 * π * ξ * τ i * I)) * cexp (2 * π * ξ * τ j * I) =
      cexp (2 * π * ξ * ((τ j - τ i : ℝ) : ℂ) * I) := by
    simp only [← Complex.exp_conj, map_mul, map_ofNat, conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [map_mul, mul_mul_mul_comm]
  exact congrArg ((conj (a i) * a j) * ·) hphase

/-- Factoring out the shift phase `exp (2 π i α ξ)` rescales the frequency integrand to `θ = ξ / W`
and `x = 2 W (t - α)`. -/
private theorem norm_sampling_phase_eq {W : ℝ} (hW : W ≠ 0) (α t ξ : ℝ) (N : ℕ) :
    ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) *
          cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I)) -
      cexp (2 * π * ξ * t * I)‖ =
      ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
      cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I)‖ := by
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW
  have hphase (k : ℤ) :
      cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I) =
        cexp (2 * π * ξ * α * I) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp
  have htarget : cexp (2 * π * ξ * t * I) =
      cexp (2 * π * ξ * α * I) *
        cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hfactor :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) *
            cexp (2 * π * ξ * ((α + k / (2 * W) : ℝ) : ℂ) * I)) -
        cexp (2 * π * ξ * t * I) =
      cexp (2 * π * ξ * α * I) *
        ((∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
        cexp (π * ((2 * W * (t - α) : ℝ) : ℂ) * ((ξ / W : ℝ) : ℂ) * I)) := by
    rw [htarget, mul_sub (cexp _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hphase]; ring
  have harg : 2 * (π : ℂ) * ξ * α * I = ((2 * π * ξ * α : ℝ) : ℂ) * I := by push_cast; ring
  rw [hfactor, norm_mul, harg, norm_exp_ofReal_mul_I, one_mul]

section Sampling

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- For a stationary family continuous at `0`, the squared norm of any finite linear combination
equals the spectral integral of the squared modulus of the corresponding exponential polynomial. -/
private theorem norm_sum_smul_sq_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (τ : ι → ℝ) :
    ‖∑ i ∈ s, a i • X (τ i)‖ ^ 2 =
      ∫ ξ, ‖∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)‖ ^ 2 ∂spectralMeasure X := by
  apply Complex.ofReal_injective
  have hint (i j : ι) : Integrable (fun ξ : ℝ ↦
      conj (a i) * a j * cexp (2 * π * ξ * ((τ j - τ i : ℝ) : ℂ) * I)) (spectralMeasure X) := by
    refine Integrable.of_bound (by fun_prop) ‖conj (a i) * a j‖ (ae_of_all _ fun ξ ↦ ?_)
    have harg : 2 * (π : ℂ) * ξ * ((τ j - τ i : ℝ) : ℂ) * I =
        ((2 * π * ξ * (τ j - τ i) : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, harg, norm_exp_ofReal_mul_I, mul_one]
  calc
    ((‖∑ i ∈ s, a i • X (τ i)‖ ^ 2 : ℝ) : ℂ)
      = ⟪∑ i ∈ s, a i • X (τ i), ∑ j ∈ s, a j • X (τ j)⟫_ℂ := by
        rw [ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    _ = ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * autocov X (τ j - τ i) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, hX.inner_eq_autocov, mul_assoc]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          ∫ ξ, conj (a i) * a j * cexp (2 * π * ξ * ((τ j - τ i : ℝ) : ℂ) * I)
            ∂spectralMeasure X := by
        simp_rw [hX.autocov_eq_integral_spectralMeasure hc, integral_const_mul]
    _ = ∫ ξ, ∑ i ∈ s, ∑ j ∈ s,
          conj (a i) * a j * cexp (2 * π * ξ * ((τ j - τ i : ℝ) : ℂ) * I)
            ∂spectralMeasure X := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
    _ = ((∫ ξ, ‖∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)‖ ^ 2 ∂spectralMeasure X : ℝ) : ℂ) := by
        simp_rw [← ofReal_norm_sum_mul_exp_sq, integral_complex_ofReal]

/-- The squared norm of the difference between a finite linear combination of samples and `X t`,
as a spectral integral. -/
private theorem norm_sum_smul_sub_sq_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (τ : ι → ℝ) (t : ℝ) :
    ‖(∑ i ∈ s, a i • X (τ i)) - X t‖ ^ 2 =
      ∫ ξ, ‖(∑ i ∈ s, a i * cexp (2 * π * ξ * τ i * I)) - cexp (2 * π * ξ * t * I)‖ ^ 2
        ∂spectralMeasure X := by
  classical
  let s' : Finset (Option ι) := insert none (s.map ⟨some, Option.some_injective ι⟩)
  have hnone : (none : Option ι) ∉ s.map ⟨some, Option.some_injective ι⟩ := by simp
  have h := norm_sum_smul_sq_eq_integral_spectralMeasure hX hc s'
    (Option.elim' (-1) a) (Option.elim' t τ)
  simp only [s', Finset.sum_insert hnone, Finset.sum_map, Function.Embedding.coeFn_mk,
    Option.elim'_none, Option.elim'_some, neg_one_smul, neg_one_mul, neg_add_eq_sub] at h
  exact h

/-- In the degenerate case `W ≤ 0`, `spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0` forces `‖X s‖ = 0`
for all `s`, so every sampling partial sum trivially converges to `X t`. -/
private theorem tendsto_sum_sinc_of_nonpos (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    {W : ℝ} (hW : W ≤ 0) (hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0) (α t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) atTop
      (𝓝 (X t)) := by
  have hempty : Set.Ioo (-W) W = ∅ := Set.Ioo_eq_empty_of_le (by linarith)
  rw [hempty, Set.compl_empty] at hband
  have hX0 : ‖X 0‖ = 0 := by
    have hsq : ‖X 0‖ ^ 2 = 0 := by
      rw [← hX.spectralMeasure_real_univ hc, Measure.real_def, hband, ENNReal.toReal_zero]
    exact sq_eq_zero_iff.mp hsq
  have hzero (s : ℝ) : ‖X s‖ = 0 := (hX.norm_apply_eq s).trans hX0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (N : ℕ) :
      ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) - X t‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    calc _ ≤ ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))‖ + ‖X t‖ :=
            norm_sub_le _ _
      _ ≤ (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              ‖(Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))‖) + ‖X t‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = 0 := by simp [norm_smul, hzero]
  simp_rw [hnorm]
  exact tendsto_const_nhds

/-- **The band-limited sampling theorem for stationary processes.** Let `X : ℝ → E` be a stationary
family in a complex seminormed inner product space, continuous at `0`, whose spectral measure is
carried by the open band `(-W, W)`. Then for all real `α` and `t`, the symmetric sampling sums with
spacing `1 / (2 W)` converge to `X t` in norm. Completeness of `E` is not needed, and no sign
hypothesis on `W` is required (for `W ≤ 0` the open band is empty and `‖X s‖ = 0` identically). -/
theorem IsInnerStationary.tendsto_sum_sinc (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    {W : ℝ} (hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0) (α t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) atTop
      (𝓝 (X t)) := by
  rcases le_or_gt W 0 with hW | hW
  · exact tendsto_sum_sinc_of_nonpos hX hc hW hband α t
  set x : ℝ := 2 * W * (t - α)
  obtain ⟨C, hC⟩ := exists_bound_sum_Icc_sinc_mul_exp x
  have hsq : Tendsto (fun N : ℕ ↦ ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) - X t‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [norm_sum_smul_sub_sq_eq_integral_spectralMeasure hX hc,
      norm_sampling_phase_eq hW.ne' α t]
    rw [← integral_zero ℝ ℝ (μ := spectralMeasure X)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (|C| + 1) ^ 2)
      (fun N ↦ (by fun_prop : Continuous fun ξ : ℝ ↦ ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)) -
        cexp (π * x * ((ξ / W : ℝ) : ℂ) * I)‖ ^ 2).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ ae_of_all _ fun ξ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have harg : (π : ℂ) * x * ((ξ / W : ℝ) : ℂ) * I = ((π * x * (ξ / W) : ℝ) : ℂ) * I := by
        push_cast; ring
      calc _ ≤ ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
                (Real.sinc (π * (x - k)) : ℂ) * cexp (π * k * ((ξ / W : ℝ) : ℂ) * I)‖ +
              ‖cexp (π * x * ((ξ / W : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ |C| + 1 := by
            rw [harg, norm_exp_ofReal_mul_I]
            linarith [hC N (ξ / W), le_abs_self C]
    · filter_upwards [ae_iff.mpr hband] with ξ hξ
      have hθ : ξ / W ∈ Set.Ioo (-1 : ℝ) 1 := by
        obtain ⟨hlo, hhi⟩ := hξ
        exact ⟨by rw [lt_div_iff₀ hW]; linarith, by rw [div_lt_iff₀ hW]; linarith⟩
      have hlim := (tendsto_sum_Icc_sinc_mul_exp x hθ).sub_const
        (cexp (π * x * ((ξ / W : ℝ) : ℂ) * I))
      rw [sub_self] at hlim
      simpa only [norm_zero, zero_pow two_ne_zero] using (hlim.norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end Sampling

/-! ### Concrete checks and sharpness counterexamples -/

/-- Exact evaluation of the symmetric half-integer cardinal-sine sum at the boundary frequency:
`∑_{k = -N}^N sinc (π (1 / 2 - k)) (-1)^k = 2 / ((2 N + 1) π)`. -/
private theorem sum_Icc_sinc_half_sub_mul_neg_one_zpow (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (1 / 2 - k)) : ℂ) * (-1 : ℂ) ^ k =
      ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ) := by
  have hterm (k : ℤ) :
      (Real.sinc (π * (1 / 2 - k)) : ℂ) * (-1 : ℂ) ^ k =
        ((2 / ((1 - 2 * k : ℝ) * π) : ℝ) : ℂ) := by
    have hne : 1 - 2 * (k : ℝ) ≠ 0 := by
      have : (1 : ℤ) - 2 * k ≠ 0 := by omega
      exact_mod_cast this
    have harg : π * (1 / 2 - (k : ℝ)) = π / 2 - k * π := by ring
    have harg_ne : π * (1 / 2 - (k : ℝ)) ≠ 0 := by
      rw [show π * (1 / 2 - (k : ℝ)) = (1 - 2 * k) * π / 2 by ring]
      exact div_ne_zero (mul_ne_zero hne Real.pi_ne_zero) two_ne_zero
    rw [Real.sinc_of_ne_zero harg_ne, harg, Real.sin_sub_int_mul_pi, Real.sin_pi_div_two, mul_one]
    have hpow : (((-1 : ℝ) ^ k : ℝ) : ℂ) * (-1 : ℂ) ^ k = 1 := by
      rw [ofReal_zpow, ofReal_neg, ofReal_one, ← mul_zpow]
      norm_num
    rw [ofReal_div, div_mul_eq_mul_div, hpow]
    push_cast
    have hneC : (1 : ℂ) - 2 * k ≠ 0 := by exact_mod_cast hne
    have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  simp_rw [hterm]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_neg_succ, ih]
    have hd2 : (1 - 2 * ((N + 1 : ℕ) : ℝ)) * π = -((2 * (N : ℝ) + 1) * π) := by push_cast; ring
    have hd3 : (1 - 2 * (-((N + 1 : ℕ) : ℝ))) * π = (2 * ((N + 1 : ℕ) : ℝ) + 1) * π := by
      push_cast; ring
    simp only [Int.cast_natCast, Int.cast_neg, hd2, hd3, div_neg, ofReal_neg]
    ring

private theorem tendsto_two_div_odd_mul_pi :
    Tendsto (fun N : ℕ ↦ ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun N : ℕ ↦ 2 / ((2 * (N : ℝ) + 1) * π)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos)
  simpa only [Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hr

/-- Sharpness of `θ ∈ (-1, 1)` in `tendsto_sum_Icc_sinc_mul_exp`: at `x = 1 / 2` and the boundary
point `θ = 1`, the partial sums are `2 / ((2 N + 1) π)` and tend to `0 ≠ i = exp (π i / 2)`. -/
example :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (1 / 2 - k)) : ℂ) * cexp (π * k * 1 * I)) atTop
      (𝓝 (cexp (π * (1 / 2 : ℝ) * 1 * I))) := by
  have heq (N : ℕ) : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (1 / 2 - k)) : ℂ) * cexp (π * k * 1 * I) =
      ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ) := by
    rw [← sum_Icc_sinc_half_sub_mul_neg_one_zpow N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [show (π : ℂ) * k * 1 * I = ↑k * (π * I) by ring, Complex.exp_intCast_mul,
      Complex.exp_pi_mul_I]
  intro h
  simp_rw [heq] at h
  have hzero := tendsto_nhds_unique tendsto_two_div_odd_mul_pi h
  have hpi : cexp (π * ((1 / 2 : ℝ) : ℂ) * 1 * I) = I := by
    rw [show (π : ℂ) * ((1 / 2 : ℝ) : ℂ) * 1 * I = (π / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [hpi] at hzero
  exact I_ne_zero hzero.symm

/-- Sharpness of the open-band condition `spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0` in
`IsInnerStationary.tendsto_sum_sinc`: for the boundary tone `X t = exp (2 π i W t) • z` with
`W > 0` and `z ≠ 0`, the spectral measure is carried by the closed band `[-W, W]`, yet at
`α = 0, t = 1 / (4 W)` the sampling partial sums equal `(2 / ((2 N + 1) π)) • z → 0 ≠ i • z`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {W : ℝ} (hW : 0 < W)
    {z : E} (hz : z ≠ 0) :
    let X : ℝ → E := fun t ↦ cexp (2 * π * W * t * I) • z
    IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
      spectralMeasure X (Set.Icc (-W) W)ᶜ = 0 ∧
      (∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (1 / (4 * W) - 0) - k)) : ℂ) • X (0 + k / (2 * W)) =
        ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ) • z) ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (1 / (4 * W) - 0) - k)) : ℂ) • X (0 + k / (2 * W))) atTop
        (𝓝 (X (1 / (4 * W)))) := by
  intro X
  have hstat : IsInnerStationary ℂ X := isInnerStationary_exp_smul W z
  have hcont : ContinuousAt X 0 := (by unfold X; fun_prop : Continuous X).continuousAt
  have hclosed : spectralMeasure X (Set.Icc (-W) W)ᶜ = 0 := by
    rw [spectralMeasure_exp_smul, smul_apply, Measure.dirac_apply' _
      measurableSet_Icc.compl, Set.indicator_of_notMem (by simp [hW.le]), smul_zero]
  have hsum (N : ℕ) : ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * W * (1 / (4 * W) - 0) - k)) : ℂ) • X (0 + k / (2 * W)) =
      ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ) • z := by
    rw [← sum_Icc_sinc_half_sub_mul_neg_one_zpow N, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hhalf : 2 * W * (1 / (4 * W) - 0) = 1 / 2 := by field_simp [hW.ne']; ring
    have hexp : cexp (2 * π * W * ((0 + (k : ℝ) / (2 * W) : ℝ) : ℂ) * I) = (-1 : ℂ) ^ k := by
      have harg : 2 * (π : ℂ) * W * ((0 + (k : ℝ) / (2 * W) : ℝ) : ℂ) * I = ↑k * (π * I) := by
        have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW.ne'
        push_cast; field_simp; ring
      rw [harg, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    simp only [X, hhalf, hexp, smul_smul]
  refine ⟨hstat, hcont, hclosed, hsum, fun hlim ↦ ?_⟩
  simp_rw [hsum] at hlim
  have h0 : Tendsto (fun N : ℕ ↦ ((2 / ((2 * N + 1 : ℝ) * π) : ℝ) : ℂ) • z) atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_two_div_odd_mul_pi.smul_const z
  have hXval : X (1 / (4 * W)) = I • z := by
    have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.mpr hW.ne'
    have harg : 2 * (π : ℂ) * W * ((1 / (4 * W) : ℝ) : ℂ) * I = (π / 2 : ℂ) * I := by
      push_cast; field_simp; ring
    simp only [X, harg, Complex.exp_pi_div_two_mul_I]
  have hEq := tendsto_nhds_unique h0 hlim
  rw [hXval] at hEq
  exact (smul_ne_zero I_ne_zero hz) hEq.symm

/-- Sharpness of `IsInnerStationary ℂ X` in `IsInnerStationary.tendsto_sum_sinc`: a single point
spike at `t = 1 / 4` is continuous at `0` with vanishing spectral measure, yet every sample at
`k / 2` is `0`. -/
example :
    let X : ℝ → ℂ := fun t ↦ if t = 1 / 4 then 1 else 0
    ContinuousAt X 0 ∧ spectralMeasure X (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))) atTop
        (𝓝 (X (1 / 4))) := by
  intro X
  have hcont : ContinuousAt X 0 := by
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    exact (ite_eq_right ht.ne).symm
  have hμ : spectralMeasure X = 0 := by
    have h0 : (0 : Measure ℝ) = spectralMeasure X := Measure.eq_spectralMeasure 0 fun τ ↦ by
      simp [autocov_def, X]
    exact h0.symm
  have hsample (k : ℤ) : X (0 + (k : ℝ) / (2 * 1)) = 0 := by
    have hne : (0 : ℝ) + (k : ℝ) / (2 * 1) ≠ 1 / 4 := fun h ↦ by
      have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
      omega
    simp only [X, ite_eq_right hne]
  refine ⟨hcont, by simp [hμ], fun hlim ↦ ?_⟩
  simp only [hsample, smul_zero, Finset.sum_const_zero] at hlim
  have hEq := tendsto_nhds_unique tendsto_const_nhds hlim
  simp [X] at hEq

/-- Sharpness of `ContinuousAt X 0` in `IsInnerStationary.tendsto_sum_sinc`: the orthonormal
family `t ↦ δ_t` in `ℓ²(ℝ)` is stationary with vanishing spectral measure (its autocovariance is
discontinuous), yet `X (1 / 4)` is orthogonal to every sample `X (k / 2)`. -/
example :
    let X : ℝ → lp (fun _ : ℝ ↦ ℂ) 2 := fun t ↦ lp.single 2 t (1 : ℂ)
    IsInnerStationary ℂ X ∧ spectralMeasure X (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))) atTop
        (𝓝 (X (1 / 4))) := by
  intro X
  have hinner (s t : ℝ) : ⟪X s, X t⟫_ℂ = if s = t then 1 else 0 := by
    simp only [X, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs with h <;> simp
  have hstat : IsInnerStationary ℂ X := isInnerStationary_iff.mpr fun s t ↦ by
    rw [hinner, hinner]
    have : s = t ↔ (0 : ℝ) = t - s := by constructor <;> intro h <;> linarith
    simp [this]
  have hμ : spectralMeasure X = 0 := by
    rw [spectralMeasure_def]
    refine bochnerMeasure_eq_zero_of_not fun ⟨hcont, _⟩ ↦ ?_
    have h0 : Tendsto (fun n : ℕ ↦ autocov X (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (autocov X (-0))) :=
      (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hval (n : ℕ) : autocov X (-(1 / ((n : ℝ) + 1))) = 0 := by
      have hne : (0 : ℝ) ≠ -(1 / ((n : ℝ) + 1)) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [autocov_def, hinner, ite_eq_right hne]
    simp_rw [hval] at h0
    have hEq := tendsto_nhds_unique tendsto_const_nhds h0
    rw [neg_zero, autocov_def, hinner, ite_eq_left rfl] at hEq
    exact zero_ne_one hEq
  refine ⟨hstat, by simp [hμ], fun hlim ↦ ?_⟩
  have horth (N : ℕ) : ⟪X (1 / 4), ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (2 * 1 * (1 / 4 - 0) - k)) : ℂ) • X (0 + k / (2 * 1))⟫_ℂ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (1 / 4 : ℝ) ≠ 0 + (k : ℝ) / (2 * 1) := fun h ↦ by
      have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) = 1)
      omega
    rw [inner_smul_right, hinner, ite_eq_right hne, mul_zero]
  have hproj := ((innerSL ℂ (X (1 / 4))).continuous.tendsto _).comp hlim
  simp only [Function.comp_def, innerSL_apply_apply, horth] at hproj
  have hEq := tendsto_nhds_unique tendsto_const_nhds hproj
  rw [hinner, ite_eq_left rfl] at hEq
  exact zero_ne_one hEq

/-- Positive check: any tone `t ↦ exp (2 π i ν t) • z` with frequency `|ν| < W` lies in the open
band `(-W, W)` and is reconstructed by `IsInnerStationary.tendsto_sum_sinc`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {W ν : ℝ} (hν : |ν| < W)
    (z : E) (α t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) •
          (cexp (2 * π * ν * ((α + k / (2 * W) : ℝ) : ℂ) * I) • z)) atTop
      (𝓝 (cexp (2 * π * ν * t * I) • z)) := by
  let X : ℝ → E := fun s ↦ cexp (2 * π * ν * s * I) • z
  have hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0 := by
    rw [spectralMeasure_exp_smul, smul_apply, Measure.dirac_apply' _
      measurableSet_Ioo.compl, Set.indicator_of_notMem, smul_zero]
    simp [abs_lt.mp hν]
  exact (isInnerStationary_exp_smul ν z).tendsto_sum_sinc
    (by unfold X; fun_prop : Continuous X).continuousAt hband α t

/-- Positive check: the exponential family `t ↦ (ξ ↦ exp (2 π i t ξ))` in `L²` of Lebesgue measure
restricted to `(-W, W)` has autocovariance `2 W sinc (2 π W τ)` and is reconstructed by
`IsInnerStationary.tendsto_sum_sinc`. -/
example {W : ℝ} (hW : 0 < W) (α t : ℝ) :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (-W) W)
    let _ : IsFiniteMeasure μ := ⟨by simp⟩
    let X : ℝ → Lp ℂ 2 μ := fun s ↦ μ.expLp (2 * π * s)
    (∀ τ : ℝ, autocov X τ = ((2 * W * Real.sinc (2 * π * W * τ) : ℝ) : ℂ)) ∧
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          (Real.sinc (π * (2 * W * (t - α) - k)) : ℂ) • X (α + k / (2 * W))) atTop
        (𝓝 (X t)) := by
  intro μ _ X
  have hstat : IsInnerStationary ℂ X := μ.isInnerStationary_expLp
  have hcov (τ : ℝ) : autocov X τ = ((2 * W * Real.sinc (2 * π * W * τ) : ℝ) : ℂ) := by
    rw [autocov_def, Measure.inner_expLp_two_pi_mul, sub_zero]
    dsimp only [μ]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rcases eq_or_ne (2 * π * τ) 0 with h0 | h0
    · have hτ : τ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exfalso; exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) h
        · exact h
      simp [hτ]; ring
    · have hsub := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ cexp (u * I)) h0
        (a := -W) (b := W)
      have harg (ξ : ℝ) : 2 * (π : ℂ) * ξ * τ * I = (((2 * π * τ) * ξ : ℝ) : ℂ) * I := by
        push_cast; ring
      simp_rw [harg]
      rw [mul_neg, integral_exp_mul_I_eq_sinc, eq_inv_smul_iff₀ h0, Complex.real_smul] at hsub
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr h0)
      rw [hsub, show 2 * π * τ * W = 2 * π * W * τ by ring]
      push_cast; ring
  have hcont : ContinuousAt X 0 := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun s : ℝ ↦ ‖X s - X 0‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have hnorm (s : ℝ) : ‖X s - X 0‖ ^ 2 = 2 * (2 * W - 2 * W * Real.sinc (2 * π * W * s)) := by
        rw [norm_sub_sq (𝕜 := ℂ), hstat.norm_apply_eq s, ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← autocov_def, hstat.inner_eq_autocov, zero_sub, hcov 0, hcov (-s)]
        simp [Real.sinc_neg]; ring
      simp_rw [hnorm]
      have hc : Continuous (fun s : ℝ ↦ 2 * (2 * W - 2 * W * Real.sinc (2 * π * W * s))) := by
        fun_prop
      simpa using hc.tendsto 0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hband : spectralMeasure X (Set.Ioo (-W) W)ᶜ = 0 := by
    rw [μ.spectralMeasure_expLp, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.compl_inter_self, measure_empty]
  exact ⟨hcov, hstat.tendsto_sum_sinc hcont hband α t⟩

end TauCeti
