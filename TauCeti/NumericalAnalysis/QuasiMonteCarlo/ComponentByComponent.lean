/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.LatticeRule
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.MeanInequalities.RpowTsum
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.LinearCongruence

/-!
# Component-by-component construction of lattice rules

The squared shift-averaged worst-case error of the rank-one lattice rule with `n` points and
generating vector `z` in the unanchored weighted Sobolev space is `TauCeti.latticeCriterion n γ z`.
The component-by-component construction takes `z₁ = 1` and then chooses the components one after the
other among the residues prime to `n`, each time minimizing the criterion in the dimension reached
so far. For every `λ ∈ (1/2, 1]` the result satisfies

`latticeCriterion n γ z ≤ (φ(n)⁻¹ ∑_{u ≠ ∅} |γ_u| ^ λ c_λ ^ |u|) ^ (1 / λ)`,
`c_λ = 2 ζ(2 λ) / (2 π²) ^ λ`.

For product weights with `∑ⱼ |γ_j| ^ (1 / (2 - 2 δ)) < ∞`, the error is therefore
`O(n ^ (-1 + δ))` over the primes `n`, with a constant that does not depend on the dimension.

The proof is by induction on the dimension. The Fourier series
`B₂(x) = ∑_{h ≠ 0} exp(2 π i h x) / (2 π² h²)` writes every term of the criterion as a sum of
products of nonnegative coefficients over `ℤ / n`. The minimal value is at most the average over the
units of `ℤ / n`, taken after raising to the power `λ`, which is subadditive; the average of the
coefficients is estimated by the number `gcd(a, n)` of solutions of a linear congruence `a w = b`.
The first component does not matter, since the first criterion is the same for all units.

## Main definitions

* `TauCeti.truncateWeights γ r`: the weights `γ_u` of the sets `u` of the first `r` coordinates, and
  `0` for the other sets.
* `TauCeti.IsCBC n γ z`: `z` is a generating vector of the component-by-component construction.
* `TauCeti.cbcConstant`: the constant `c_λ`.

## Main results

* `TauCeti.cbcConstant_one`: `c_1 = 1/6`.
* `TauCeti.latticeCriterion_truncateWeights_congr`: the criterion for weights truncated at `r`
  depends only on the first `r` components.
* `TauCeti.exists_isCBC`: the construction can be carried out for `n ≥ 2`.
* `TauCeti.latticeCriterion_le_of_isCBC`: the error bound for general weights.
* `TauCeti.sqrt_latticeCriterion_le_of_isCBC`, `TauCeti.sqrt_latticeCriterion_le_of_prime`: the
  bound for product weights, for all `n` and for prime `n`.
* `TauCeti.exists_sqrt_latticeCriterion_le_totient_rate`,
  `TauCeti.exists_sqrt_latticeCriterion_le_rate`: the dimension-independent rates
  `φ(n) ^ (-1 + δ)`, and `n ^ (-1 + δ)` for prime `n`.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Algorithm 5.6 and (5.14), p. 199, and Theorem 5.8, (5.18),
  p. 202.
-/

public section

open Finset
open scoped ENNReal NNReal Real

namespace TauCeti

variable {s n : ℕ}

/-! ### The construction -/

/-- The weights restricted to the first `r` coordinates: `γ_u` if every element of `u` is less than
`r`, and `0` otherwise. -/
def truncateWeights (γ : Finset (Fin s) → ℝ) (r : ℕ) : Finset (Fin s) → ℝ :=
  fun u ↦ if ∀ j ∈ u, j.val < r then γ u else 0

/-- The defining formula of the truncated weights. -/
theorem truncateWeights_apply (γ : Finset (Fin s) → ℝ) (r : ℕ) (u : Finset (Fin s)) :
    truncateWeights γ r u = if ∀ j ∈ u, j.val < r then γ u else 0 := (rfl)

/-- Truncation at `r ≥ s` does not change the weights. -/
theorem truncateWeights_of_le (γ : Finset (Fin s) → ℝ) {r : ℕ} (hr : s ≤ r) :
    truncateWeights γ r = γ :=
  funext fun u ↦ by rw [truncateWeights_apply, ite_eq_left fun j _ ↦ j.isLt.trans_le hr]

/-- `z` is a generating vector of the component-by-component construction for `n` points and the
weights `γ`: every component is in `{1, …, n - 1}` and prime to `n`, the first one is `1`, and every
other one minimizes the criterion in its dimension among these numbers, the earlier components being
fixed. Every minimizer is allowed at a tie. -/
def IsCBC (n : ℕ) (γ : Finset (Fin s) → ℝ) (z : Fin s → ℕ) : Prop :=
  (∀ j, 1 ≤ z j ∧ z j < n ∧ (z j).Coprime n) ∧ (∀ j : Fin s, j.val = 0 → z j = 1) ∧
    ∀ j : Fin s, 0 < j.val → ∀ w : ℕ, 1 ≤ w → w < n → w.Coprime n →
      latticeCriterion n (truncateWeights γ (j.val + 1)) z ≤
        latticeCriterion n (truncateWeights γ (j.val + 1)) (Function.update z j w)

/-- The defining condition of `IsCBC`. -/
theorem isCBC_iff {γ : Finset (Fin s) → ℝ} {z : Fin s → ℕ} : IsCBC n γ z ↔
    (∀ j, 1 ≤ z j ∧ z j < n ∧ (z j).Coprime n) ∧ (∀ j : Fin s, j.val = 0 → z j = 1) ∧
      ∀ j : Fin s, 0 < j.val → ∀ w : ℕ, 1 ≤ w → w < n → w.Coprime n →
        latticeCriterion n (truncateWeights γ (j.val + 1)) z ≤
          latticeCriterion n (truncateWeights γ (j.val + 1)) (Function.update z j w) :=
  .rfl

/-- The constant `2 ζ(2 λ) / (2 π²) ^ λ` of the component-by-component error bound, with
`ζ(2 λ) = ∑_{k ≥ 1} k ^ (-2 λ)`. For `λ ≤ 1/2` the series diverges and the value is `0`. -/
noncomputable def cbcConstant (lam : ℝ) : ℝ :=
  2 * (∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * lam)) / (2 * π ^ 2) ^ lam

/-- The defining formula of `cbcConstant`. -/
theorem cbcConstant_def (lam : ℝ) :
    cbcConstant lam = 2 * (∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * lam)) / (2 * π ^ 2) ^ lam := (rfl)

/-- The constant of the error bound is nonnegative. -/
theorem cbcConstant_nonneg (lam : ℝ) : 0 ≤ cbcConstant lam := by
  rw [cbcConstant_def]
  positivity

/-- At `λ = 1` the constant is `2 ζ(2) / (2 π²) = 1/6`. -/
theorem cbcConstant_one : cbcConstant 1 = 1 / 6 := by
  have h : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * (1 : ℝ)) = π ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq, hasSum_zeta_two.summable.tsum_eq_zero_add]
    simp only [mul_one, Real.rpow_neg_ofNat]
    norm_num
  rw [cbcConstant_def, h, Real.rpow_one]
  field_simp

/-- The criterion for weights truncated at `r` depends only on the first `r` components. -/
theorem latticeCriterion_truncateWeights_congr (γ : Finset (Fin s) → ℝ) {r : ℕ}
    {z z' : Fin s → ℕ} (h : ∀ j : Fin s, j.val < r → z j = z' j) :
    latticeCriterion n (truncateWeights γ r) z = latticeCriterion n (truncateWeights γ r) z' := by
  simp only [latticeCriterion_def, truncateWeights_apply]
  refine sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · congr 2
    exact sum_congr rfl fun k _ ↦ prod_congr rfl fun j hj ↦ by rw [h j (hu j hj)]
  · simp

/-- **The component-by-component construction can be carried out** for every number `n ≥ 2` of
points, every dimension and all weights. -/
theorem exists_isCBC (hn : 2 ≤ n) (γ : Finset (Fin s) → ℝ) : ∃ z : Fin s → ℕ, IsCBC n γ z := by
  -- Construct the first `r` components, the others being `1`.
  suffices h : ∀ r : ℕ, ∃ z : Fin s → ℕ, (∀ j, 1 ≤ z j ∧ z j < n ∧ (z j).Coprime n) ∧
      (∀ j : Fin s, j.val = 0 → z j = 1) ∧
        ∀ j : Fin s, 0 < j.val → j.val < r → ∀ w : ℕ, 1 ≤ w → w < n → w.Coprime n →
          latticeCriterion n (truncateWeights γ (j.val + 1)) z ≤
            latticeCriterion n (truncateWeights γ (j.val + 1)) (Function.update z j w) by
    obtain ⟨z, h1, h2, h3⟩ := h s
    exact ⟨z, h1, h2, fun j hj ↦ h3 j hj j.isLt⟩
  intro r
  induction r with
  | zero => exact ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hn, Nat.coprime_one_left n⟩, fun _ _ ↦ rfl,
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    by_cases hr : 0 < r ∧ r < s
    swap
    · exact ⟨z, h1, h2, fun j hj hjr ↦ h3 j hj (by have := j.isLt; lia)⟩
    let i : Fin s := ⟨r, hr.2⟩
    obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image {w ∈ range n | 1 ≤ w ∧ w.Coprime n}
      (fun w ↦ latticeCriterion n (truncateWeights γ (r + 1)) (Function.update z i w))
      ⟨1, by simp [Nat.lt_of_succ_le hn]⟩
    simp only [mem_filter, mem_range] at hw₀ hmin
    refine ⟨Function.update z i w₀, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj hjr w hw1 hwn hwc ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · simpa using ⟨hw₀.2.1, hw₀.1, hw₀.2.2⟩
      · simpa [hji] using h1 j
    · have hji : j ≠ i := fun h ↦ hr.1.ne' (by rw [← hj, h])
      simpa [hji] using h2 j hj
    · rcases (Nat.lt_succ_iff.1 hjr).eq_or_lt with hjr | hjr
      · obtain rfl : j = i := Fin.ext hjr
        rw [Function.update_idem]
        exact hmin w ⟨hwn, hw1, hwc⟩
      · -- An earlier component: its criterion does not see the component `i`.
        have hij (y : Fin s → ℕ) (k : Fin s) (hk : k.val < j.val + 1) :
            Function.update y i w₀ k = y k :=
          Function.update_of_ne (fun h ↦ by simp [h, i] at hk; lia) _ _
        have hji : j ≠ i := fun h ↦ hjr.ne (congrArg Fin.val h)
        rw [Function.update_comm hji.symm, latticeCriterion_truncateWeights_congr γ (hij z),
          latticeCriterion_truncateWeights_congr γ (hij _)]
        exact h3 j hj hjr w hw1 hwn hwc

/-! ### The Fourier coefficients of `B₂` -/

/-- The Fourier coefficients of `B₂`. -/
private noncomputable def coeffTwo (h : ℤ) : ℝ≥0 := Real.toNNReal (1 / (2 * π ^ 2 * h ^ 2))

private theorem coe_coeffTwo (h : ℤ) : (coeffTwo h : ℝ) = 1 / (2 * π ^ 2 * h ^ 2) :=
  Real.coe_toNNReal _ (by positivity)

/-- The powers of the Fourier coefficients of `B₂`. -/
private theorem coeffTwo_rpow {lam : ℝ} (hlam : 0 < lam) (h : ℤ) :
    (coeffTwo h : ℝ) ^ lam = |(h : ℝ)| ^ (-(2 * lam)) / (2 * π ^ 2) ^ lam := by
  rw [coe_coeffTwo]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hlam.ne', Real.zero_rpow (neg_ne_zero.2 (mul_pos two_pos hlam).ne')]
  · rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← sq_abs (h : ℝ), ← Real.rpow_natCast |(h : ℝ)|, ← Real.rpow_mul (abs_nonneg _),
      Real.rpow_neg (abs_nonneg _)]
    push_cast
    field_simp

/-- The powers of the Fourier coefficients of `B₂` have the sum `cbcConstant λ`. -/
private theorem hasSum_coeffTwo_rpow {lam : ℝ} (hlam : 1 / 2 < lam) :
    HasSum (fun h : ℤ ↦ (coeffTwo h : ℝ) ^ lam) (cbcConstant lam) := by
  have hs' : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 * lam) := by
    have := (Real.summable_nat_rpow.2 (by linarith : -2 * lam < -1))
    simpa using (summable_nat_add_iff 1).2 this
  have h1 : HasSum (fun k : ℕ ↦ |((k : ℤ) : ℝ)| ^ (-(2 * lam)))
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * lam)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [Real.zero_rpow (by linarith : -(2 * lam) ≠ 0), abs_of_nonneg, add_nonneg] using
      hs'.hasSum
  have h2 : HasSum (fun k : ℕ ↦ |((-((k : ℤ) + 1) : ℤ) : ℝ)| ^ (-(2 * lam)))
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 * lam)) := by
    convert hs'.hasSum using 2 with k
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity), neg_mul]
  have h := (HasSum.of_nat_of_neg_add_one (f := fun h : ℤ ↦ |(h : ℝ)| ^ (-(2 * lam))) h1 h2)
  convert h.div_const ((2 * π ^ 2) ^ lam) using 2 with k
  · exact coeffTwo_rpow (by linarith) k
  · rw [cbcConstant_def]
    ring

/-- The sum of the powers of the Fourier coefficients of `B₂`, in `ℝ≥0∞`. -/
private theorem tsum_coeffTwo_rpow {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∑' h : ℤ, (coeffTwo h : ℝ≥0∞) ^ lam = ENNReal.ofReal (cbcConstant lam) := by
  have h := hasSum_coeffTwo_rpow hlam
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable]
  refine tsum_congr fun k ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ENNReal.ofReal_coe_nnreal]

private theorem summable_coeffTwo : Summable coeffTwo := by
  have := (hasSum_coeffTwo_rpow (lam := 1) (by norm_num)).summable
  simp only [Real.rpow_one] at this
  exact_mod_cast this

/-- The Fourier coefficients of `B₂` on `ℤ / n`. -/
private noncomputable def coeffMod (a : ZMod n) : ℝ≥0 :=
  ∑' h : ℤ, if (h : ZMod n) = a then coeffTwo h else 0

private theorem summable_ite_coeffTwo (a : ZMod n) :
    Summable fun h : ℤ ↦ if (h : ZMod n) = a then coeffTwo h else 0 :=
  NNReal.summable_of_le (fun h ↦ by split_ifs <;> simp) summable_coeffTwo

/-- `B₂({m / n})` is a trigonometric sum on `ℤ / n` with the coefficients `coeffMod`. -/
private theorem bernoulliTwo_fract [NeZero n] (m : ℤ) :
    ((bernoulliTwo (Int.fract ((m : ℝ) / n)) : ℝ) : ℂ) =
      ∑ a : ZMod n, ((coeffMod a : ℝ) : ℂ) * ZMod.stdAddChar (a * (m : ZMod n)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun le_rfl
    (x := Int.fract ((m : ℝ) / n)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).div_const
      (2 * (π : ℂ) ^ 2)
  have hterm (h : ℤ) : 1 / (h : ℂ) ^ 2 *
      AddCircle.fourier h ((Int.fract ((m : ℝ) / n) : ℝ) : UnitAddCircle) / (2 * (π : ℂ) ^ 2) =
        ((coeffTwo h : ℝ) : ℂ) * ZMod.stdAddChar ((h : ZMod n) * (m : ZMod n)) := by
    rw [← Int.cast_mul, ZMod.stdAddChar_coe, coe_coeffTwo, AddCircle.fourier_coe_apply]
    have : Complex.exp (2 * π * Complex.I * h * (Int.fract ((m : ℝ) / n) : ℝ) / (1 : ℝ)) =
        Complex.exp (2 * π * Complex.I * (h * m : ℤ) / n) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(h * ⌊(m : ℝ) / n⌋), ?_⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    rw [this]
    push_cast
    field_simp
  have hval : -(2 * (π : ℂ) * Complex.I) ^ 2 / (2).factorial *
      bernoulliFun 2 (Int.fract ((m : ℝ) / n)) / (2 * (π : ℂ) ^ 2) =
        (bernoulliTwo (Int.fract ((m : ℝ) / n)) : ℝ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [bernoulliTwo_eq_bernoulliFun, mul_pow, Complex.I_sq]
    norm_num [Nat.factorial]
    field_simp
  rw [hval] at h
  simp only [hterm] at h
  refine h.unique ?_
  -- group the terms by the residue of `h`
  have hg (a : ZMod n) : HasSum (fun h : ℤ ↦ if (h : ZMod n) = a then
      ((coeffTwo h : ℝ) : ℂ) * ZMod.stdAddChar ((h : ZMod n) * (m : ZMod n)) else 0)
      (((coeffMod a : ℝ) : ℂ) * ZMod.stdAddChar (a * (m : ZMod n))) := by
    have h1 : HasSum (fun h : ℤ ↦ (((if (h : ZMod n) = a then coeffTwo h else 0 : ℝ≥0) : ℝ) : ℂ))
        ((coeffMod a : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.2 (NNReal.hasSum_coe.2 (summable_ite_coeffTwo a).hasSum)
    convert h1.mul_right (ZMod.stdAddChar (a * (m : ZMod n))) using 2 with h
    split_ifs with hh
    · rw [hh]
    · simp
  have := hasSum_sum (s := univ) fun a _ ↦ hg a
  simpa using this

/-- The powers of `coeffMod a` are at most the sums of the powers. -/
private theorem coeffMod_rpow_le (a : ZMod n) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (coeffMod a : ℝ≥0∞) ^ lam ≤
      ∑' h : ℤ, if (h : ZMod n) = a then (coeffTwo h : ℝ≥0∞) ^ lam else 0 := by
  rw [coeffMod, ENNReal.coe_tsum (summable_ite_coeffTwo a)]
  refine (ENNReal.rpow_tsum_le_tsum_rpow _ h0 h1).trans_eq (tsum_congr fun h ↦ ?_)
  split_ifs <;> simp [h0]

/-- The sum of the powers of the coefficients of `B₂` on `ℤ / n`. -/
private theorem sum_coeffMod_rpow_le [NeZero n] {lam : ℝ} (hlam : 1 / 2 < lam) (h1 : lam ≤ 1) :
    ∑ a : ZMod n, (coeffMod a : ℝ≥0∞) ^ lam ≤ ENNReal.ofReal (cbcConstant lam) := by
  calc _ ≤ ∑ a : ZMod n, ∑' h : ℤ, if (h : ZMod n) = a then (coeffTwo h : ℝ≥0∞) ^ lam else 0 :=
        sum_le_sum fun a _ ↦ coeffMod_rpow_le a (by linarith) h1
    _ = ∑' h : ℤ, (coeffTwo h : ℝ≥0∞) ^ lam := by
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        simp
    _ = _ := tsum_coeffTwo_rpow hlam

/-- Among the multiples of `d`, the powers of the Fourier coefficients of `B₂` are smaller by a
factor `d ^ (2 λ) ≥ d`. -/
private theorem natCast_mul_coeffTwo_rpow_le {d : ℕ} (hd : 0 < d) {lam : ℝ} (hlam : 1 / 2 < lam)
    (m : ℤ) : (d : ℝ≥0∞) * (coeffTwo (d * m) : ℝ≥0∞) ^ lam ≤ (coeffTwo m : ℝ≥0∞) ^ lam := by
  have h0 : 0 < lam := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have key : (d : ℝ) * (coeffTwo (d * m) : ℝ) ^ lam ≤ (coeffTwo m : ℝ) ^ lam := by
    rw [coeffTwo_rpow h0, coeffTwo_rpow h0]
    push_cast
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (by positivity),
      ← mul_div_assoc, ← mul_assoc]
    gcongr
    refine mul_le_of_le_one_left (by positivity) ?_
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
  rw [← ENNReal.coe_rpow_of_nonneg _ h0.le, ← ENNReal.coe_rpow_of_nonneg _ h0.le,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact_mod_cast key

/-- The powers of the coefficients of `B₂` on `ℤ / n`, summed over the products of a residue `a`
with the units, have the same bound: each multiple of `gcd(a, n)` is reached at most `gcd(a, n)`
times. -/
private theorem sum_units_coeffMod_rpow_le [NeZero n] (a : ZMod n) {lam : ℝ} (hlam : 1 / 2 < lam)
    (h1 : lam ≤ 1) :
    ∑ w : (ZMod n)ˣ, (coeffMod (a * (w : ZMod n)) : ℝ≥0∞) ^ lam ≤
      ENNReal.ofReal (cbcConstant lam) := by
  classical
  set d := a.val.gcd n
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have h0 : 0 < lam := by linarith
  calc ∑ w : (ZMod n)ˣ, (coeffMod (a * (w : ZMod n)) : ℝ≥0∞) ^ lam
      ≤ ∑ x : ZMod n, (coeffMod (a * x) : ℝ≥0∞) ^ lam := by
        rw [← sum_image (g := ((↑) : (ZMod n)ˣ → ZMod n))
          (f := fun x ↦ (coeffMod (a * x) : ℝ≥0∞) ^ lam) (Units.val_injective.injOn)]
        exact sum_le_sum_of_subset (subset_univ _)
    _ ≤ ∑ x : ZMod n, ∑' h : ℤ, if (h : ZMod n) = a * x then (coeffTwo h : ℝ≥0∞) ^ lam else 0 :=
        sum_le_sum fun x _ ↦ coeffMod_rpow_le _ h0 h1
    _ = ∑' h : ℤ, (#{x : ZMod n | a * x = h} : ℝ≥0∞) * (coeffTwo h : ℝ≥0∞) ^ lam := by
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        refine tsum_congr fun h ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        simp only [eq_comm]
    _ = ∑' h : ℤ, if (d : ℤ) ∣ h then (d : ℝ≥0∞) * (coeffTwo h : ℝ≥0∞) ^ lam else 0 := by
        refine tsum_congr fun h ↦ ?_
        rw [ZMod.card_filter_mul_eq,
          if_congr (ZMod.dvd_val_intCast_iff (Nat.gcd_dvd_right _ _) h) rfl rfl]
        split_ifs
        · rfl
        · rw [Nat.cast_zero, zero_mul]
    _ = ∑' m : ℤ, (d : ℝ≥0∞) * (coeffTwo (d * m) : ℝ≥0∞) ^ lam := by
        have hinj : Function.Injective fun m : ℤ ↦ (d : ℤ) * m :=
          mul_right_injective₀ (by exact_mod_cast hd.ne')
        rw [← hinj.tsum_eq (f := fun h : ℤ ↦
          if (d : ℤ) ∣ h then (d : ℝ≥0∞) * (coeffTwo h : ℝ≥0∞) ^ lam else 0)]
        · simp
        · intro h hh
          by_contra hr
          refine hh (ite_eq_right fun ⟨m, hm⟩ ↦ hr ⟨m, hm.symm⟩)
    _ ≤ ∑' m : ℤ, (coeffTwo m : ℝ≥0∞) ^ lam := by
        exact tsum_le_tsum fun m ↦ natCast_mul_coeffTwo_rpow_le hd hlam m
    _ = _ := tsum_coeffTwo_rpow hlam

/-! ### The terms of the criterion -/

/-- The mean over a period of a trigonometric sum on `ℤ / n` is its coefficient at `0`. -/
private theorem mean_sum_stdAddChar [NeZero n] (p : ZMod n → ℂ) :
    (∑ k ∈ range n, ∑ a : ZMod n, p a * ZMod.stdAddChar (a * (k : ZMod n))) / n = p 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h (a : ZMod n) : ∑ k ∈ range n, (ZMod.stdAddChar (a * (k : ZMod n)) : ℂ) =
      if a = 0 then (n : ℂ) else 0 := by
    rw [← ZMod.sum_val_eq_sum_range fun k ↦ (ZMod.stdAddChar (a * (k : ZMod n)) : ℂ)]
    simpa [mul_comm] using AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar n)
  rw [sum_comm]
  simp [← mul_sum, h, hn]

/-- The product of the `B₂({k zᵢ / n})` over a finite set is a trigonometric sum in `k` with
nonnegative coefficients, whose `λ`-th powers have sum at most `cbcConstant λ ^ #v`. -/
private theorem exists_prod_bernoulliTwo_eq [NeZero n] {ι : Type*} (v : Finset ι) (z : ι → ℕ)
    {lam : ℝ} (hlam : 1 / 2 < lam) (h1 : lam ≤ 1) :
    ∃ p : ZMod n → ℝ≥0, (∀ k : ℕ,
      ((∏ i ∈ v, bernoulliTwo (Int.fract ((k : ℝ) * z i / n)) : ℝ) : ℂ) =
      ∑ a : ZMod n, ((p a : ℝ) : ℂ) * ZMod.stdAddChar (a * (k : ZMod n))) ∧
        ∑ a : ZMod n, (p a : ℝ≥0∞) ^ lam ≤ ENNReal.ofReal (cbcConstant lam) ^ #v := by
  classical
  have h0 : 0 < lam := by linarith
  induction v using Finset.induction_on with
  | empty =>
    refine ⟨Pi.single 0 1, fun k ↦ ?_, ?_⟩
    · simp [Pi.single_apply, apply_ite, ite_mul]
    · simp [Pi.single_apply, apply_ite, ite_pow, h0]
  | insert i v hi ih =>
    obtain ⟨p, hp, hps⟩ := ih
    refine ⟨fun a ↦ ∑ b, coeffMod b * p (a - b * (z i : ZMod n)), fun k ↦ ?_, ?_⟩
    · have hb := bernoulliTwo_fract (n := n) ((k : ℤ) * z i)
      push_cast at hb
      rw [prod_insert hi, Complex.ofReal_mul, hp k, hb, sum_mul]
      push_cast
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_sum, ← (Equiv.subRight (b * (z i : ZMod n))).sum_comp]
      refine sum_congr rfl fun a _ ↦ ?_
      have : a * (k : ZMod n) = b * ((k : ZMod n) * z i) + (a - b * z i) * k := by ring
      rw [this, AddChar.map_add_eq_mul, Equiv.subRight_apply]
      ring
    · calc ∑ a, ((∑ b, coeffMod b * p (a - b * (z i : ZMod n)) : ℝ≥0) : ℝ≥0∞) ^ lam
          ≤ ∑ a, ∑ b, (coeffMod b : ℝ≥0∞) ^ lam * (p (a - b * (z i : ZMod n)) : ℝ≥0∞) ^ lam := by
            refine sum_le_sum fun a _ ↦ ?_
            push_cast
            refine (ENNReal.rpow_sum_le_sum_rpow _ _ h0 h1).trans_eq (sum_congr rfl fun b _ ↦ ?_)
            exact ENNReal.mul_rpow_of_nonneg _ _ h0.le
        _ = (∑ b : ZMod n, (coeffMod b : ℝ≥0∞) ^ lam) * ∑ a, (p a : ℝ≥0∞) ^ lam := by
            rw [sum_comm, sum_mul]
            refine sum_congr rfl fun b _ ↦ ?_
            rw [← mul_sum]
            congr 1
            exact (Equiv.subRight (b * (z i : ZMod n))).sum_comp fun a ↦ (p a : ℝ≥0∞) ^ lam
        _ ≤ _ := by
            rw [card_insert_of_notMem hi, pow_succ']
            gcongr
            exact sum_coeffMod_rpow_le hlam h1

/-- The term of the set `u` in the lattice criterion. -/
private noncomputable def latticeTerm {ι : Type*} (n : ℕ) (z : ι → ℕ) (u : Finset ι) : ℝ :=
  (∑ k ∈ range n, ∏ j ∈ u, bernoulliTwo (Int.fract ((k : ℝ) * z j / n))) / n

private theorem latticeTerm_congr {ι : Type*} {z z' : ι → ℕ} {u : Finset ι}
    (h : ∀ j ∈ u, z j = z' j) : latticeTerm n z u = latticeTerm n z' u := by
  rw [latticeTerm, latticeTerm]
  congr 1
  exact sum_congr rfl fun k _ ↦ prod_congr rfl fun j hj ↦ by rw [h j hj]

/-- The terms of the criterion are nonnegative. -/
private theorem latticeTerm_nonneg [NeZero n] {ι : Type*} (z : ι → ℕ) (u : Finset ι) :
    0 ≤ latticeTerm n z u := by
  obtain ⟨p, hp, -⟩ := exists_prod_bernoulliTwo_eq (n := n) u z (lam := 1) (by norm_num) le_rfl
  have h : ((latticeTerm n z u : ℝ) : ℂ) = ((p 0 : ℝ) : ℂ) := by
    rw [← mean_sum_stdAddChar fun a ↦ ((p a : ℝ) : ℂ), latticeTerm]
    simp only [← hp]
    push_cast
    rfl
  rw [Complex.ofReal_inj.1 h]
  exact (p 0).coe_nonneg

/-- The term of `{j}` is the same for all units `z j`. -/
private theorem latticeTerm_singleton [NeZero n] {ι : Type*} (z : ι → ℕ) (j : ι)
    (hz : (z j).Coprime n) :
    latticeTerm n z {j} = coeffMod (0 : ZMod n) := by
  have h : ((latticeTerm n z {j} : ℝ) : ℂ) = ((coeffMod (0 : ZMod n) : ℝ) : ℂ) := by
    have hu := (ZMod.isUnit_iff_coprime (z j) n).2 hz
    obtain ⟨w, hw⟩ := hu
    have := mean_sum_stdAddChar fun a : ZMod n ↦ ((coeffMod (a * (↑w⁻¹ : ZMod n)) : ℝ) : ℂ)
    rw [zero_mul] at this
    rw [← this, latticeTerm]
    push_cast
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    have hb := bernoulliTwo_fract (n := n) ((k : ℤ) * z j)
    push_cast at hb
    rw [prod_singleton, hb]
    refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) (Equiv.sum_comp (Units.mulRight w) _)
    rw [Units.mulRight_apply, Units.mul_inv_cancel_right, ← hw, mul_assoc, mul_comm (k : ZMod n)]
  exact Complex.ofReal_inj.1 h

/-- The term of a set `u ∋ j` as a function of the component `j`, for a unit `w` modulo `n`. Here
`p` are the coefficients of the product over the other elements of `u`. -/
private theorem latticeTerm_update_eq [NeZero n] {ι : Type*} [DecidableEq ι] (z : ι → ℕ) {j : ι}
    {u : Finset ι} (hj : j ∈ u) (p : ZMod n → ℝ≥0)
    (hp : ∀ k : ℕ,
      ((∏ i ∈ u.erase j, bernoulliTwo (Int.fract ((k : ℝ) * z i / n)) : ℝ) : ℂ) =
        ∑ a : ZMod n, ((p a : ℝ) : ℂ) * ZMod.stdAddChar (a * (k : ZMod n))) (w : (ZMod n)ˣ) :
    latticeTerm n (Function.update z j (w : ZMod n).val) u =
      ((∑ a : ZMod n, coeffMod (-a * (↑w⁻¹ : ZMod n)) * p a : ℝ≥0) : ℝ) := by
  refine Complex.ofReal_inj.1 ?_
  have := mean_sum_stdAddChar fun c : ZMod n ↦
    ((∑ a, coeffMod ((c - a) * (↑w⁻¹ : ZMod n)) * p a : ℝ≥0) : ℂ)
  simp only [zero_sub] at this
  refine Eq.trans ?_ this
  rw [latticeTerm]
  push_cast
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hb := bernoulliTwo_fract (n := n) ((k : ℤ) * (w : ZMod n).val)
  push_cast at hb
  rw [← mul_prod_erase u _ hj, Function.update_self, hb]
  have herase : ∏ i ∈ u.erase j, ((bernoulliTwo (Int.fract
      ((k : ℝ) * (Function.update z j (w : ZMod n).val i : ℕ) / n)) : ℝ) : ℂ) =
      ∑ a : ZMod n, ((p a : ℝ) : ℂ) * ZMod.stdAddChar (a * (k : ZMod n)) := by
    rw [← hp k]
    push_cast
    exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [herase, sum_mul_sum, sum_comm]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_)
    (Equiv.sum_comp ((Units.mulRight w).trans (Equiv.addRight a)) _)
  rw [Equiv.trans_apply, Units.mulRight_apply, Equiv.coe_addRight, add_sub_cancel_right,
    Units.mul_inv_cancel_right, ZMod.natCast_zmod_val, add_mul, AddChar.map_add_eq_mul,
    mul_assoc b, mul_comm (k : ZMod n)]
  ring

/-- The average over the units of the `λ`-th powers of the terms of `u ∋ j`, as functions of the
component `j`. -/
private theorem sum_units_latticeTerm_rpow_le [NeZero n] {ι : Type*} [DecidableEq ι] (z : ι → ℕ)
    {j : ι} {u : Finset ι} (hj : j ∈ u) {lam : ℝ} (hlam : 1 / 2 < lam) (h1 : lam ≤ 1) :
    ∑ w : (ZMod n)ˣ, ENNReal.ofReal (latticeTerm n (Function.update z j (w : ZMod n).val) u) ^ lam ≤
      ENNReal.ofReal (cbcConstant lam) ^ #u := by
  have h0 : 0 < lam := by linarith
  obtain ⟨p, hp, hps⟩ := exists_prod_bernoulliTwo_eq (n := n) (u.erase j) z hlam h1
  calc _ ≤ ∑ w : (ZMod n)ˣ, ∑ a : ZMod n,
        (coeffMod (-a * (↑w⁻¹ : ZMod n)) : ℝ≥0∞) ^ lam * (p a : ℝ≥0∞) ^ lam := by
        refine sum_le_sum fun w _ ↦ ?_
        rw [latticeTerm_update_eq z hj p hp w, ENNReal.ofReal_coe_nnreal]
        push_cast
        refine (ENNReal.rpow_sum_le_sum_rpow _ _ h0 h1).trans_eq (sum_congr rfl fun b _ ↦ ?_)
        exact ENNReal.mul_rpow_of_nonneg _ _ h0.le
    _ = ∑ a : ZMod n, (∑ w : (ZMod n)ˣ, (coeffMod (-a * (w : ZMod n)) : ℝ≥0∞) ^ lam) *
          (p a : ℝ≥0∞) ^ lam := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← sum_mul]
        congr 1
        exact Equiv.sum_comp (Equiv.inv (ZMod n)ˣ) fun w ↦
          (coeffMod (-a * (w : ZMod n)) : ℝ≥0∞) ^ lam
    _ ≤ ∑ a : ZMod n, ENNReal.ofReal (cbcConstant lam) * (p a : ℝ≥0∞) ^ lam := by
        gcongr with a
        exact sum_units_coeffMod_rpow_le _ hlam h1
    _ ≤ _ := by
        rw [← mul_sum, ← card_erase_add_one hj, pow_succ']
        gcongr

/-! ### The error bound -/

/-- The nonempty sets of coordinates below `r`. -/
private def below (s r : ℕ) : Finset (Finset (Fin s)) :=
  (univ.erase ∅).filter fun u ↦ ∀ j ∈ u, j.val < r

/-- The nonempty sets of coordinates with largest element `j`. -/
private def top (j : Fin s) : Finset (Finset (Fin s)) :=
  (below s (j.val + 1)).filter fun u ↦ j ∈ u

private theorem below_succ_filter_notMem (j : Fin s) :
    (below s (j.val + 1)).filter (fun u ↦ j ∉ u) = below s j.val := by
  ext u
  simp only [below, mem_filter, mem_erase, mem_univ, and_true, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_,
    fun h ↦ ⟨fun i hi ↦ (h i hi).trans (Nat.lt_succ_self _), fun hj ↦ lt_irrefl _ (h j hj)⟩⟩
  refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (h.1 i hi)) fun hij ↦ h.2 ?_
  rwa [← Fin.ext hij]

private theorem sum_below_succ {M : Type*} [AddCommMonoid M] (j : Fin s) (f : Finset (Fin s) → M) :
    ∑ u ∈ below s (j.val + 1), f u = ∑ u ∈ below s j.val, f u + ∑ u ∈ top j, f u := by
  rw [← sum_filter_add_sum_filter_not _ (fun u ↦ j ∈ u), below_succ_filter_notMem, add_comm, top]

/-- The criterion for truncated weights is a sum over the sets below `r`. -/
private theorem latticeCriterion_truncateWeights (γ : Finset (Fin s) → ℝ) (r : ℕ)
    (z : Fin s → ℕ) : latticeCriterion n (truncateWeights γ r) z =
      ∑ u ∈ below s r, γ u * latticeTerm n z u := by
  simp only [latticeCriterion_def, truncateWeights_apply, below, sum_filter, latticeTerm, ite_mul,
    zero_mul]

/-- Changing the component `j` changes only the terms of the sets with largest element `j`. -/
private theorem latticeCriterion_update (γ : Finset (Fin s) → ℝ) (j : Fin s) (z : Fin s → ℕ)
    (w : ℕ) : latticeCriterion n (truncateWeights γ (j.val + 1)) (Function.update z j w) =
      latticeCriterion n (truncateWeights γ j.val) z +
        ∑ u ∈ top j, γ u * latticeTerm n (Function.update z j w) u := by
  rw [latticeCriterion_truncateWeights, sum_below_succ, latticeCriterion_truncateWeights]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  congr 1
  refine latticeTerm_congr fun i hi ↦ Function.update_of_ne ?_ _ _
  rintro rfl
  exact lt_irrefl _ ((mem_filter.1 hu).2 i hi)

/-- The minimality of the component `j`, for the terms of the sets with largest element `j`. -/
private theorem sum_top_le [NeZero n] {γ : Finset (Fin s) → ℝ} {z : Fin s → ℕ} (hz : IsCBC n γ z)
    (j : Fin s) (w : (ZMod n)ˣ) : ∑ u ∈ top j, γ u * latticeTerm n z u ≤
      ∑ u ∈ top j, γ u * latticeTerm n (Function.update z j (w : ZMod n).val) u := by
  have hw : (w : ZMod n).val.Coprime n := ZMod.val_coe_unit_coprime w
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · refine (sum_congr rfl fun u hu ↦ ?_).le
    have hu' : u = {j} := by
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      refine eq_singleton_iff_unique_mem.2 ⟨hu2, fun i hi ↦ Fin.ext ?_⟩
      have := (mem_filter.1 hu1).2 i hi
      lia
    rw [hu', latticeTerm_singleton _ _ (hz.1 j).2.2,
      latticeTerm_singleton _ _ (by rwa [Function.update_self])]
  · have hn1 : n ≠ 1 := by
      have := hz.1 j
      lia
    have hw0 : 1 ≤ (w : ZMod n).val := Nat.pos_of_ne_zero fun h ↦ hn1 (by simpa [h] using hw)
    have h := hz.2.2 j hj _ hw0 (ZMod.val_lt _) hw
    have hself := latticeCriterion_update (n := n) γ j z (z j)
    rw [Function.update_eq_self] at hself
    rw [hself, latticeCriterion_update] at h
    linarith

/-- The error bound in dimension `r`, by induction on `r`. -/
private theorem totient_mul_rpow_le [NeZero n] {γ : Finset (Fin s) → ℝ}
    {z : Fin s → ℕ} (hz : IsCBC n γ z) {lam : ℝ} (hlam : 1 / 2 < lam) (h1 : lam ≤ 1) {r : ℕ}
    (hr : r ≤ s) :
    (n.totient : ℝ≥0∞) * ENNReal.ofReal (latticeCriterion n (truncateWeights γ r) z) ^ lam ≤
      ∑ u ∈ below s r, ENNReal.ofReal |γ u| ^ lam * ENNReal.ofReal (cbcConstant lam) ^ #u := by
  have h0 : 0 < lam := by linarith
  induction r with
  | zero =>
    have hb : below s 0 = ∅ := by
      refine filter_eq_empty_iff.2 fun u hu h ↦ ?_
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 (ne_of_mem_erase hu)
      exact absurd (h i hi) (Nat.not_lt_zero _)
    simp [latticeCriterion_truncateWeights, hb, h0]
  | succ r ih =>
    let j : Fin s := ⟨r, hr⟩
    set θ : (Fin s → ℕ) → ℝ := fun y ↦ ∑ u ∈ top j, γ u * latticeTerm n y u
    have hstep : latticeCriterion n (truncateWeights γ (r + 1)) z =
        latticeCriterion n (truncateWeights γ r) z + θ z := by
      simpa only [Function.update_eq_self] using latticeCriterion_update (n := n) γ j z (z j)
    have hθ : (n.totient : ℝ≥0∞) * ENNReal.ofReal (θ z) ^ lam ≤
        ∑ u ∈ top j, ENNReal.ofReal |γ u| ^ lam * ENNReal.ofReal (cbcConstant lam) ^ #u := by
      calc (n.totient : ℝ≥0∞) * ENNReal.ofReal (θ z) ^ lam
          = ∑ _w : (ZMod n)ˣ, ENNReal.ofReal (θ z) ^ lam := by
            rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
        _ ≤ ∑ w : (ZMod n)ˣ, ∑ u ∈ top j, ENNReal.ofReal |γ u| ^ lam *
              ENNReal.ofReal (latticeTerm n (Function.update z j (w : ZMod n).val) u) ^ lam := by
            refine sum_le_sum fun w _ ↦ ?_
            have hle := (sum_top_le hz j w).trans (sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_right (le_abs_self (γ u)) (latticeTerm_nonneg _ u))
            refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) h0.le).trans ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦
              mul_nonneg (abs_nonneg _) (latticeTerm_nonneg _ u)]
            refine (ENNReal.rpow_sum_le_sum_rpow _ _ h0 h1).trans_eq (sum_congr rfl fun u _ ↦ ?_)
            rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ h0.le]
        _ ≤ _ := by
            rw [sum_comm]
            refine sum_le_sum fun u hu ↦ ?_
            rw [← mul_sum]
            gcongr
            exact sum_units_latticeTerm_rpow_le z (mem_filter.1 hu).2 hlam h1
    rw [hstep, sum_below_succ (s := s) j]
    refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hr)) hθ)
    rw [← mul_add]
    gcongr
    exact (ENNReal.rpow_le_rpow ENNReal.ofReal_add_le h0.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1)

/-- **The error bound of the component-by-component construction.** For every `λ ∈ (1/2, 1]`, a
generating vector `z` of the component-by-component construction for `n` points and weights `γ_u`
satisfies `latticeCriterion n γ z ≤ (φ(n)⁻¹ ∑_{u ≠ ∅} |γ_u| ^ λ c_λ ^ |u|) ^ (1 / λ)`, where
`c_λ = cbcConstant λ`. The weights may have any sign. -/
theorem latticeCriterion_le_of_isCBC {γ : Finset (Fin s) → ℝ} {z : Fin s → ℕ}
    (hz : IsCBC n γ z) {lam : ℝ} (hlam : lam ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    latticeCriterion n γ z ≤
      ((∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅,
        |γ u| ^ lam * cbcConstant lam ^ #u) / n.totient) ^ (1 / lam) := by
  have h0 : 0 < lam := by linarith [hlam.1]
  have hterm (u : Finset (Fin s)) : 0 ≤ |γ u| ^ lam * cbcConstant lam ^ #u :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (cbcConstant_nonneg _) _)
  have hsum := sum_nonneg fun u (_ : u ∈ (univ : Finset (Finset (Fin s))).erase ∅) ↦ hterm u
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [latticeCriterion_def]
    simp [h0.ne']
  have : NeZero n := ⟨hn.ne'⟩
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.2 hn
  have h := totient_mul_rpow_le hz hlam.1 hlam.2 le_rfl
  have hbelow : below s s = univ.erase ∅ := filter_true_of_mem fun u _ j _ ↦ j.isLt
  rw [truncateWeights_of_le γ le_rfl, hbelow] at h
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.le_rpow_inv_iff h0, ENNReal.ofReal_div_of_pos hφ, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hφ.ne')) (.inl (by simp)), mul_comm,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hterm u]
  refine h.trans_eq (sum_congr rfl fun u _ ↦ ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h0.le, ENNReal.ofReal_pow (cbcConstant_nonneg _)]

/-- **The component-by-component bound for product weights.** For weights `γ_u = ∏_{j ∈ u} γ_j` and
every `λ ∈ (1/2, 1]`, a generating vector `z` of the component-by-component construction satisfies
`√(latticeCriterion n γ z) ≤ φ(n) ^ (-1 / (2 λ)) exp(c_λ / (2 λ) ∑_{j < s} |γ_j| ^ λ)`. -/
theorem sqrt_latticeCriterion_le_of_isCBC {γ : ℕ → ℝ} {z : Fin s → ℕ}
    (hz : IsCBC n (productWeights γ s) z) {lam : ℝ} (hlam : lam ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    √(latticeCriterion n (productWeights γ s) z) ≤
      (n.totient : ℝ) ^ (-1 / (2 * lam)) *
        Real.exp (cbcConstant lam / (2 * lam) * ∑ j : Fin s, |γ j| ^ lam) := by
  have h0 : 0 < lam := by linarith [hlam.1]
  have hc := cbcConstant_nonneg lam
  set c := cbcConstant lam
  have hterm (u : Finset (Fin s)) : 0 ≤ |productWeights γ s u| ^ lam * c ^ #u :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg hc _)
  have hS : ∑ u ∈ (univ : Finset (Finset (Fin s))).erase ∅, |productWeights γ s u| ^ lam * c ^ #u ≤
      Real.exp (c * ∑ j : Fin s, |γ j| ^ lam) := by
    calc _ ≤ ∑ u : Finset (Fin s), |productWeights γ s u| ^ lam * c ^ #u :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun u _ _ ↦ hterm u
      _ = ∏ j : Fin s, (1 + c * |γ j| ^ lam) := by
          rw [prod_one_add, powerset_univ]
          refine sum_congr rfl fun u _ ↦ ?_
          rw [productWeights_apply, abs_prod, ← Real.finsetProd_rpow _ _ fun j _ ↦ abs_nonneg _,
            prod_mul_distrib, prod_const, mul_comm]
      _ ≤ ∏ j : Fin s, Real.exp (c * |γ j| ^ lam) := by
          refine prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
          · have := Real.rpow_nonneg (abs_nonneg (γ j)) lam
            positivity
          · rw [add_comm]
            exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_sum, mul_sum]
  rw [Real.sqrt_le_left (by positivity)]
  calc _ ≤ _ := latticeCriterion_le_of_isCBC hz hlam
    _ ≤ (Real.exp (c * ∑ j : Fin s, |γ j| ^ lam) / n.totient) ^ (1 / lam) := by
        have := sum_nonneg fun u (_ : u ∈ (univ : Finset (Finset (Fin s))).erase ∅) ↦ hterm u
        gcongr
    _ = _ := by
        have hφ : (0 : ℝ) ≤ n.totient := n.totient.cast_nonneg
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hφ, ← Real.exp_natCast_mul,
          Real.div_rpow (Real.exp_pos _).le hφ, ← Real.exp_mul, div_eq_mul_inv,
          ← Real.rpow_neg hφ, mul_comm]
        congr 2 <;> push_cast <;> field_simp

/-- **The component-by-component bound for product weights and a prime number of points**:
`√(latticeCriterion n γ z) ≤ (n - 1) ^ (-1 / (2 λ)) exp(c_λ / (2 λ) ∑_{j < s} |γ_j| ^ λ)`. -/
theorem sqrt_latticeCriterion_le_of_prime {γ : ℕ → ℝ} (hn : n.Prime) {z : Fin s → ℕ}
    (hz : IsCBC n (productWeights γ s) z) {lam : ℝ} (hlam : lam ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    √(latticeCriterion n (productWeights γ s) z) ≤
      ((n : ℝ) - 1) ^ (-1 / (2 * lam)) *
        Real.exp (cbcConstant lam / (2 * lam) * ∑ j : Fin s, |γ j| ^ lam) := by
  simpa only [Nat.totient_prime hn, Nat.cast_sub hn.one_le, Nat.cast_one] using
    sqrt_latticeCriterion_le_of_isCBC hz hlam

/-- **Dimension-independent rate in `φ(n)`.** Let `0 < δ ≤ 1/2` and
`∑ⱼ |γ_j| ^ (1 / (2 - 2 δ)) < ∞`. For product weights there is one constant `C` with
`√(latticeCriterion n γ z) ≤ C φ(n) ^ (-1 + δ)` for every dimension `s`, every number `n` of points
and every generating vector `z` of the component-by-component construction. -/
theorem exists_sqrt_latticeCriterion_le_totient_rate {γ : ℕ → ℝ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hsum : Summable fun j ↦ |γ j| ^ (1 / (2 - 2 * δ))) :
    ∃ C : ℝ≥0, ∀ (s n : ℕ) (z : Fin s → ℕ), IsCBC n (productWeights γ s) z →
      √(latticeCriterion n (productWeights γ s) z) ≤ C * (n.totient : ℝ) ^ (-1 + δ) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hd : 0 < 2 - 2 * δ := by linarith
  set lam := 1 / (2 - 2 * δ) with hlamdef
  have hlam : lam ∈ Set.Ioc (1 / 2 : ℝ) 1 :=
    ⟨one_div_lt_one_div_of_lt hd (by linarith), (div_le_one hd).2 (by linarith)⟩
  have h0 : 0 < lam := by linarith [hlam.1]
  have hexp : -1 / (2 * lam) = -1 + δ := by
    rw [hlamdef]
    field_simp
    ring
  refine ⟨(Real.exp (cbcConstant lam / (2 * lam) * ∑' j, |γ j| ^ lam)).toNNReal,
    fun s n z hz ↦ ?_⟩
  refine (sqrt_latticeCriterion_le_of_isCBC hz hlam).trans ?_
  rw [hexp, mul_comm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  gcongr
  · exact div_nonneg (cbcConstant_nonneg _) (by linarith)
  · rw [Fin.sum_univ_eq_sum_range fun j ↦ |γ j| ^ lam]
    exact hsum.sum_le_tsum _ fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- **Dimension-independent rate of component-by-component lattice rules.** Let `0 < δ ≤ 1/2` and
`∑ⱼ |γ_j| ^ (1 / (2 - 2 δ)) < ∞`. For product weights there is one constant `C` with
`√(latticeCriterion n γ z) ≤ C n ^ (-1 + δ)` for every dimension `s`, every prime `n` and every
generating vector `z` of the component-by-component construction. -/
theorem exists_sqrt_latticeCriterion_le_rate {γ : ℕ → ℝ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hsum : Summable fun j ↦ |γ j| ^ (1 / (2 - 2 * δ))) :
    ∃ C : ℝ≥0, ∀ s n : ℕ, n.Prime → ∀ z : Fin s → ℕ, IsCBC n (productWeights γ s) z →
      √(latticeCriterion n (productWeights γ s) z) ≤ C * (n : ℝ) ^ (-1 + δ) := by
  obtain ⟨C, hC⟩ := exists_sqrt_latticeCriterion_le_totient_rate hδ hsum
  refine ⟨C * 2, fun s n hn z hz ↦ (hC s n z hz).trans ?_⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
  rw [NNReal.coe_mul, mul_assoc]
  gcongr
  calc (n.totient : ℝ) ^ (-1 + δ) ≤ ((n : ℝ) / 2) ^ (-1 + δ) := by
        rw [Nat.totient_prime hn, Nat.cast_sub hn.one_le, Nat.cast_one]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [hδ.2])
    _ = 2 ^ (1 - δ) * (n : ℝ) ^ (-1 + δ) := by
        rw [Real.div_rpow (by linarith) two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
          mul_comm]
        ring_nf
    _ ≤ (2 : ℝ≥0) * (n : ℝ) ^ (-1 + δ) := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hδ.1] : 1 - δ ≤ 1)

end TauCeti
