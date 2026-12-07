/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Marchaud
import TauCeti.Analysis.MeanInequalities.DiscreteHardy
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SumIntegralComparisons.Dyadic
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Dyadic quasi-norms of moduli of smoothness: equivalent orders and the integral form

For an exponent `p`, a smoothness `s`, an order `r` and an exponent `q`, the decay of the modulus
of smoothness `ω_r(f, t)_p` at `t = 0` is measured by the dyadic quasi-norm

`‖f‖_p + ‖(2 ^ (n s) ω_r(f, 2 ^ (-n))_p)_{n ≥ 0}‖_{ℓ_q}`,

the quasi-norm of the Besov space of `ω_r`. The `ℓ_q` quasi-norm of a sequence is its `L^q`
seminorm for the counting measure on `ℕ`, so every `0 < p, q ≤ ∞` is covered, the quasi-normed
range `p < 1` or `q < 1` included. This file proves that the quasi-norms of any two orders
greater than `s` are equivalent, that is, each is bounded by a constant times the other (their
values may differ), and that each is equivalent to its continuous form

`‖f‖_p + (∫_0^1 (t ^ (-s) ω_r(f, t)_p) ^ q dt / t) ^ (1 / q)`,

with the `L^q` seminorm for the measure `dt / t` (`TauCeti.multHaar`) on `(0, 1]` in place of the
integral (the essential supremum with respect to `dt / t` for `q = ∞`). The constants depend on
`p`, `q`, `s` and the orders only. The measure is any translation-invariant measure on a
measurable normed additive group `G`, so this covers `ℝ^d` and the torus alike. Raising the order
and the comparison with the continuous form hold for functions with values in any normed additive
group; lowering the order uses Marchaud's inequality and needs the values to lie in a real normed
space.

Raising the order is the elementary bound `ω_{r+k}(f, t)_p ≤ 2 ^ (k / ρ) ω_r(f, t)_p`,
`ρ = min 1 p`, where the factor `(2 ^ k) ^ ρ⁻¹` is `1` for `p = 0`. Lowering it from `r` to `k`
for `s < k < r` is where the work lies: the discrete form of Marchaud's inequality bounds
`(2 ^ (n k) ω_k(f, 2 ^ (-n))_p) ^ ρ` by a constant times
`‖f‖_p ^ ρ + ∑_{1 ≤ j ≤ n} (2 ^ (j k) ω_r(f, 2 ^ (-j))_p) ^ ρ`, and the discrete Hardy inequality
for partial sums with the geometric weight `2 ^ (-n (k - s))` turns this into a bound in `ℓ_q`.
The continuous form follows from the monotonicity of `ω_r(f, ·)_p`, which compares it on each
dyadic interval `[2 ^ (-(n + 1)), 2 ^ (-n)]` with its values at the ends; the value
`ω_r(f, 1)_p` at the right end of `(0, 1]` is not seen by the integral and is bounded by
`(2 ^ r) ^ ρ⁻¹ ‖f‖_p` (`MeasureTheory.Measure.modulusOfSmoothness_le_two_pow_mul`), where the
factor is again `1` for `p = 0`.

## Main declarations

* `MeasureTheory.Measure.eLpNorm_two_rpow_mul_modulusOfSmoothness_order_add_le`: raising the
  order in the dyadic quasi-norm.
* `MeasureTheory.Measure.exists_eLpNorm_two_rpow_mul_modulusOfSmoothness_le`: lowering the order
  from `r` to `k` for `s < k ≤ r`.
* `MeasureTheory.Measure.exists_eLpNorm_two_rpow_mul_modulusOfSmoothness_le_eLpNorm_multHaar`:
  the dyadic quasi-norm is bounded by the continuous one. The converse bound is
  `Monotone.eLpNorm_rpow_neg_mul_multHaar_le` applied to the monotone function
  `ω_r(f, ·)_p` (`MeasureTheory.Measure.modulusOfSmoothness_mono`).

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Chapter 2, §§9–10.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*,
  J. Approx. Theory 257 (2020), Property 7 and Remark 2.
-/

public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F]

/-- **Raising the order in the dyadic quasi-norm**: for a translation-invariant measure,
`ρ = min 1 p` and every `s` and `q`,
`‖(2 ^ (n s) ω_{r+k}(f, 2 ^ (-n))_p)_n‖_{ℓ_q}` is at most `2 ^ (k / ρ)` times
`‖(2 ^ (n s) ω_r(f, 2 ^ (-n))_p)_n‖_{ℓ_q}`; for `p = 0` the factor `(2 ^ k) ^ ρ⁻¹` is `1`. -/
theorem eLpNorm_two_rpow_mul_modulusOfSmoothness_order_add_le {μ : Measure G}
    [μ.IsAddRightInvariant] {p : ℝ≥0∞} (q : ℝ≥0∞) (f : G → F) (s : ℝ) (r k : ℕ) :
    eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
        μ.modulusOfSmoothness p (r + k) f ((2 ^ n)⁻¹)) q count ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
        μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)) q count := by
  rw [← eLpNorm_const_mul_ennreal .of_discrete]
  refine eLpNorm_mono_eNorm .of_discrete fun n ↦ ?_
  simp only [eNorm_eq_self]
  calc (2 : ℝ≥0∞) ^ ((n : ℝ) * s) * μ.modulusOfSmoothness p (r + k) f ((2 ^ n)⁻¹)
      ≤ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
          ((2 ^ k) ^ (min 1 p).toReal⁻¹ * μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)) := by
        gcongr
        exact modulusOfSmoothness_order_add_le f r k _
    _ = _ := by ring

/-- The discrete form of Marchaud's inequality at the dyadic radius `2 ^ (-n)`, weighted by
`2 ^ (n k)`: with `ρ = min 1 p`, `(2 ^ (n k) ω_k(f, 2 ^ (-n))_p) ^ ρ ≤ C ∑_{j ≤ n} a_j ^ ρ`, where
`a_j = 2 ^ (j k) ω_r(f, 2 ^ (-j))_p` plus `‖f‖_p` at `j = 0`, and `C` is the constant of
`MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_sum`. -/
private theorem two_pow_mul_modulusOfSmoothness_rpow_min_le_sum [NormedSpace ℝ F]
    {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞} (hp : p ≠ 0) (f : G → F) {k r : ℕ}
    (hkr : k < r) (n : ℕ) :
    ((2 : ℝ≥0∞) ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) ^ (min 1 p).toReal ≤
      (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
        ∑ j ∈ range (n + 1), ((2 : ℝ≥0∞) ^ (j * k) * μ.modulusOfSmoothness p r f ((2 ^ j)⁻¹) +
          ({0} : Set ℕ).indicator (fun _ ↦ eLpNorm f p μ) j) ^ (min 1 p).toReal := by
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  set W : ℝ≥0∞ := 2 ^ ρ
  set A : ℝ≥0∞ := 2⁻¹ ^ ρ
  set b : ℕ → ℝ≥0∞ := fun j ↦ (2 : ℝ≥0∞) ^ (j * k) * μ.modulusOfSmoothness p r f ((2 ^ j)⁻¹)
  have hWA : W * A = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ.le, ENNReal.mul_inv_cancel two_ne_zero
      ENNReal.ofNat_ne_top, ENNReal.one_rpow]
  have hpow (m : ℕ) : ((2 : ℝ≥0∞) ^ m) ^ ρ = W ^ m := by
    rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast]
  -- the weight `2 ^ (n k ρ)` cancels `2 ^ (-m k ρ)` down to `2 ^ ((n - m) k ρ)`
  have hweight {m : ℕ} (hm : m ≤ n) : W ^ (n * k) * A ^ (m * k) = W ^ ((n - m) * k) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, add_mul, pow_add, mul_right_comm, ← mul_pow, hWA, one_pow,
      one_mul]
  -- the radius `2 ^ m 2 ^ (-n)` is `2 ^ (-(n - m))`
  have hradius {m : ℕ} (hm : m ≤ n) : (2 : ℝ) ^ m * (2 ^ n)⁻¹ = (2 ^ (n - m))⁻¹ := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  have hmarchaud := modulusOfSmoothness_rpow_min_le_sum (μ := μ) (p := p) f hkr n ((2 ^ n)⁻¹)
  calc ((2 : ℝ≥0∞) ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) ^ ρ
      = W ^ (n * k) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹) ^ ρ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hρ.le, hpow]
    _ ≤ W ^ (n * k) * ((2 ^ r * (1 - A)⁻¹) ^ (r - k) * (A ^ (n * k) * eLpNorm f p μ ^ ρ +
          ∑ m ∈ range n, A ^ (m * k) * μ.modulusOfSmoothness p r f (2 ^ m * (2 ^ n)⁻¹) ^ ρ)) := by
        gcongr
    _ = (2 ^ r * (1 - A)⁻¹) ^ (r - k) * (eLpNorm f p μ ^ ρ +
          ∑ m ∈ range n, b (n - m) ^ ρ) := by
        rw [mul_left_comm, mul_add, ← mul_assoc, hweight le_rfl, Nat.sub_self, zero_mul, pow_zero,
          one_mul, mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := (mem_range.1 hm).le
        rw [← mul_assoc, hweight hm', hradius hm', ← hpow, ← ENNReal.mul_rpow_of_nonneg _ _ hρ.le]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [sum_range_succ', add_comm (∑ _ ∈ _, _)]
        refine add_le_add ?_ ?_
        · -- the first term carries the norm
          refine ENNReal.rpow_le_rpow ?_ hρ.le
          simp
        · -- the other terms are the higher-order moduli, reindexed by `j = n - m`
          rw [← sum_range_reflect (fun m ↦ b (n - m) ^ ρ) n]
          refine Finset.sum_le_sum fun m hm ↦ ENNReal.rpow_le_rpow ?_ hρ.le
          rw [show n - (n - 1 - m) = m + 1 by have := mem_range.1 hm; omega]
          exact le_self_add

/-- The dyadic weight `2 ^ (n s)` split as `2 ^ (-n (k - s)) 2 ^ (n k)`. -/
private theorem two_rpow_mul_eq (n k : ℕ) (s : ℝ) :
    (2 : ℝ≥0∞) ^ ((n : ℝ) * s) = 2 ^ (-((n : ℝ) * (k - s))) * 2 ^ (n * k) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  push_cast
  ring_nf

/-- Each dyadic term of order `k` is bounded by the corresponding term of the discrete Hardy
inequality for partial sums: with `ρ = min 1 p` and `a_j` as in
`two_pow_mul_modulusOfSmoothness_rpow_min_le_sum`,
`2 ^ (n s) ω_k(f, 2 ^ (-n))_p ≤ C ^ (1 / ρ) 2 ^ (-n (k - s)) (∑_{j ≤ n} a_j ^ ρ) ^ (1 / ρ)`. -/
private theorem two_rpow_mul_modulusOfSmoothness_le [NormedSpace ℝ F] {μ : Measure G}
    [μ.IsAddRightInvariant] {p : ℝ≥0∞} (hp : p ≠ 0) (f : G → F) (s : ℝ) {k r : ℕ}
    (hkr : k < r) (n : ℕ) :
    (2 : ℝ≥0∞) ^ ((n : ℝ) * s) * μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹) ≤
      ((2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k)) ^ (min 1 p).toReal⁻¹ *
        ((2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) *
          (∑ j ∈ range (n + 1), ((2 : ℝ≥0∞) ^ (j * k) * μ.modulusOfSmoothness p r f ((2 ^ j)⁻¹) +
            ({0} : Set ℕ).indicator (fun _ ↦ eLpNorm f p μ) j) ^ (min 1 p).toReal) ^
              (1 / (min 1 p).toReal)) := by
  have hρ := ENNReal.toReal_min_one_pos hp
  rw [two_rpow_mul_eq n k s, mul_assoc, mul_left_comm _ (2 ^ (-((n : ℝ) * (k - s))))]
  refine mul_le_mul_right (ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow hρ ?_) _
  rw [one_div, ENNReal.rpow_inv_rpow hρ.ne']
  exact two_pow_mul_modulusOfSmoothness_rpow_min_le_sum hp f hkr n

/-- The bound behind `MeasureTheory.Measure.exists_eLpNorm_two_rpow_mul_modulusOfSmoothness_le`
for `p ≠ 0` and `k < r`, with the constant `CH` of the discrete Hardy inequality for partial sums
with the weight `2 ^ (-n (k - s))` and the exponent `ρ = min 1 p`. -/
private theorem eLpNorm_two_rpow_mul_modulusOfSmoothness_le_of_hardy [NormedSpace ℝ F]
    {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞} (hp : p ≠ 0) (q : ℝ≥0∞) (f : G → F)
    {s : ℝ} {k r : ℕ} (hsk : s < k) (hkr : k < r) {CH : ℝ≥0}
    (hCH : ∀ a : ℕ → ℝ≥0∞, eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) *
        (∑ j ∈ range (n + 1), a j ^ (min 1 p).toReal) ^ (1 / (min 1 p).toReal)) q count ≤
      CH * eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) * a n) q count) :
    eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
        μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) q count ≤
      ((2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k)) ^ (min 1 p).toReal⁻¹ * CH *
        ENNReal.LpAddConst q * (eLpNorm f p μ + eLpNorm (fun n : ℕ ↦
          (2 : ℝ≥0∞) ^ ((n : ℝ) * s) * μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)) q count) := by
  set ρ := (min 1 p).toReal
  set C := ((2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)) ^ ρ⁻¹
  set ω : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) * μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)
  set δ : ℕ → ℝ≥0∞ := ({0} : Set ℕ).indicator fun _ ↦ eLpNorm f p μ
  set a : ℕ → ℝ≥0∞ := fun j ↦ (2 : ℝ≥0∞) ^ (j * k) * μ.modulusOfSmoothness p r f ((2 ^ j)⁻¹) + δ j
  -- the Hardy weights of `a` are the dyadic terms of order `r` plus `‖f‖_p` at `0`
  have hweighted (n : ℕ) : (2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) * a n ≤ ω n + δ n := by
    simp only [a, ω, mul_add, two_rpow_mul_eq n k s, mul_assoc]
    gcongr
    refine mul_le_of_le_one_left' ((ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq
      ENNReal.rpow_zero)
    exact neg_nonpos.2 (mul_nonneg n.cast_nonneg (sub_pos.2 hsk).le)
  have hδ : eLpNorm δ q count ≤ eLpNorm f p μ :=
    eLpNorm_count_indicator_singleton_le (fun _ : ℕ ↦ eLpNorm f p μ) 0 q
  calc eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
        μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) q count
      ≤ eLpNorm (fun n : ℕ ↦ C * ((2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) *
          (∑ j ∈ range (n + 1), a j ^ ρ) ^ (1 / ρ))) q count :=
        eLpNorm_mono_eNorm .of_discrete fun n ↦ by
          simp only [eNorm_eq_self]
          exact two_rpow_mul_modulusOfSmoothness_le hp f s hkr n
    _ ≤ C * (CH * eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (-((n : ℝ) * (k - s))) * a n) q count) := by
        rw [eLpNorm_const_mul_ennreal .of_discrete]
        gcongr
        exact hCH a
    _ ≤ C * (CH * eLpNorm (ω + δ) q count) := by
        gcongr
        exact eLpNorm_mono_eNorm .of_discrete fun n ↦ by
          simp only [eNorm_eq_self]
          exact hweighted n
    _ ≤ C * (CH * (ENNReal.LpAddConst q * (eLpNorm ω q count + eLpNorm f p μ))) := by
        gcongr
        exact (eLpNorm_add_le' q).trans (by gcongr)
    _ = _ := by ring

/-- **Lowering the order in the dyadic quasi-norm**: for orders `k ≤ r` and a smoothness
`s < k`, there is a constant `C`, depending on `s`, `k`, `r`, `p` and `q` only, such that for every
translation-invariant measure and every function with values in a real normed space,
`‖(2 ^ (n s) ω_k(f, 2 ^ (-n))_p)_n‖_{ℓ_q} ≤ C (‖f‖_p + ‖(2 ^ (n s) ω_r(f, 2 ^ (-n))_p)_n‖_{ℓ_q})`.
Together with `MeasureTheory.Measure.eLpNorm_two_rpow_mul_modulusOfSmoothness_order_add_le` this
makes the dyadic quasi-norms of all orders `r > s` equivalent. -/
theorem exists_eLpNorm_two_rpow_mul_modulusOfSmoothness_le [NormedSpace ℝ F] {s : ℝ} {k r : ℕ}
    (hsk : s < k) (hkr : k ≤ r) (p q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ (μ : Measure G) [μ.IsAddRightInvariant] (f : G → F),
      eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
          μ.modulusOfSmoothness p k f ((2 ^ n)⁻¹)) q count ≤
        C * (eLpNorm f p μ + eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
          μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)) q count) := by
  rcases hkr.lt_or_eq with hkr | rfl
  swap
  · exact ⟨1, fun μ _ f ↦ by rw [ENNReal.coe_one, one_mul]; exact le_add_self⟩
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` either `‖f‖_p = ∞`, or `f` is measurable and every modulus vanishes
    refine ⟨1, fun μ _ f ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    by_cases hf : AEStronglyMeasurable f μ
    · have h0 (n : ℕ) : μ.modulusOfSmoothness 0 k f ((2 ^ n)⁻¹) = 0 :=
        le_antisymm ((modulusOfSmoothness_le_two_pow_mul (μ := μ) (p := 0) f k _).trans
          (by simp [eLpNorm_exponent_zero hf])) bot_le
      simp [h0]
    · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  obtain ⟨CH, hCH⟩ :=
    TauCeti.exists_eLpNorm_two_rpow_neg_mul_rpow_sum_range_le (sub_pos.2 hsk) hρ q
  set C₀ : ℝ≥0∞ := (2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)
  have hC₀ : C₀ ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 (tsub_pos_of_lt
      (ENNReal.rpow_lt_one (by norm_num) hρ)).ne'))
  have hC : C₀ ^ ρ⁻¹ * CH * ENNReal.LpAddConst q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hρ.le)
      hC₀) ENNReal.coe_ne_top) (ENNReal.LpAddConst_lt_top q).ne
  refine ⟨(C₀ ^ ρ⁻¹ * CH * ENNReal.LpAddConst q).toNNReal, fun μ _ f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  exact eLpNorm_two_rpow_mul_modulusOfSmoothness_le_of_hardy hp q f hsk hkr hCH

/-- **The dyadic quasi-norm is bounded by its continuous form**: for every order `r`, smoothness
`s` and exponents `p`, `q` there is a constant `C` such that for every translation-invariant
measure,
`‖(2 ^ (n s) ω_r(f, 2 ^ (-n))_p)_n‖_{ℓ_q}` is at most `C` times
`‖f‖_p + ‖t ↦ t ^ (-s) ω_r(f, t)_p‖_{L_q((0, 1], dt / t)}`.
The converse bound is `Monotone.eLpNorm_rpow_neg_mul_multHaar_le` applied to
`MeasureTheory.Measure.modulusOfSmoothness_mono`. -/
theorem exists_eLpNorm_two_rpow_mul_modulusOfSmoothness_le_eLpNorm_multHaar (s : ℝ) (r : ℕ)
    (p q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ (μ : Measure G) [μ.IsAddRightInvariant] (f : G → F),
      eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) *
          μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)) q count ≤
        C * (eLpNorm f p μ + eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) *
          μ.modulusOfSmoothness p r f t) q (TauCeti.multHaar.restrict (Set.Ioc 0 1))) := by
  set L : ℝ≥0∞ := ENNReal.ofReal (Real.log 2) ^ q.toReal⁻¹
  have hL : L ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two))
    ENNReal.ofReal_ne_top).ne'
  set A : ℝ≥0∞ := (2 ^ r) ^ (min 1 p).toReal⁻¹
  set B : ℝ≥0∞ := L⁻¹ * 2 ^ |s|
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hB : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hL)
    (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg s) ENNReal.ofNat_ne_top)
  have hC : ENNReal.LpAddConst q * (A + B) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne (ENNReal.add_ne_top.2 ⟨hA, hB⟩)
  refine ⟨(ENNReal.LpAddConst q * (A + B)).toNNReal, fun μ _ f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  set a : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * s) * μ.modulusOfSmoothness p r f ((2 ^ n)⁻¹)
  set I := eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-s)) * μ.modulusOfSmoothness p r f t) q
    (TauCeti.multHaar.restrict (Set.Ioc 0 1))
  -- the first term is the modulus at `1`, bounded by `A = (2 ^ r) ^ ρ⁻¹` times the norm
  have ha₀ : ‖a 0‖ₑ ≤ A * eLpNorm f p μ := by
    simpa [a] using modulusOfSmoothness_le_two_pow_mul (μ := μ) f r 1
  -- the tail is bounded by the integral
  have htail : eLpNorm (fun n ↦ a (n + 1)) q count ≤ B * I := by
    have h := (modulusOfSmoothness_mono (μ := μ) (p := p) (r := r) (f := f)
      ).ofReal_rpow_mul_eLpNorm_count_le_eLpNorm_rpow_neg_mul_multHaar s q
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hL) (Or.inl (ENNReal.rpow_ne_top_of_nonneg
      (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top))] at h
    convert h using 1
    · simp only [a, Nat.cast_succ]
    · rw [div_eq_mul_inv]
      ring
  calc eLpNorm a q count
      ≤ ENNReal.LpAddConst q * (‖a 0‖ₑ + eLpNorm (fun n ↦ a (n + 1)) q count) :=
        eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ a q
    _ ≤ ENNReal.LpAddConst q * (A * eLpNorm f p μ + B * I) := by gcongr
    _ ≤ ENNReal.LpAddConst q * ((A + B) * eLpNorm f p μ + (A + B) * I) := by
        gcongr
        exacts [le_self_add, le_add_self]
    _ = _ := by ring

end MeasureTheory.Measure
