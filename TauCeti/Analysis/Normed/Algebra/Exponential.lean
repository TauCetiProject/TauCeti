/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Module
import TauCeti.Algebra.Ring.Commute
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.Analysis.Normed.Algebra.Completion
import TauCeti.Analysis.Normed.Algebra.PowerSeries.Truncation
import TauCeti.Topology.Algebra.Field

/-!
# The normed-algebra exponential

For an algebra `A` over a field, with `A` a topological ring, the third partial sum of
`NormedSpace.expSeries` is `1 + x + 2⁻¹ • x ^ 2`. This identity needs no norm or completeness
assumption.
In a complete normed algebra, the exponential agrees with this quadratic truncation to third
order at the origin; this file records that estimate in `Asymptotics.IsBigO` form. The exponential
is also multiplicative on scalar multiples of a fixed element (`NormedSpace.exp_add_smul`).
The file also bounds the norm of the exponential by a scalar exponential, comparing the exponential
series termwise with the series of `Real.exp`.

The exponential is analytic at `0` with power series `NormedSpace.expSeries`, so the statement is
the Taylor formula `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` at `n = 3`, once the third partial
sum of `expSeries` is evaluated. The quadratic order pins down the second-order term of the
Baker--Campbell--Hausdorff expansion.

## Main results

* `TauCeti.norm_exp_add_algebraMap`: `‖exp (x + z)‖ = exp (re z) * ‖exp x‖` for a scalar `z`.
* `RCLike.exp_ofReal`: the exponential on real scalars in real or complex normed fields.
* `RCLike.norm_exp`: the norm of the exponential of a real or complex scalar is the real
  exponential of its real part.
* `IsIdempotentElem.hasSum_exp_series_mul`: for an idempotent `P` commuting with `a`, a sum `s`
  of the exponential series of `a` gives the sum `P * s + 1 - P` of the series of `P * a`, with
  no completeness assumption.
* `IsIdempotentElem.exp_mul`: for an idempotent `P` commuting with `a`,
  `exp (P * a) = P * exp a + 1 - P`.
* `NormedSpace.hasSum_exp_series_add_of_mul_eq_zero`: if `a * b = b * a = 0`, the exponential
  series of `a + b` has sum `s + t - 1` for sums `s` and `t` of the series of `a` and `b`, with no
  completeness assumption.
* `IsIdempotentElem.hasSum_exp_series_smul`: for an idempotent `e`, the exponential series of
  `z • e` has sum `exp z • e + (1 - e)`, with no completeness assumption on the algebra.
* `IsIdempotentElem.exp_smul`: for an idempotent `e`, `exp (z • e) = exp z • e + (1 - e)`; in
  particular `exp (2πi • e) = 1` (`IsIdempotentElem.exp_two_pi_I_smul`).
* `IsIdempotentElem.map_exp_two_pi_I_smul`: in a complete algebra, a ring homomorphism which maps
  `x` to an idempotent maps `exp (2πi • x)` to `1`.
* `NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one`: for a finite family `(eᵢ)`
  with pairwise zero products summing to `1`, `exp (∑ i ∈ s, c i • e i) = ∑ i ∈ s, exp (c i) • e i`.
* `NormedSpace.exp_smul_of_mul_self_eq_smul`: if `x * x = c • x` with `c ≠ 0`, then
  `exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x`.
* `NormedSpace.exp_smul_of_mul_mul_self_eq_self`: if `x * x * x = x`, then
  `exp (z • x) = 1 + ((exp z - exp (-z)) / 2) • x + ((exp z + exp (-z)) / 2 - 1) • x²`, which over
  `ℝ` has coefficients `sinh z` and `cosh z - 1`: such an `x` is the difference of the orthogonal
  idempotents `(x² + x) / 2` and `(x² - x) / 2`.
* `NormedSpace.exp_real_smul_one`: the exponential of a real scalar multiple of the unit.
* `NormedSpace.contDiff_exp`: the exponential is smooth of every order, including analytic.
* `NormedSpace.tendsto_exp_nhds_zero_nhds_one`: the exponential tends to `1` at the origin.
* `Topology.IsInducing.exists_mem_nhds_preimage_image_exp_subset` controls the preimage of the
  exponential image of a small neighborhood under an inducing map that sends one to one.
* `NormedSpace.expSeries_partialSum_three`: the third partial sum of the exponential series is
  `1 + x + 2⁻¹ • x ^ 2`.
* `NormedSpace.isBigO_exp_comp_sub_sum_range`: if `f → 0` along a filter, then `exp (f x)` agrees
  with the `n`-th partial sum of the exponential series at `f x` up to `O(‖f x‖ ^ n)`.
* `NormedSpace.isBigO_exp_sub_quadratic`: `exp x - (1 + x + 2⁻¹ • x ^ 2)` is `O(‖x‖ ^ 3)` at the
  origin.
* `NormedSpace.hasSum_exp_sub_one`: `exp x - 1 = ∑ₙ (n + 1)!⁻¹ • x ^ (n + 1)`.
* `NormedSpace.dvd_exp_sub_one`: `exp x - 1` is a multiple of `x`.
* `NormedSpace.exp_add_smul`: `exp` is multiplicative on scalar multiples of a fixed element.
* `NormedSpace.exp_add_real_smul_one`: `exp (a + c • 1) = Real.exp c • exp a` for real `c`.
* `TauCeti.norm_exp_le_mul_exp_of_norm_pow_le`: if `‖x ^ n‖ ≤ M * r ^ n` for every `n`, then
  `‖exp x‖ ≤ M * Real.exp r`; in particular `‖exp x‖ ≤ Real.exp ‖x‖` when `‖1‖ ≤ 1`
  (`TauCeti.norm_exp_le_exp_norm`, with the scalar-multiple form `TauCeti.norm_exp_smul_le`), and
  `‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1` in a complete algebra (`TauCeti.norm_exp_sub_one_le`), with
  the second-order remainder `‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖`
  (`TauCeti.norm_exp_sub_one_sub_id_le`), and
  power-bounded elements satisfy `‖exp (s • b)‖ ≤ M * Real.exp ‖s‖`
  (`TauCeti.norm_exp_smul_le_mul_exp_of_norm_pow_le`).
* `TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le`: if the powers of `exp x` are
  bounded by `C`, then `‖exp (t • x)‖ ≤ C * Real.exp ‖x‖` uniformly in `t ≥ 0`.
* `TauCeti.norm_exp_smul_one_le`: `‖exp (c • 1)‖ ≤ Real.exp c` for real `c` when `‖1‖ ≤ 1`.
* `TauCeti.exists_exp_eq_add_mul`: quadratic truncation remainder `exp x = 1 + x + x^2/2 + x * r`
  with `‖r‖ ≤ ‖x‖ ^ 2` for `‖x‖ ≤ 1 / 2`.

## Provenance

`TauCeti.exists_exp_eq_add_mul` is adapted from `New.DiscreteSeries.exists_exp_eq_add_mul` in
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(commit `72fead1`, `src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean`, Apache 2.0, Copyright
2026 Anthropic, PBC), generalized from complex matrices to complete normed algebras over an
`RCLike` field, with its series-tail estimate factored out as
`HasSum.exists_eq_sum_range_three_add_mul`.
-/

public section

open Asymptotics Filter Topology
open scoped Nat ContDiff

noncomputable section

namespace NormedSpace

/-- The scalar series with inverse factorial coefficients has infinite radius in every normed
algebra over a characteristic-zero normed field with continuous rational scalar action. -/
@[simp]
theorem _root_.FormalMultilinearSeries.ofScalars_factorial_inv_radius_eq_top
    (𝕂 A : Type*) [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] :
    (FormalMultilinearSeries.ofScalars A fun n ↦ (n.factorial⁻¹ : 𝕂)).radius = ⊤ := by
  rw [← expSeries_eq_ofScalars, expSeries_radius_eq_top]

section Algebra

variable (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
  [TopologicalSpace A] [IsTopologicalRing A]

/-- For an algebra `A` over a field, with `A` a topological ring, the third partial sum of the
exponential series is the quadratic truncation `1 + x + 2⁻¹ • x ^ 2`. -/
@[simp]
theorem expSeries_partialSum_three (x : A) :
    (expSeries 𝕂 A).partialSum 3 x = 1 + x + (2⁻¹ : 𝕂) • x ^ 2 := by
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial]

end Algebra

/-- Exponentiating a real scalar multiple of the unit gives the real exponential
multiple of the unit in every real normed algebra. -/
@[simp]
theorem exp_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (x : ℝ) :
    exp (x • (1 : A)) = Real.exp x • 1 := by
  simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := A) x).symm

/-- The exponential of a real scalar in a real or complex normed field is its real exponential. -/
@[simp]
theorem _root_.RCLike.exp_ofReal {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    exp (x : 𝕜) = (Real.exp x : 𝕜) := by
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using (exp_real_smul_one (A := 𝕜) x)

/-- The norm of the exponential of a real or complex scalar is the real exponential of its real
part. -/
theorem _root_.RCLike.norm_exp {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    ‖exp w‖ = Real.exp (RCLike.re w) := by
  have hconj : (starRingEnd 𝕜) (exp w) = exp ((starRingEnd 𝕜) w) :=
    map_exp _ RCLike.continuous_conj w
  have hsq : (‖exp w‖ : 𝕜) ^ 2 = ((Real.exp (RCLike.re w) ^ 2 : ℝ) : 𝕜) := by
    rw [← RCLike.mul_conj, hconj, ← exp_add, RCLike.add_conj, ← Real.exp_natCast_mul,
      ← RCLike.exp_ofReal]
    push_cast
    ring_nf
  have h := congrArg RCLike.re hsq
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at h
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h

variable (𝕂 : Type*) {A : Type*} [NontriviallyNormedField 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [ContinuousSMul ℚ 𝕂] [CompleteSpace A]

/-- The exponential on a complete normed algebra is smooth of every order, including analytic. -/
theorem contDiff_exp {k : ℕ∞ω} : ContDiff 𝕂 k (exp : A → A) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  exact AnalyticOnNhd.contDiff fun x _ ↦ exp_analytic x

include 𝕂 in
/-- The exponential on a complete normed algebra is continuous at `0`, with value `1`. -/
theorem tendsto_exp_nhds_zero_nhds_one : Tendsto (exp : A → A) (𝓝 (0 : A)) (𝓝 (1 : A)) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa only [exp_zero] using (exp_analytic (𝕂 := 𝕂) (0 : A)).continuousAt.tendsto

/-- **The Taylor estimate for the exponential along a filter.** If `f` tends to `0` along `l` in
a complete normed algebra, then `exp (f x)` agrees with the partial sum
`∑ j ∈ range n, (j !)⁻¹ • f x ^ j` of the exponential series up to `O(‖f x‖ ^ n)`. -/
theorem isBigO_exp_comp_sub_sum_range {α : Type*} {l : Filter α} {f : α → A}
    (hf : Tendsto f l (𝓝 0)) (n : ℕ) :
    (fun x ↦ exp (f x) - ∑ j ∈ Finset.range n, ((j ! : 𝕂))⁻¹ • f x ^ j) =O[l]
      fun x ↦ ‖f x‖ ^ n := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa [Function.comp_def, FormalMultilinearSeries.partialSum, expSeries_apply_eq] using
    ((exp_hasFPowerSeriesAt_zero (𝕂 := 𝕂) (𝔸 := A)).isBigO_sub_partialSum_pow n).comp_tendsto hf

/-- **The quadratic Taylor estimate for the exponential.**  In a complete normed algebra,
`exp x - (1 + x + 2⁻¹ • x ^ 2)` is `O(‖x‖ ^ 3)` as `x → 0`. -/
theorem isBigO_exp_sub_quadratic :
    (fun x : A ↦ exp x - (1 + x + (2⁻¹ : 𝕂) • x ^ 2)) =O[𝓝 (0 : A)] fun x ↦ ‖x‖ ^ 3 := by
  simpa [Finset.sum_range_succ, add_assoc] using
    isBigO_exp_comp_sub_sum_range 𝕂 (A := A) tendsto_id 3

/-- **The exponential series without its constant term.** In a complete normed algebra,
`exp x - 1 = ∑ₙ (n + 1)!⁻¹ • x ^ (n + 1)`, the form a power series without constant term takes. -/
theorem hasSum_exp_sub_one (x : A) :
    HasSum (fun n : ℕ ↦ (((n + 1)! : 𝕂))⁻¹ • x ^ (n + 1)) (exp x - 1) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa using (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := 𝕂) x)

/-- In a complete normed algebra, `exp x - 1` is a multiple of `x`. -/
theorem dvd_exp_sub_one {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    (x : A) : x ∣ exp x - 1 := by
  have hs : Summable fun n : ℕ ↦ (((n + 1)! : ℚ))⁻¹ • x ^ n := by
    refine .of_norm_bounded (norm_expSeries_summable' (𝕂 := ℚ) x) fun n ↦ ?_
    rw [norm_smul, norm_smul, norm_inv, norm_inv, ← Rat.norm_cast_real, ← Rat.norm_cast_real]
    simp only [Rat.cast_natCast, Real.norm_natCast]
    gcongr
    omega
  have h := hs.hasSum.mul_left x
  simp only [mul_smul_comm, ← pow_succ'] at h
  exact ⟨_, (hasSum_exp_sub_one ℚ x).unique h⟩

/-! ### Additivity and cancellation in a complete normed algebra -/

section Normed

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]

/-- The exponential is multiplicative on scalar multiples of a fixed element:
`exp ((s + t) • a) = exp (s • a) * exp (t • a)`. -/
theorem exp_add_smul (a : A) (s t : 𝕂) :
    exp ((s + t) • a) = exp (s • a) * exp (t • a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  rw [add_smul, exp_add_of_commute (((Commute.refl a).smul_left _).smul_right _)]

end Normed

/-- Adding a real scalar multiple of the unit scales the exponential by the real exponential:
`exp (a + c • 1) = Real.exp c • exp a`. -/
theorem exp_add_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) (c : ℝ) : exp (a + c • (1 : A)) = Real.exp c • exp a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [exp_add_of_commute ((Commute.one_right a).smul_right c), exp_real_smul_one, mul_smul_comm,
    mul_one]

/-- If a map preserves one and induces the topology, every neighborhood of one
contains the preimage of the exponential image of some neighborhood of zero. -/
theorem _root_.Topology.IsInducing.exists_mem_nhds_preimage_image_exp_subset
    {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {G : Type*} [One G] [TopologicalSpace G] {f : G → A}
    (hf : Topology.IsInducing f) (h1 : f 1 = 1) {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : A), f ⁻¹' (exp '' U) ⊆ V := by
  rw [hf.nhds_eq_comap, h1] at hV
  obtain ⟨W, hw, hs⟩ := mem_comap.mp hV
  have ht := tendsto_exp_nhds_zero_nhds_one ℚ (A := A)
  exact ⟨exp ⁻¹' W, ht hw, (Set.preimage_mono (Set.image_preimage_subset exp W)).trans hs⟩

end NormedSpace

namespace TauCeti

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸]

/-! ### The exponential along an idempotent -/

/-- For an idempotent `P` commuting with `a`, a sum `s` of the exponential series
`∑ₙ (n!)⁻¹ • a ^ n` of `a` gives the sum `P * s + 1 - P` of the exponential series of `P * a`.
This needs no completeness: it is the series form of `IsIdempotentElem.exp_mul`. -/
theorem _root_.IsIdempotentElem.hasSum_exp_series_mul {𝕂 : Type*} [Field 𝕂] [Algebra 𝕂 𝔸]
    {P a s : 𝔸} (hP : IsIdempotentElem P) (hPa : Commute P a)
    (hs : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • a ^ n) s) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (P * a) ^ n) (P * s + 1 - P) := by
  have h := (hs.mul_left P).update 0 1
  have hf : Function.update (fun n : ℕ ↦ P * ((n !⁻¹ : 𝕂) • a ^ n)) 0 1 =
      fun n ↦ (n !⁻¹ : 𝕂) • (P * a) ^ n := by
    funext n
    rcases n with _ | n
    · simp
    · rw [hPa.mul_pow, hP.pow_succ_eq]
      simp
  rw [hf] at h
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, mul_one] at h
  rwa [show (1 : 𝔸) - P + P * s = P * s + 1 - P by abel] at h

/-- For an idempotent `P` commuting with `a`, the exponential of `P * a` is `exp a` on the range
of `P` and the identity on the range of `1 - P`. -/
theorem _root_.IsIdempotentElem.exp_mul [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {P a : 𝔸}
    (hP : IsIdempotentElem P) (hPa : Commute P a) : exp (P * a) = P * exp a + 1 - P :=
  (exp_series_hasSum_exp' (𝕂 := ℚ) (P * a)).unique
    (hP.hasSum_exp_series_mul hPa (exp_series_hasSum_exp' (𝕂 := ℚ) a))

/-- If `a * b = b * a = 0`, then sums `s` and `t` of the exponential series of `a` and `b` give the
sum `s + t - 1` of the exponential series of `a + b`. This needs no completeness. -/
theorem _root_.NormedSpace.hasSum_exp_series_add_of_mul_eq_zero {𝕂 : Type*} [Field 𝕂]
    [Algebra 𝕂 𝔸] {a b s t : 𝔸} (hab : a * b = 0) (hba : b * a = 0)
    (hs : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • a ^ n) s)
    (ht : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • b ^ n) t) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (a + b) ^ n) (s + t - 1) := by
  have hpow (n : ℕ) : (a + b) ^ (n + 1) = a ^ (n + 1) + b ^ (n + 1) :=
    Commute.add_pow_eq_pow_add_pow_of_mul_eq_zero (hab.trans hba.symm) hab n.succ_ne_zero
  refine ((hs.add ht).sub (hasSum_ite_eq 0 1)).congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp
  · simp [hpow]

/-- For an idempotent `e`, the exponential series of `z • e` has sum `exp z • e + (1 - e)`. This
needs completeness of the scalars only: it is the series form of `IsIdempotentElem.exp_smul`. -/
theorem _root_.IsIdempotentElem.hasSum_exp_series_smul {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {e : 𝔸}
    (he : IsIdempotentElem e) (z : 𝕂) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (z • e) ^ n) (exp z • e + (1 - e)) := by
  have hz := (exp_series_hasSum_exp' (𝕂 := 𝕂) z).map (algebraMap 𝕂 𝔸) (continuous_algebraMap 𝕂 𝔸)
  simp only [Function.comp_def, smul_eq_mul, map_mul, map_pow, ← Algebra.smul_def] at hz
  have h := he.hasSum_exp_series_mul (Algebra.commutes z e).symm hz
  rwa [← Algebra.commutes z e, ← Algebra.smul_def z e, ← Algebra.commutes (exp z) e,
    ← Algebra.smul_def, add_sub_assoc] at h

/-- The exponential of a scalar multiple of an idempotent `e` is the scalar exponential on the
range of `e` and the identity on the range of `1 - e`: `exp (z • e) = exp z • e + (1 - e)`. -/
theorem _root_.IsIdempotentElem.exp_smul {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {e : 𝔸}
    (he : IsIdempotentElem e) (z : 𝕂) : exp (z • e) = exp z • e + (1 - e) :=
  (congrFun (exp_eq_tsum 𝕂) (z • e)).trans (he.hasSum_exp_series_smul z).tsum_eq

/-- For a finite family `(eᵢ)` with pairwise zero products summing to `1`, the exponential of a
linear combination acts on each component:
`exp (∑ i ∈ s, c i • e i) = ∑ i ∈ s, exp (c i) • e i`. -/
theorem _root_.NormedSpace.exp_sum_smul_of_pairwise_mul_eq_zero_of_sum_eq_one
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
    [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {ι : Type*} {s : Finset ι} {e : ι → 𝔸}
    (he : (s : Set ι).Pairwise fun i j ↦ e i * e j = 0) (h1 : ∑ i ∈ s, e i = 1) (c : ι → 𝕂) :
    exp (∑ i ∈ s, c i • e i) = ∑ i ∈ s, exp (c i) • e i := by
  have hpow (n : ℕ) : (∑ i ∈ s, c i • e i) ^ n = ∑ i ∈ s, c i ^ n • e i := by
    have hP := completeOrthogonalIdempotents_of_pairwise_mul_eq_zero_of_sum_eq_one he h1
    have h := hP.aeval_sum_smul (fun i : s ↦ c i) (Polynomial.X ^ n)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      Finset.sum_coe_sort s (fun i ↦ c i • e i), Finset.sum_coe_sort s (fun i ↦ c i ^ n • e i)]
      using h
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (∑ i ∈ s, c i • e i) ^ n)
      (∑ i ∈ s, exp (c i) • e i) := by
    refine (hasSum_sum fun i _ ↦ (exp_series_hasSum_exp' (𝕂 := 𝕂) (c i)).smul_const
      (e i)).congr_fun fun n ↦ ?_
    rw [hpow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, smul_smul]
  exact (congrFun (exp_eq_tsum 𝕂) _).trans hsum.tsum_eq

/-- If `x * x = c • x` for a nonzero scalar `c`, then
`exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x` for every scalar `z`. The element `c⁻¹ • x` is
idempotent, so this is `IsIdempotentElem.exp_smul` at `c⁻¹ • x`, whose series argument follows
`IsIdempotentElem.exp_mul`. -/
theorem _root_.NormedSpace.exp_smul_of_mul_self_eq_smul {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {x : 𝔸} {c : 𝕂}
    (hc : c ≠ 0) (hx : x * x = c • x) (z : 𝕂) :
    exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x := by
  have he : IsIdempotentElem (c⁻¹ • x) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hx]
    simp [smul_smul, hc]
  have hzx : z • x = (c * z) • (c⁻¹ • x) := by
    simp [smul_smul, mul_right_comm c z, hc]
  have hcoef : ((exp (c * z) - 1) / c) • x = exp (c * z) • (c⁻¹ • x) - c⁻¹ • x := by
    simp [div_eq_mul_inv, sub_mul, sub_smul, smul_smul]
  rw [hzx, he.exp_smul, hcoef]
  abel

/-- If `x * x * x = x`, then
`exp (z • x) = 1 + ((exp z - exp (-z)) / 2) • x + ((exp z + exp (-z)) / 2 - 1) • x²`; over `ℝ`
the coefficients are `sinh z` and `cosh z - 1`. -/
theorem _root_.NormedSpace.exp_smul_of_mul_mul_self_eq_self {𝕂 : Type*}
    [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂]
    [NormedAlgebra 𝕂 𝔸] {x : 𝔸} (hx : x * x * x = x) (z : 𝕂) :
    exp (z • x) = 1 + ((exp z - exp (-z)) / 2) • x + ((exp z + exp (-z)) / 2 - 1) • (x * x) := by
  have h4 : x * x * (x * x) = x * x := by rw [← mul_assoc, hx]
  have h3 : x * (x * x) = x := by rw [← mul_assoc, hx]
  -- `x = e - f` for the orthogonal idempotents `e = (x² + x) / 2` and `f = (x² - x) / 2`.
  set e : 𝔸 := (2 : 𝕂)⁻¹ • (x * x + x) with he
  set f : 𝔸 := (2 : 𝕂)⁻¹ • (x * x - x) with hf
  have hee : IsIdempotentElem e := by
    rw [IsIdempotentElem, he, smul_mul_smul_comm, add_mul, mul_add, mul_add, h4, hx, h3]
    module
  have hff : IsIdempotentElem f := by
    rw [IsIdempotentElem, hf, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h4, hx, h3]
    module
  have hef : e * f = 0 := by
    rw [he, hf, smul_mul_smul_comm, add_mul, mul_sub, mul_sub, h4, hx, h3]
    module
  have hfe : f * e = 0 := by
    rw [he, hf, smul_mul_smul_comm, sub_mul, mul_add, mul_add, h4, hx, h3]
    module
  have hsum : z • x = z • e + (-z) • f := by
    rw [he, hf]
    module
  have h := hasSum_exp_series_add_of_mul_eq_zero (𝕂 := 𝕂)
    (show z • e * (-z) • f = 0 by rw [smul_mul_smul_comm, hef, smul_zero])
    (show (-z) • f * z • e = 0 by rw [smul_mul_smul_comm, hfe, smul_zero])
    (hee.hasSum_exp_series_smul z) (hff.hasSum_exp_series_smul (-z))
  rw [hsum, congrFun (exp_eq_tsum 𝕂) (z • e + (-z) • f), h.tsum_eq, he, hf]
  module

/-- The exponential of `2πi` times an idempotent is `1`. -/
theorem _root_.IsIdempotentElem.exp_two_pi_I_smul [NormedAlgebra ℂ 𝔸] {e : 𝔸}
    (he : IsIdempotentElem e) : exp ((2 * Real.pi * Complex.I) • e) = 1 := by
  rw [he.exp_smul, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, one_smul, add_sub_cancel]

/-- If a ring homomorphism `f`, continuous or not, maps `x` to an idempotent, then it maps
`exp (2πi x)` to `1`: in a complete algebra, `exp (2πi x) - 1` is a multiple of `x` and of
`x - 1`. -/
theorem _root_.IsIdempotentElem.map_exp_two_pi_I_smul {S F : Type*} [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] [Semiring S] [FunLike F 𝔸 S] [RingHomClass F 𝔸 S] {f : F} {x : 𝔸}
    (hx : IsIdempotentElem (f x)) : f (exp ((2 * Real.pi * Complex.I) • x)) = 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  have hE : exp ((2 * Real.pi * Complex.I) • (x - 1)) = exp ((2 * Real.pi * Complex.I) • x) := by
    have h := exp_add_of_commute
      (((Commute.one_right (x - 1)).smul_right (2 * Real.pi * Complex.I)).smul_left
        (2 * Real.pi * Complex.I))
    rw [← smul_add, sub_add_cancel, (IsIdempotentElem.one (M := 𝔸)).exp_two_pi_I_smul,
      mul_one] at h
    exact h.symm
  obtain ⟨a, ha⟩ := dvd_exp_sub_one ((2 * Real.pi * Complex.I) • x)
  obtain ⟨b, hb⟩ := dvd_exp_sub_one ((2 * Real.pi * Complex.I) • (x - 1))
  rw [smul_mul_assoc, ← mul_smul_comm] at ha
  rw [hE, smul_mul_assoc, ← mul_smul_comm] at hb
  have hx₀ : f (x * (x - 1)) = 0 := by
    have h : f (x * (x - 1)) + f x = f x := by
      rw [← map_add, mul_sub, mul_one, sub_add_cancel, map_mul, hx.eq]
    simpa [add_assoc, ← map_add] using congrArg (· + f (-x)) h
  -- `f x` fixes `f (exp (2πi x) - 1)` by `ha`, and kills it by `hb`.
  have h₀ : f (exp ((2 * Real.pi * Complex.I) • x) - 1) = 0 := by
    calc _ = f x * f (exp ((2 * Real.pi * Complex.I) • x) - 1) := by
          rw [ha, map_mul, ← mul_assoc, hx.eq]
      _ = 0 := by rw [hb, ← map_mul, ← mul_assoc, map_mul, hx₀, zero_mul]
  rw [← sub_add_cancel (exp ((2 * Real.pi * Complex.I) • x)) 1, map_add, h₀, zero_add, map_one]

/-! ### Norm bounds by a scalar exponential -/

/-- In a normed `ℚ`-algebra, if the powers of `x` satisfy `‖x ^ n‖ ≤ M * r ^ n`, then
`‖exp x‖ ≤ M * Real.exp r`. -/
theorem norm_exp_le_mul_exp_of_norm_pow_le [NormedAlgebra ℚ 𝔸] {x : 𝔸} {M r : ℝ}
    (h : ∀ n : ℕ, ‖x ^ n‖ ≤ M * r ^ n) : ‖exp x‖ ≤ M * Real.exp r := by
  rw [exp_eq_tsum ℚ, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded ((exp_series_hasSum_exp' (𝕂 := ℝ) r).mul_left M) fun n ↦ ?_
  rw [norm_smul, smul_eq_mul, mul_left_comm, ← Rat.norm_cast_real]
  gcongr
  · simp
  · exact h n

/-- In a normed `ℚ`-algebra whose unit has norm at most one, the exponential is norm-bounded by
the scalar exponential of the norm: `‖exp x‖ ≤ Real.exp ‖x‖`. -/
theorem norm_exp_le_exp_norm [NormedAlgebra ℚ 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hpow (n : ℕ) : ‖x ^ n‖ ≤ 1 * ‖x‖ ^ n := by
    rw [one_mul]
    cases n with
    | zero => simpa only [pow_zero] using h_one
    | succ m => exact norm_pow_le' x m.succ_pos
  simpa only [one_mul] using norm_exp_le_mul_exp_of_norm_pow_le hpow

/-- In a complete normed `ℚ`-algebra, the exponential is within `Real.exp ‖x‖ - 1` of the unit:
`‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1`. No bound on `‖1‖` is needed, since the constant term cancels. -/
theorem norm_exp_sub_one_le [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  refine (hasSum_exp_sub_one ℚ x).norm_le_of_bounded
    (by simpa only [← Real.exp_eq_exp_ℝ] using hasSum_exp_sub_one ℝ ‖x‖) fun n ↦ ?_
  rw [norm_smul, smul_eq_mul, ← Rat.norm_cast_real]
  gcongr
  · simp
  · exact norm_pow_le' x n.succ_pos

/-- In a complete normed `ℚ`-algebra, the exponential agrees with its linear truncation `1 + x` up
to `‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖`. No bound on `‖1‖` is needed, since the
constant term cancels. -/
theorem norm_exp_sub_one_sub_id_le [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ := by
  have hsum : HasSum (fun n : ℕ ↦ (((n + 2)! : ℚ))⁻¹ • x ^ (n + 2)) (exp x - 1 - x) := by
    simpa [Finset.sum_range_succ, sub_sub] using
      (hasSum_nat_add_iff' 2).2 (exp_series_hasSum_exp' (𝕂 := ℚ) x)
  have hreal : HasSum (fun n : ℕ ↦ ‖x‖ ^ 2 / 2 * ((n ! : ℝ)⁻¹ * ‖x‖ ^ n))
      (‖x‖ ^ 2 / 2 * Real.exp ‖x‖) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2 / 2)
  refine hsum.norm_le_of_bounded hreal fun n ↦ ?_
  -- `(n + 2)! ≥ 2 * n!` turns the tail of the series into `‖x‖ ^ 2 / 2` times the full series.
  have hfact : (2 * n ! : ℝ) ≤ (n + 2)! := by
    have h : 2 * n ! ≤ (n + 2)! := calc
      2 * n ! ≤ (n + 2) * (n + 1)! := Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
      _ = (n + 2)! := (Nat.factorial_succ (n + 1)).symm
    exact_mod_cast h
  rw [norm_smul, ← Rat.norm_cast_real, Rat.cast_inv, Rat.cast_natCast, norm_inv,
    RCLike.norm_natCast]
  calc ((n + 2)! : ℝ)⁻¹ * ‖x ^ (n + 2)‖ ≤ ((2 * n ! : ℝ))⁻¹ * ‖x‖ ^ (n + 2) := by
        gcongr
        exact norm_pow_le' x (by omega)
    _ = ‖x‖ ^ 2 / 2 * ((n ! : ℝ)⁻¹ * ‖x‖ ^ n) := by ring

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]

open UniformSpace in
/-- **Shifting by a scalar.** Adding the scalar `z` to `x` multiplies the norm of `exp x` by
`exp (re z)`. -/
theorem norm_exp_add_algebraMap (x : 𝔸) (z : 𝕜) :
    ‖exp (x + algebraMap 𝕜 𝔸 z)‖ = Real.exp (RCLike.re z) * ‖exp x‖ := by
  let +nondep : NormedAlgebra ℚ (Completion 𝔸) := .restrictScalars ℚ 𝕜 _
  let f (a : 𝔸) (n : ℕ) := (n !⁻¹ : 𝕜) • a ^ n
  -- The series sums to b exactly when the exponential in the completion is the image of b.
  have hs (a b : 𝔸) : HasSum (f a) b ↔ exp (a : Completion 𝔸) = (b : Completion 𝔸) := by
    rw [← (Completion.isUniformInducing_coe 𝔸).isInducing.hasSum_iff
      (g := Completion.coeRingHom) _ _]
    have hp (n : ℕ) : Completion.coeRingHom (f a n) =
        (n !⁻¹ : 𝕜) • (a : Completion 𝔸) ^ n := by
      exact (Completion.coe_smul _ _).trans (congrArg ((n !⁻¹ : 𝕜) • ·)
        (map_pow Completion.coeRingHom a n))
    simp_rw [Function.comp_def, hp]
    exact ⟨fun h ↦ (exp_series_hasSum_exp' (𝕂 := 𝕜) _).unique h,
      fun h ↦ by
        change HasSum _ (b : Completion 𝔸)
        rw [← h]
        exact exp_series_hasSum_exp' (𝕂 := 𝕜) _⟩
  have shift (a b : 𝔸) (c : 𝕜) (h : HasSum (f a) b) :
      HasSum (f (a + algebraMap 𝕜 𝔸 c)) (exp c • b) := by
    rw [hs, Completion.coe_add, Completion.coe_smul]
    change exp ((a : Completion 𝔸) + algebraMap 𝕜 (Completion 𝔸) c) = _
    rw [add_comm, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm,
      ← Algebra.smul_def, (hs a b).mp h]
  rw [exp_eq_tsum 𝕜]
  change ‖∑' n, f (x + algebraMap 𝕜 𝔸 z) n‖ = _ * ‖∑' n, f x n‖
  by_cases h : Summable (f x)
  · rw [(shift _ _ z h.hasSum).tsum_eq, norm_smul, RCLike.norm_exp]
  -- Shifting back shows that both series have the junk value zero in this case.
  have hn : ¬ Summable (f (x + algebraMap 𝕜 𝔸 z)) := by
    intro ht
    apply h
    simpa only [map_neg, add_neg_cancel_right] using (shift _ _ (-z) ht.hasSum).summable
  rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable h, norm_zero, mul_zero]

/-- In a normed algebra whose unit has norm at most one, the exponential of a scalar multiple
satisfies `‖exp (t • a)‖ ≤ Real.exp (‖a‖ * ‖t‖)`. -/
theorem norm_exp_smul_le (h_one : ‖(1 : 𝔸)‖ ≤ 1) (a : 𝔸) (t : 𝕜) :
    ‖exp (t • a)‖ ≤ Real.exp (‖a‖ * ‖t‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  rw [mul_comm, ← norm_smul]
  exact norm_exp_le_exp_norm h_one _

/-- If every power of `b` has norm at most `M`, then `‖exp (s • b)‖ ≤ M * Real.exp ‖s‖`. -/
theorem norm_exp_smul_le_mul_exp_of_norm_pow_le {b : 𝔸} {M : ℝ} (s : 𝕜)
    (hpow : ∀ n : ℕ, ‖b ^ n‖ ≤ M) : ‖exp (s • b)‖ ≤ M * Real.exp ‖s‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  refine norm_exp_le_mul_exp_of_norm_pow_le fun n => ?_
  rw [smul_pow, norm_smul, norm_pow, mul_comm]
  gcongr
  exact hpow n

/-- If every power of `exp x` has norm at most `C`, then `‖exp (t • x)‖ ≤ C * Real.exp ‖x‖` for
every real `t ≥ 0`. -/
theorem norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le [CompleteSpace 𝔸]
    (h_one : ‖(1 : 𝔸)‖ ≤ 1) {x : 𝔸} {C : ℝ} (hC : ∀ n : ℕ, ‖exp x ^ n‖ ≤ C) {t : ℝ}
    (ht : 0 ≤ t) : ‖exp ((t : 𝕜) • x)‖ ≤ C * Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  -- Write `t = n + s` with `n = ⌊t⌋₊` and `0 ≤ s ≤ 1`, so that
  -- `exp (t • x) = (exp x) ^ n * exp (s • x)`.
  have hs0 : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le ht)
  have hs1 : t - ⌊t⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hsplit : (t : 𝕜) = (⌊t⌋₊ : 𝕜) + ((t - ⌊t⌋₊ : ℝ) : 𝕜) := by push_cast; ring
  rw [hsplit, add_smul, exp_add_of_commute (((Commute.refl x).smul_left _).smul_right _),
    Nat.cast_smul_eq_nsmul, exp_nsmul]
  refine (norm_mul_le _ _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (hC 0)))
  refine (norm_exp_smul_le h_one x _).trans ?_
  rw [Real.exp_le_exp, RCLike.norm_ofReal, abs_of_nonneg hs0]
  nlinarith [norm_nonneg x]

end RCLike

/-- If the unit has norm at most one, then the norm of the exponential of a real scalar multiple
of the unit is at most the corresponding scalar exponential. -/
theorem norm_exp_smul_one_le [NormedAlgebra ℝ 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (c : ℝ) :
    ‖exp (c • (1 : 𝔸))‖ ≤ Real.exp c := by
  rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    norm_algebraMap, Real.norm_of_nonneg (Real.exp_nonneg c)]
  exact mul_le_of_le_one_right (Real.exp_nonneg c) h_one

/-- In a complete normed algebra over an `RCLike` field `𝕂`, for `‖x‖ ≤ 1 / 2`, the exponential
series after its quadratic truncation `1 + x + 2⁻¹ • (x * x)` factors as `x * r` with
`‖r‖ ≤ ‖x‖ ^ 2`. -/
theorem exists_exp_eq_add_mul {𝕂 : Type*} [RCLike 𝕂] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
    {x : 𝔸} (hx : ‖x‖ ≤ 1 / 2) :
    ∃ r : 𝔸, exp x = 1 + x + (2⁻¹ : 𝕂) • (x * x) + x * r ∧ ‖r‖ ≤ ‖x‖ ^ 2 := by
  have hc (k : ℕ) : ‖(((k + 3)! : 𝕂))⁻¹‖ ≤ 2⁻¹ := by
    rw [norm_inv, RCLike.norm_natCast]
    exact inv_anti₀ two_pos (by exact_mod_cast Nat.factorial_le (show 2 ≤ k + 3 by omega))
  obtain ⟨r, h_eq, hr⟩ := HasSum.exists_eq_sum_range_three_add_mul
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) x) hc (by rwa [one_div] at hx)
  have h_sum3 : ∑ i ∈ Finset.range 3, ((i ! : 𝕂)⁻¹ • x ^ i) = 1 + x + (2⁻¹ : 𝕂) • (x * x) := by
    simpa only [FormalMultilinearSeries.partialSum, expSeries_apply_eq, pow_two] using
      NormedSpace.expSeries_partialSum_three 𝕂 x
  exact ⟨r, h_sum3 ▸ h_eq, by linarith⟩

end TauCeti
