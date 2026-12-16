/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# The modified `p`-adic polylogarithm

Let `K` be a complete normed field extension of `ℚ_[p]` and let `k` be an integer. The modified
polylogarithm of weight `k` is the series `ℓ_k(z) = ∑_{p ∤ b} z ^ b / b ^ k`, the usual
polylogarithm series with the exponents divisible by `p` removed. It converges only for `‖z‖ < 1`,
but the coefficients `b ^ (-k)` depend on `b` modulo `p ^ m` only up to an error of norm
`p ^ (-m)`. Grouping the exponents modulo `p ^ m` therefore gives rational functions

`f_{k,m}(z) = (∑_{b < p ^ m, p ∤ b} b ^ (-k) * z ^ b) / (1 - z ^ p ^ m)`

which converge uniformly, with error at most `p ^ (-m)`, on the whole region `1 ≤ ‖z - 1‖`: the
complement in `K` of the residue disc of `1`. The limit `TauCeti.modPolylogLimit p k` extends
`ℓ_k` to that region and is bounded by `1` there.

For the Coleman polylogarithm `Li_k` one has `ℓ_k(z) = Li_k(z) - p ^ (-k) * Li_k(z ^ p)`. At a root
of unity `ζ ≠ 1` of order prime to `p` this relation determines `Li_k(ζ)` from the values of `ℓ_k`
at the powers of `ζ`, and the case `m = 1` of the error bound then computes `p ^ (-k) * Li_k(ζ)`
modulo `p` by the finite polylogarithm `∑_{0 < b < p} z ^ b / b ^ k`.

## Main definitions

* `TauCeti.modPolylogApprox p k m`: the rational approximant `f_{k,m}`.
* `TauCeti.modPolylogLimit p k`: the modified polylogarithm `ℓ_k`, the limit of the `f_{k,m}`.

## Main results

All of these hold on the region `1 ≤ ‖z - 1‖`, unless another one is given.

* `TauCeti.norm_modPolylogLimit_sub_approx_le`: `‖ℓ_k(z) - f_{k,m}(z)‖ ≤ p ^ (-m)`.
* `TauCeti.norm_modPolylogLimit_le_one`: `‖ℓ_k(z)‖ ≤ 1`.
* `TauCeti.continuousOn_modPolylogLimit`: `ℓ_k` is continuous.
* `TauCeti.modPolylogLimit_eq_tsum`: `ℓ_k(z) = ∑_{p ∤ b} z ^ b / b ^ k` for `‖z‖ < 1`.
* `TauCeti.modPolylogLimit_inv`: `ℓ_k(z⁻¹) = (-1) ^ (k + 1) * ℓ_k(z)`.
* `TauCeti.tendsto_modPolylogLimit_cobounded`: `ℓ_k(z) → 0` as `‖z‖ → ∞`.
* `TauCeti.modPolylogLimit_weight_zero`: `ℓ_0(z) = z / (1 - z) - z ^ p / (1 - z ^ p)`.
* `TauCeti.hasDerivAt_modPolylogLimit`: `z * ℓ_{k+1}'(z) = ℓ_k(z)`.
* `TauCeti.norm_modPolylogLimit_sub_div_le`: the reduction of `ℓ_k(z)` modulo `p`.
* `TauCeti.sum_modPolylogLimit_pow_mul`: the distribution relation
  `∑_{i < d} ℓ_k(ζ ^ i * z) = d ^ (1 - k) * ℓ_k(z ^ d)` for a primitive `d`-th root of unity `ζ`,
  `p ∤ d`, where `1 ≤ ‖z ^ d - 1‖`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  [arXiv:2412.04241](https://arxiv.org/abs/2412.04241), §2.1, Lemma 2.1, for the approximation by
  rational functions.
* R. Coleman, *Dilogarithms, regulators and p-adic L-functions*, Invent. Math. 69 (1982),
  171-208, for the `p`-adic polylogarithms.
-/

public section

open Filter Finset Topology

namespace TauCeti

variable (p : ℕ) {K : Type*}

/-- The level-`m` rational approximant
`(∑_{b < p ^ m, p ∤ b} b ^ (-k) * z ^ b) / (1 - z ^ p ^ m)` to the modified `p`-adic polylogarithm
of weight `k`. Where the denominator vanishes it has the value `0`, by the convention for division
by zero. -/
noncomputable def modPolylogApprox [Field K] (k : ℤ) (m : ℕ) (z : K) : K :=
  (∑ b ∈ range (p ^ m), if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b) / (1 - z ^ p ^ m)

theorem modPolylogApprox_def [Field K] (k : ℤ) (m : ℕ) (z : K) :
    modPolylogApprox p k m z =
      (∑ b ∈ range (p ^ m), if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b) / (1 - z ^ p ^ m) :=
  (rfl)

/-- The level-zero approximant is zero: its numerator has no exponent prime to `p`. -/
@[simp]
theorem modPolylogApprox_level_zero [Field K] (k : ℤ) (z : K) : modPolylogApprox p k 0 z = 0 := by
  simp [modPolylogApprox_def]

/-- The approximants vanish at `0`. -/
@[simp]
theorem modPolylogApprox_zero [Field K] (k : ℤ) (m : ℕ) : modPolylogApprox p k m (0 : K) = 0 := by
  rw [modPolylogApprox_def, sum_eq_zero, zero_div]
  intro b _
  split_ifs with hb
  · rfl
  · have hb₀ : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
    simp [hb₀]

/-- The modified `p`-adic polylogarithm of weight `k`, the limit of the rational approximants
`TauCeti.modPolylogApprox p k m z`. When `K` is complete the limit exists for `1 ≤ ‖z - 1‖`
(`TauCeti.tendsto_modPolylogApprox`); where it does not exist the value is unspecified. -/
noncomputable def modPolylogLimit [NormedField K] (k : ℤ) (z : K) : K :=
  limUnder atTop fun m ↦ modPolylogApprox p k m z

/-! ### Approximants of arbitrary period -/

section Period

/-- The coefficient of `z ^ b` in the modified polylogarithm of weight `k`. -/
private noncomputable def coeffAux (K : Type*) [Field K] (k : ℤ) (b : ℕ) : K :=
  if p ∣ b then 0 else (b : K) ^ (-k)

/-- The approximant obtained by treating the coefficients as periodic of period `N`. -/
private noncomputable def periodApprox [Field K] (k : ℤ) (N : ℕ) (z : K) : K :=
  (∑ b ∈ range N, coeffAux p K k b * z ^ b) / (1 - z ^ N)

private theorem modPolylogApprox_eq_periodApprox [Field K] (k : ℤ) (m : ℕ) (z : K) :
    modPolylogApprox p k m z = periodApprox p k (p ^ m) z := by
  simp only [modPolylogApprox_def, periodApprox, coeffAux, ite_mul, zero_mul]

/-- The approximant of period `M`, written with the denominator of period `M * r`. -/
private theorem periodApprox_eq_mod [Field K] (k : ℤ) (z : K) (M r : ℕ)
    (h : 1 - z ^ (M * r) ≠ 0) :
    periodApprox p k M z =
      (∑ b ∈ range (M * r), coeffAux p K k (b % M) * z ^ b) / (1 - z ^ (M * r)) := by
  have hM : 1 - z ^ M ≠ 0 := by
    intro he
    rw [pow_mul, ← sub_eq_zero.mp he, one_pow, sub_self] at h
    exact h rfl
  have hgeom : (∑ j ∈ range r, (z ^ M) ^ j) * (1 - z ^ M) = 1 - z ^ (M * r) := by
    rw [geom_sum_mul_neg, pow_mul]
  rw [periodApprox, div_eq_div_iff hM h, ← hgeom, ← mul_assoc, sum_range_mul_eq_sum_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hb), pow_add, pow_mul]
  ring

end Period

/-- The open unit disc lies in the region `1 ≤ ‖z - 1‖`. -/
private theorem one_le_norm_sub_one [NormedField K] [IsUltrametricDist K] {z : K} (hz : ‖z‖ < 1) :
    1 ≤ ‖z - 1‖ := by
  rw [norm_sub_rev, norm_one_sub_of_norm_lt_one hz]

/-- The region `1 ≤ ‖z - 1‖` is stable under inversion. -/
private theorem one_le_norm_inv_sub_one [NormedField K] [IsUltrametricDist K] {z : K}
    (hz : 1 ≤ ‖z - 1‖) (hz₀ : z ≠ 0) : 1 ≤ ‖z⁻¹ - 1‖ := by
  have h := IsUltrametricDist.norm_add_le_max (z - 1) 1
  rw [sub_add_cancel, norm_one, max_eq_left hz] at h
  have heq : z⁻¹ - 1 = (1 - z) / z := by field_simp
  rwa [heq, norm_div, one_le_div (norm_pos_iff.mpr hz₀), norm_sub_rev]

variable [hp : Fact p.Prime]

section NormedField

variable [NormedField K] [NormedAlgebra ℚ_[p] K]

private theorem tendsto_inv_prime_pow : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_natCast_p)

/-! ### Norm estimates -/

private theorem norm_coeffAux_le_one (k : ℤ) (b : ℕ) : ‖coeffAux p K k b‖ ≤ 1 := by
  unfold coeffAux
  split_ifs with hb
  · simp
  · rw [norm_zpow, norm_natCast_eq_one_of_not_dvd hb, one_zpow]

private theorem norm_coeffAux_sub_le (k : ℤ) {a b m : ℕ} (h : a ≡ b [MOD p ^ m]) :
    ‖coeffAux p K k a - coeffAux p K k b‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le (norm_coeffAux_le_one p k a) (norm_coeffAux_le_one p k b))
  have hdvd : p ∣ a ↔ p ∣ b := (h.of_dvd (dvd_pow_self p hm)).dvd_iff dvd_rfl
  by_cases hb : p ∣ b
  · simp [coeffAux, hb, hdvd.mpr hb]
  · simpa only [coeffAux, hb, hdvd, ite_false] using
      norm_natCast_zpow_sub_natCast_zpow_le_of_modEq (L := K) h (hdvd.not.mpr hb) hb (-k)

/-- The coefficients at `b` and `p ^ m - b` agree up to the sign `(-1) ^ k`, modulo `p ^ m`. -/
private theorem norm_coeffAux_prime_pow_sub_sub_le (k : ℤ) {b m : ℕ} (hm : m ≠ 0)
    (hb : b ≤ p ^ m) :
    ‖coeffAux p K k (p ^ m - b) - (-1) ^ k * coeffAux p K k b‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hdvd : p ∣ p ^ m - b ↔ p ∣ b := Nat.dvd_sub_iff_right hb (dvd_pow_self p hm)
  by_cases hpb : p ∣ b
  · simp [coeffAux, hpb, hdvd.mpr hpb]
  have hneg : (-1 : K) ^ k * (b : K) ^ (-k) = (-(b : K)) ^ (-k) := by
    rw [neg_eq_neg_one_mul (b : K), mul_zpow, zpow_neg (-1 : K), ← inv_zpow, inv_neg_one]
  simp only [coeffAux, hpb, hdvd, ite_false]
  rw [hneg]
  refine (norm_zpow_sub_zpow_le_norm_sub (norm_natCast_eq_one_of_not_dvd (hdvd.not.mpr hpb))
    (by rw [norm_neg, norm_natCast_eq_one_of_not_dvd hpb]) _).trans ?_
  rw [sub_neg_eq_add, Nat.cast_sub hb, sub_add_cancel, Nat.cast_pow, norm_pow, norm_natCast_p]

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` dominates every power of
`z` up to its degree. -/
private theorem norm_pow_le_norm_one_sub_pow {z : K} {d : ℕ} (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ)
    {b : ℕ} (hb : b ≤ d * p ^ m) : ‖z ^ b‖ ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hpK : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_p]
    exact inv_lt_one_of_one_lt₀ one_lt_natCast_p
  have hden : ‖1 - z ^ (d * p ^ m)‖ = ‖z ^ d - 1‖ ^ p ^ m := by
    rw [norm_sub_rev, pow_mul]
    simpa only [add_sub_cancel] using
      norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK hz m
  rw [hden, norm_pow]
  obtain hz₁ | hz₁ := le_total ‖z‖ 1
  · exact (pow_le_one₀ (norm_nonneg _) hz₁).trans (one_le_pow₀ hz)
  · have hzd : ‖z‖ ^ d ≤ ‖z ^ d - 1‖ := by
      have h := IsUltrametricDist.norm_add_le_max (z ^ d - 1) 1
      rwa [sub_add_cancel, norm_one, max_eq_left hz, norm_pow] at h
    calc ‖z‖ ^ b ≤ ‖z‖ ^ (d * p ^ m) := pow_le_pow_right₀ hz₁ hb
      _ = (‖z‖ ^ d) ^ p ^ m := pow_mul _ _ _
      _ ≤ _ := by gcongr

private theorem one_le_norm_one_sub_pow {z : K} {d : ℕ} (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  have h := norm_pow_le_norm_one_sub_pow p hz m (Nat.zero_le _)
  rwa [pow_zero, norm_one] at h

private theorem one_sub_pow_ne_zero {z : K} {d : ℕ} (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 - z ^ (d * p ^ m) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_one_sub_pow p hz m))

/-- A quotient by `1 - z ^ (d * p ^ m)` of a polynomial of smaller degree with coefficients of norm
at most `C` has norm at most `C`. -/
private theorem norm_sum_div_le {z : K} {d : ℕ} (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) {a : ℕ → K}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ b < d * p ^ m, ‖a b‖ ≤ C) :
    ‖(∑ b ∈ range (d * p ^ m), a b * z ^ b) / (1 - z ^ (d * p ^ m))‖ ≤ C := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (one_sub_pow_ne_zero p hz m))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b hb ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (ha b (mem_range.mp hb))
    (norm_pow_le_norm_one_sub_pow p hz m (mem_range.mp hb).le) (norm_nonneg _) hC

/-- Refining the period `p ^ m` to `d * p ^ n` changes the approximant by at most `p ^ (-m)`. -/
private theorem norm_periodApprox_sub_le (k : ℤ) {z : K} {d : ℕ} (hz : 1 ≤ ‖z ^ d - 1‖)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖periodApprox p k (d * p ^ n) z - periodApprox p k (p ^ m) z‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have hN : d * p ^ n = p ^ m * (d * p ^ (n - m)) := by
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [periodApprox_eq_mod p k z (p ^ m) (d * p ^ (n - m)) (hN ▸ one_sub_pow_ne_zero p hz n), ← hN,
    periodApprox, ← sub_div, ← sum_sub_distrib]
  simp only [← sub_mul]
  exact norm_sum_div_le p hz n (by positivity) fun b _ ↦
    norm_coeffAux_sub_le p k (Nat.mod_modEq b (p ^ m)).symm

/-- The approximants are bounded by `1` off the residue disc of `1`. -/
theorem norm_modPolylogApprox_le_one (k : ℤ) (m : ℕ) {z : K} (hz : 1 ≤ ‖z - 1‖) :
    ‖modPolylogApprox p k m z‖ ≤ 1 := by
  have h := norm_sum_div_le p (d := 1) (by simpa using hz) m zero_le_one
    fun b _ ↦ norm_coeffAux_le_one (K := K) p k b
  simpa only [modPolylogApprox_eq_periodApprox, periodApprox, one_mul] using h

/-- Two approximants agree to the precision of the lower level, uniformly off the residue disc
of `1`. -/
theorem norm_modPolylogApprox_sub_le (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) {m n : ℕ} (hmn : m ≤ n) :
    ‖modPolylogApprox p k n z - modPolylogApprox p k m z‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  simpa only [modPolylogApprox_eq_periodApprox, one_mul] using
    norm_periodApprox_sub_le p k (d := 1) (by simpa using hz) hmn

/-- The symmetry `z ↦ z⁻¹` of the approximants, to the precision of their level. -/
private theorem norm_modPolylogApprox_inv_sub_le (k : ℤ) (m : ℕ) {z : K} (hz : 1 ≤ ‖z - 1‖)
    (hz₀ : z ≠ 0) :
    ‖modPolylogApprox p k m z⁻¹ - (-1) ^ (k + 1) * modPolylogApprox p k m z‖ ≤
      ((p : ℝ)⁻¹) ^ m := by
  obtain rfl | hm := eq_or_ne m 0
  · simp
  have hcoeff (n : ℕ) (hn : p ∣ n) : coeffAux p K k n = 0 := by simp [coeffAux, hn]
  -- Clearing negative powers reverses the order of the coefficients.
  have hnum : (∑ b ∈ range (p ^ m), coeffAux p K k b * z⁻¹ ^ b) * z ^ p ^ m =
      ∑ b ∈ range (p ^ m), coeffAux p K k (p ^ m - b) * z ^ b := by
    have h := sum_flip (n := p ^ m) fun b ↦ coeffAux p K k (p ^ m - b) * z ^ b
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, hcoeff 0 (dvd_zero p), Nat.sub_zero,
      hcoeff _ (dvd_pow_self p hm), zero_mul, zero_mul, add_zero, add_zero] at h
    rw [← h, sum_mul]
    refine sum_congr rfl fun b hb ↦ ?_
    have hb' := (mem_range.mp hb).le
    rw [Nat.sub_sub_self hb', mul_assoc, inv_pow, pow_sub₀ _ hz₀ hb', mul_comm (z ^ b)⁻¹]
  have hden : (1 - z⁻¹ ^ p ^ m) * z ^ p ^ m = -(1 - z ^ p ^ m) := by
    rw [sub_mul, ← mul_pow, inv_mul_cancel₀ hz₀, one_pow, one_mul, neg_sub]
  have hz' : 1 ≤ ‖z ^ 1 - 1‖ := by rwa [pow_one]
  have heq : modPolylogApprox p k m z⁻¹ - (-1) ^ (k + 1) * modPolylogApprox p k m z =
      (∑ b ∈ range (1 * p ^ m), -(coeffAux p K k (p ^ m - b) - (-1) ^ k * coeffAux p K k b) *
        z ^ b) / (1 - z ^ (1 * p ^ m)) := by
    simp only [modPolylogApprox_eq_periodApprox, periodApprox, one_mul]
    rw [← mul_div_mul_right _ _ (pow_ne_zero (p ^ m) hz₀), hnum, hden, div_neg, ← neg_div,
      ← mul_div_assoc, ← sub_div, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero)]
    ring
  rw [heq]
  refine norm_sum_div_le p hz' m (by positivity) fun b hb ↦ ?_
  rw [norm_neg]
  exact norm_coeffAux_prime_pow_sub_sub_le p k hm (by omega)

omit [NormedAlgebra ℚ_[p] K] in
/-- The distribution relation for the approximants of period `d * p ^ m`. -/
private theorem sum_periodApprox_pow_mul [CharZero K] (k : ℤ) {d : ℕ} (hd : ¬ p ∣ d) {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (z : K) (m : ℕ) :
    ∑ i ∈ range d, periodApprox p k (d * p ^ m) (ζ ^ i * z) =
      (d : K) ^ (1 - k) * modPolylogApprox p k m (z ^ d) := by
  have hd₀ : 0 < d := Nat.pos_of_ne_zero fun h ↦ hd (h ▸ dvd_zero p)
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd₀.ne'
  have hpow (i : ℕ) : (ζ ^ i * z) ^ (d * p ^ m) = (z ^ d) ^ p ^ m := by
    rw [pow_mul, mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
  have hcoeff (b : ℕ) : coeffAux p K k (d * b) = (d : K) ^ (-k) * coeffAux p K k b := by
    simp only [coeffAux, hp.out.dvd_mul, hd, false_or, Nat.cast_mul, mul_zpow, mul_ite, mul_zero]
  simp only [periodApprox, hpow, modPolylogApprox_eq_periodApprox]
  rw [← sum_div, ← mul_div_assoc, sum_comm, mul_sum]
  congr 1
  calc ∑ b ∈ range (d * p ^ m), ∑ i ∈ range d, coeffAux p K k b * (ζ ^ i * z) ^ b
    _ = ∑ b ∈ range (d * p ^ m), if d ∣ b then coeffAux p K k b * z ^ b * d else 0 := by
      refine sum_congr rfl fun b _ ↦ ?_
      rw [← mul_ite_zero, ← hζ.sum_range_pow_pow_eq b, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mul_pow, pow_right_comm]; ring
    _ = _ := by
      rw [sum_range_mul_ite_dvd (fun b ↦ coeffAux p K k b * z ^ b * d) hd₀]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [hcoeff, pow_mul, sub_eq_neg_add, zpow_add_one₀ hdK]
      ring

/-! ### The limit -/

variable [CompleteSpace K]

/-- Off the residue disc of `1` the rational approximants converge to the modified
polylogarithm. -/
theorem tendsto_modPolylogApprox (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) :
    Tendsto (fun m ↦ modPolylogApprox p k m z) atTop (𝓝 (modPolylogLimit p k z)) := by
  refine (cauchySeq_of_le_tendsto_0' _ (fun m n hmn ↦ ?_)
    (tendsto_inv_prime_pow p)).tendsto_limUnder
  rw [dist_comm, dist_eq_norm]
  exact norm_modPolylogApprox_sub_le p k hz hmn

/-- Off the residue disc of `1` the level-`m` approximant differs from the modified polylogarithm
by at most `p ^ (-m)`. -/
theorem norm_modPolylogLimit_sub_approx_le (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) (m : ℕ) :
    ‖modPolylogLimit p k z - modPolylogApprox p k m z‖ ≤ ((p : ℝ)⁻¹) ^ m :=
  le_of_tendsto ((tendsto_modPolylogApprox p k hz).sub_const _).norm
    (eventually_atTop.2 ⟨m, fun _ hn ↦ norm_modPolylogApprox_sub_le p k hz hn⟩)

/-- The modified polylogarithm is bounded by `1` off the residue disc of `1`. -/
theorem norm_modPolylogLimit_le_one (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) :
    ‖modPolylogLimit p k z‖ ≤ 1 := by
  simpa using norm_modPolylogLimit_sub_approx_le p k hz 0

/-- The approximants converge uniformly to the modified polylogarithm off the residue disc
of `1`. -/
theorem tendstoUniformlyOn_modPolylogApprox (k : ℤ) :
    TendstoUniformlyOn (fun m (z : K) ↦ modPolylogApprox p k m z) (modPolylogLimit p k) atTop
      {z | 1 ≤ ‖z - 1‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_inv_prime_pow p).eventually_lt_const hε] with m hm z hz
  rw [dist_eq_norm]
  exact (norm_modPolylogLimit_sub_approx_le p k hz m).trans_lt hm

/-- The modified polylogarithm is continuous off the residue disc of `1`. -/
theorem continuousOn_modPolylogLimit (k : ℤ) :
    ContinuousOn (modPolylogLimit p k : K → K) {z | 1 ≤ ‖z - 1‖} := by
  refine (tendstoUniformlyOn_modPolylogApprox p k).continuousOn (Frequently.of_forall fun m ↦ ?_)
  simp only [modPolylogApprox_def]
  refine ContinuousOn.div (continuousOn_finsetSum _ fun b _ ↦ ?_) (by fun_prop) fun z hz ↦ ?_
  · split_ifs <;> fun_prop
  · simpa using one_sub_pow_ne_zero p (d := 1) (by simpa using hz) m

/-- The modified polylogarithm vanishes at `0`. -/
@[simp]
theorem modPolylogLimit_zero (k : ℤ) : modPolylogLimit p k (0 : K) = 0 :=
  tendsto_nhds_unique (tendsto_modPolylogApprox p k (by simp)) (by simp)

/-- On the open unit disc the modified polylogarithm is the polylogarithm series with the
exponents divisible by `p` removed. -/
theorem modPolylogLimit_eq_tsum (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    modPolylogLimit p k z = ∑' b : ℕ, if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hsum : Summable fun b : ℕ ↦ if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hz).of_norm_bounded fun b ↦ ?_
    have h := mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) b)
      (norm_coeffAux_le_one (K := K) p k b)
    simpa only [coeffAux, ← norm_pow, ← norm_mul, ite_mul, zero_mul] using h
  have hlevel : Tendsto (fun m : ℕ ↦ p ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have h := (hsum.hasSum.tendsto_sum_nat.comp hlevel).div
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp hlevel).const_sub 1) (by simp)
  rw [sub_zero, div_one] at h
  exact tendsto_nhds_unique (tendsto_modPolylogApprox p k (one_le_norm_sub_one hz)) h

/-- **Inversion.** Off the residue disc of `1` the modified polylogarithm of weight `k` satisfies
`ℓ_k(z⁻¹) = (-1) ^ (k + 1) * ℓ_k(z)`. -/
theorem modPolylogLimit_inv (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) :
    modPolylogLimit p k z⁻¹ = (-1) ^ (k + 1) * modPolylogLimit p k z := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain rfl | hz₀ := eq_or_ne z 0
  · simp
  refine sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_modPolylogApprox p k (one_le_norm_inv_sub_one hz hz₀)).sub
      ((tendsto_modPolylogApprox p k hz).const_mul _)) ?_)
  exact squeeze_zero_norm (fun m ↦ norm_modPolylogApprox_inv_sub_le p k m hz hz₀)
    (tendsto_inv_prime_pow p)

/-- The modified polylogarithm tends to `0` at infinity. -/
theorem tendsto_modPolylogLimit_cobounded (k : ℤ) :
    Tendsto (modPolylogLimit p k : K → K) (Bornology.cobounded K) (𝓝 0) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  -- Near `0` the function is continuous, and inversion exchanges `0` and infinity.
  have hmem : {z : K | 1 ≤ ‖z - 1‖} ∈ 𝓝 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : K) one_pos] with z hz
    exact one_le_norm_sub_one (mem_ball_zero_iff.mp hz)
  have hcont := ((continuousOn_modPolylogLimit (K := K) p k).continuousAt hmem).tendsto
  rw [modPolylogLimit_zero] at hcont
  have h := ((hcont.comp tendsto_inv₀_cobounded).const_mul ((-1 : K) ^ (k + 1)))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
  have hz₁ : 1 ≤ ‖z⁻¹ - 1‖ :=
    one_le_norm_sub_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
  simpa using (modPolylogLimit_inv p k hz₁).symm

/-- In weight zero the modified polylogarithm is the rational function
`z / (1 - z) - z ^ p / (1 - z ^ p)`. -/
theorem modPolylogLimit_weight_zero {z : K} (hz : 1 ≤ ‖z - 1‖) :
    modPolylogLimit p 0 z = z / (1 - z) - z ^ p / (1 - z ^ p) := by
  have hz' : 1 ≤ ‖z ^ 1 - 1‖ := by rwa [pow_one]
  have h₁ : 1 - z ≠ 0 := by simpa using one_sub_pow_ne_zero p hz' 0
  have hp₁ : 1 - z ^ p ≠ 0 := by simpa using one_sub_pow_ne_zero p hz' 1
  refine tendsto_nhds_unique ((tendsto_modPolylogApprox p 0 hz).comp (tendsto_add_atTop_nat 1))
    (tendsto_const_nhds.congr fun m ↦ ?_)
  have hm : 1 - z ^ (p * p ^ m) ≠ 0 := by
    simpa [pow_succ'] using one_sub_pow_ne_zero p hz' (m + 1)
  -- The numerator is a geometric sum from which the multiples of `p` are removed.
  have hsum : ∑ b ∈ range (p * p ^ m), (if p ∣ b then 0 else (b : K) ^ (-(0 : ℤ)) * z ^ b) =
      ∑ b ∈ range (p * p ^ m), z ^ b - ∑ j ∈ range (p ^ m), (z ^ p) ^ j := by
    simp_rw [← pow_mul]
    rw [← sum_range_mul_ite_dvd (fun b ↦ z ^ b) hp.out.pos, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hgeom : (∑ b ∈ range (p * p ^ m), z ^ b) * (1 - z) = 1 - z ^ (p * p ^ m) :=
    geom_sum_mul_neg _ _
  have hgeom' : (∑ j ∈ range (p ^ m), (z ^ p) ^ j) * (1 - z ^ p) = 1 - z ^ (p * p ^ m) := by
    rw [geom_sum_mul_neg, pow_mul]
  rw [Function.comp_apply, modPolylogApprox_def, pow_succ', hsum, sub_div,
    ← hgeom, div_mul_cancel_left₀ (left_ne_zero_of_mul (hgeom ▸ hm)), hgeom, ← hgeom',
    div_mul_cancel_left₀ (left_ne_zero_of_mul (hgeom' ▸ hm))]
  field_simp
  ring

/-- **Reduction modulo `p`.** Off the residue disc of `1` the modified polylogarithm of weight `k`
is congruent modulo `p` to the finite polylogarithm `∑_{0 < b < p} b ^ (-k) * z ^ b` divided by
`1 - z ^ p`. -/
theorem norm_modPolylogLimit_sub_div_le (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) :
    ‖modPolylogLimit p k z - (∑ b ∈ Ico 1 p, (b : K) ^ (-k) * z ^ b) / (1 - z ^ p)‖ ≤
      (p : ℝ)⁻¹ := by
  have h := norm_modPolylogLimit_sub_approx_le p k hz 1
  have hsum : ∑ b ∈ range p, (if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b) =
      ∑ b ∈ Ico 1 p, (b : K) ^ (-k) * z ^ b := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]
    simp only [dvd_zero, ite_true, zero_add]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2)]
  rwa [modPolylogApprox_def, pow_one, pow_one, hsum] at h

/-- **Distribution relation.** For a primitive `d`-th root of unity `ζ` with `p ∤ d`, the modified
polylogarithm of weight `k` satisfies `∑_{i < d} ℓ_k(ζ ^ i * z) = d ^ (1 - k) * ℓ_k(z ^ d)` when
`z ^ d` lies off the residue disc of `1`; all the arguments `ζ ^ i * z` then do too. -/
theorem sum_modPolylogLimit_pow_mul (k : ℤ) {d : ℕ} (hd : ¬ p ∣ d) {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) {z : K} (hz : 1 ≤ ‖z ^ d - 1‖) :
    ∑ i ∈ range d, modPolylogLimit p k (ζ ^ i * z) =
      (d : K) ^ (1 - k) * modPolylogLimit p k (z ^ d) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hpow (i : ℕ) : (ζ ^ i * z) ^ d = z ^ d := by
    rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
  have hlim (i : ℕ) : Tendsto (fun m ↦ periodApprox p k (d * p ^ m) (ζ ^ i * z)) atTop
      (𝓝 (modPolylogLimit p k (ζ ^ i * z))) := by
    have hz' : 1 ≤ ‖(ζ ^ i * z) ^ d - 1‖ := by rwa [hpow]
    have hz₁ : 1 ≤ ‖ζ ^ i * z - 1‖ :=
      not_lt.mp fun h ↦ hz'.not_gt (norm_pow_sub_one_lt_one h d)
    have h := squeeze_zero_norm (fun m ↦ norm_periodApprox_sub_le p k hz' (le_refl m))
      (tendsto_inv_prime_pow p)
    simpa [modPolylogApprox_eq_periodApprox] using h.add (tendsto_modPolylogApprox p k hz₁)
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ ↦ hlim i) ?_
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  simpa only [sum_periodApprox_pow_mul p k hd hζ z] using
    (tendsto_modPolylogApprox p k hz).const_mul ((d : K) ^ (1 - k))

end NormedField

/-! ### The derivative -/

section Derivative

variable [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

omit [NormedAlgebra ℚ_[p] K] in
/-- On the closed unit ball `z * (w ^ n - z ^ n)` is `n * z ^ n * (w - z)` up to a quadratic
error. -/
private theorem norm_mul_pow_sub_pow_sub_le [IsUltrametricDist K] {w z : K} (hw : ‖w‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖z * (w ^ n - z ^ n) - n * z ^ n * (w - z)‖ ≤ ‖w - z‖ ^ 2 := by
  obtain _ | n := n
  · simp
  have heq : z * (w ^ (n + 1) - z ^ (n + 1)) - (n + 1 : ℕ) * z ^ (n + 1) * (w - z) =
      z * (w ^ (n + 1) - z ^ (n + 1) - (n + 1 : ℕ) * z ^ n * (w - z)) := by ring
  rw [heq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (norm_pow_sub_pow_sub_mul_le_sq hw hz n)

/-- The numerators of the approximants of weights `k + 1` and `k` satisfy the differential recursion
up to a quadratic error. -/
private theorem norm_mul_sum_sub_sum_sub_le [IsUltrametricDist K] (k : ℤ) (N : ℕ) {w z : K}
    (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z * (∑ b ∈ range N, coeffAux p K (k + 1) b * w ^ b -
        ∑ b ∈ range N, coeffAux p K (k + 1) b * z ^ b) -
      (∑ b ∈ range N, coeffAux p K k b * z ^ b) * (w - z)‖ ≤ ‖w - z‖ ^ 2 := by
  rw [← sum_sub_distrib, mul_sum, sum_mul, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ ↦ ?_
  have hcoeff : coeffAux p K k b = coeffAux p K (k + 1) b * b := by
    unfold coeffAux
    split_ifs with hb
    · simp
    · have hb₀ : (b : K) ≠ 0 :=
        norm_ne_zero_iff.mp ((norm_natCast_eq_one_of_not_dvd hb).trans_ne one_ne_zero)
      rw [← zpow_add_one₀ hb₀]
      congr 1
      ring
  have heq : z * (coeffAux p K (k + 1) b * w ^ b - coeffAux p K (k + 1) b * z ^ b) -
      coeffAux p K k b * z ^ b * (w - z) =
      coeffAux p K (k + 1) b * (z * (w ^ b - z ^ b) - b * z ^ b * (w - z)) := by
    rw [hcoeff]
    ring
  rw [heq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coeffAux_le_one p _ b)).trans
    (norm_mul_pow_sub_pow_sub_le hw hz b)

/-- The power `z ^ p ^ m` has derivative zero to precision `p ^ (-m)`, up to a quadratic error. -/
private theorem norm_mul_pow_prime_pow_sub_le [IsUltrametricDist K] (m : ℕ) {w z : K}
    (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z * (w ^ p ^ m - z ^ p ^ m)‖ ≤ max (‖w - z‖ ^ 2) (((p : ℝ)⁻¹) ^ m) := by
  have h := IsUltrametricDist.norm_add_le_max
    (z * (w ^ p ^ m - z ^ p ^ m) - (p ^ m : ℕ) * z ^ p ^ m * (w - z))
    ((p ^ m : ℕ) * z ^ p ^ m * (w - z))
  rw [sub_add_cancel] at h
  refine h.trans (max_le_max (norm_mul_pow_sub_pow_sub_le hw hz _) ?_)
  rw [mul_assoc, norm_mul, Nat.cast_pow, norm_pow, norm_natCast_p, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hw hz)))

/-- Up to an error which is quadratic in `w - z` uniformly in `m`, and up to precision `p ^ (-m)`,
the approximant `f_{k+1,m}` has derivative `f_{k,m}(z) / z` at `z`. -/
private theorem norm_mul_modPolylogApprox_sub_sub_le (k : ℤ) (m : ℕ) {w z : K} (hw : ‖w‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (hw₁ : 1 ≤ ‖w - 1‖) (hz₁ : 1 ≤ ‖z - 1‖) :
    ‖z * (modPolylogApprox p (k + 1) m w - modPolylogApprox p (k + 1) m z) -
        modPolylogApprox p k m z * (w - z)‖ ≤ max (‖w - z‖ ^ 2) (((p : ℝ)⁻¹) ^ m) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hDw : 1 - w ^ p ^ m ≠ 0 := by
    simpa using one_sub_pow_ne_zero p (d := 1) (by simpa using hw₁) m
  have hDz : 1 - z ^ p ^ m ≠ 0 := by
    simpa using one_sub_pow_ne_zero p (d := 1) (by simpa using hz₁) m
  have hDw₁ : 1 ≤ ‖1 - w ^ p ^ m‖ := by
    simpa using one_le_norm_one_sub_pow p (d := 1) (by simpa using hw₁) m
  have hcross : ‖(w - z) * (w ^ p ^ m - z ^ p ^ m)‖ ≤ ‖w - z‖ ^ 2 := by
    rw [norm_mul, sq]
    gcongr
    exact norm_pow_sub_pow_le_norm_sub hw hz _
  -- The quotient rule: the numerator varies, and so do the two occurrences of the denominator.
  have hsplit : z * (modPolylogApprox p (k + 1) m w - modPolylogApprox p (k + 1) m z) -
      modPolylogApprox p k m z * (w - z) =
      (z * (∑ b ∈ range (p ^ m), coeffAux p K (k + 1) b * w ^ b -
          ∑ b ∈ range (p ^ m), coeffAux p K (k + 1) b * z ^ b) -
        (∑ b ∈ range (p ^ m), coeffAux p K k b * z ^ b) * (w - z) +
        (modPolylogApprox p k m z * ((w - z) * (w ^ p ^ m - z ^ p ^ m)) +
          modPolylogApprox p (k + 1) m z * (z * (w ^ p ^ m - z ^ p ^ m)))) /
      (1 - w ^ p ^ m) := by
    simp only [modPolylogApprox_eq_periodApprox, periodApprox]
    field_simp
    ring
  rw [hsplit, norm_div]
  refine (div_le_self (norm_nonneg _) hDw₁).trans ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((norm_mul_sum_sub_sum_sub_le p k _ hw hz).trans (le_max_left _ _)) ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_modPolylogApprox_le_one p _ m hz₁)).trans
      (hcross.trans (le_max_left _ _))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_modPolylogApprox_le_one p _ m hz₁)).trans
      (norm_mul_pow_prime_pow_sub_le p m hw hz)

variable [CompleteSpace K]

private theorem hasDerivAt_modPolylogLimit_of_norm_le_one (k : ℤ) {z : K} (hz₁ : 1 ≤ ‖z - 1‖)
    (hz : ‖z‖ ≤ 1) (hz₀ : z ≠ 0) :
    HasDerivAt (modPolylogLimit p (k + 1)) (modPolylogLimit p k z / z) z := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound ‖z‖⁻¹ ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub z one_lt_two)
  filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
  rw [mem_ball_iff_norm] at hw
  have hw' : ‖w‖ ≤ 1 := IsUltrametricDist.norm_le_of_norm_sub_le hz hw.le
  have hw₁ : 1 ≤ ‖w - 1‖ := by
    by_contra! h
    have h' := IsUltrametricDist.norm_add_le_max (z - w) (w - 1)
    rw [sub_add_sub_cancel, norm_sub_rev z w] at h'
    exact (h'.trans_lt (max_lt hw h)).not_ge hz₁
  have hle : ‖z * (modPolylogLimit p (k + 1) w - modPolylogLimit p (k + 1) z) -
      modPolylogLimit p k z * (w - z)‖ ≤ ‖w - z‖ ^ 2 := by
    have hlim := ((((tendsto_modPolylogApprox p (k + 1) hw₁).sub
      (tendsto_modPolylogApprox p (k + 1) hz₁)).const_mul z).sub
      ((tendsto_modPolylogApprox p k hz₁).mul_const (w - z))).norm
    have hbound := (tendsto_const_nhds (x := ‖w - z‖ ^ 2)).max (tendsto_inv_prime_pow p)
    rw [max_eq_left (by positivity)] at hbound
    exact le_of_tendsto_of_tendsto' hlim hbound fun m ↦
      norm_mul_modPolylogApprox_sub_sub_le p k m hw' hz hw₁ hz₁
  have heq : modPolylogLimit p (k + 1) w - modPolylogLimit p (k + 1) z -
      (w - z) • (modPolylogLimit p k z / z) =
      z⁻¹ * (z * (modPolylogLimit p (k + 1) w - modPolylogLimit p (k + 1) z) -
        modPolylogLimit p k z * (w - z)) := by
    rw [smul_eq_mul]
    field_simp
  rw [heq, norm_mul, norm_inv, norm_pow, norm_norm]
  gcongr

/-- **The differential recursion.** Off the residue disc of `1` and away from `0`, the modified
polylogarithms satisfy `z * ℓ_{k+1}'(z) = ℓ_k(z)`. -/
theorem hasDerivAt_modPolylogLimit (k : ℤ) {z : K} (hz : 1 ≤ ‖z - 1‖) (hz₀ : z ≠ 0) :
    HasDerivAt (modPolylogLimit p (k + 1)) (modPolylogLimit p k z / z) z := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain hz₁ | hz₁ := le_or_gt ‖z‖ 1
  · exact hasDerivAt_modPolylogLimit_of_norm_le_one p k hz hz₁ hz₀
  -- Outside the closed unit ball, transport the closed-ball case along `z ↦ z⁻¹`.
  have hlt {w : K} (hw : 1 < ‖w‖) : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hder := ((hasDerivAt_modPolylogLimit_of_norm_le_one p k (one_le_norm_inv_sub_one hz hz₀)
    (hlt hz₁).le (inv_ne_zero hz₀)).comp z (hasDerivAt_inv hz₀)).const_mul ((-1 : K) ^ (k + 1 + 1))
  refine (hder.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz₁] with w hw
    simpa using modPolylogLimit_inv p (k + 1) (one_le_norm_sub_one (hlt hw))
  · have hsign : (-1 : K) ^ (k + 1 + 1) * (-1) ^ (k + 1) = -1 := by
      rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), mul_right_comm, ← mul_zpow]
      simp
    rw [modPolylogLimit_inv p k hz]
    calc _ = -((-1 : K) ^ (k + 1 + 1) * (-1) ^ (k + 1)) * (modPolylogLimit p k z / z) := by
          field_simp
      _ = _ := by rw [hsign, neg_neg, one_mul]

end Derivative

end TauCeti
