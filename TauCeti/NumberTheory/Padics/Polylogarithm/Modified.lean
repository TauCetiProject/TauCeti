/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# The modified p-adic polylogarithm

The series `∑_{p ∤ b} z^b / b^k` on the open unit disc has a bounded extension to the integral
points outside the residue disc of `1`. Grouping exponents modulo `p^m` gives rational
approximants with denominator `1 - z^(p^m)`. The coefficients of the grouped series are
constant on each residue class to precision `p^(-m)`, giving a uniform error bound on this
larger domain. At `m = 1` the bound gives the finite polylogarithm reduction.

This is the rational approximation construction of Garoufalidis, Scholze, Wheeler and Zagier,
*The Habiro ring of a number field*, §2.1, Lemma 2.1 (arXiv:2412.04241).
-/

public section

open Filter Finset Topology

namespace TauCeti

variable (p : ℕ) {K : Type*}

private noncomputable def modPolylogTerm {L : Type*} [Field L] (k : ℤ) (z : L) (b : ℕ) : L :=
  if p ∣ b then 0 else (b : L) ^ (-k) * z ^ b

/-- The level-`m` rational approximation to the modified polylogarithm of weight `k`.
Terms with exponent divisible by `p` are omitted. -/
noncomputable def modPolylogApprox [Field K] (k : ℤ) (m : ℕ) (z : K) : K :=
  (∑ b : Fin (p ^ m), modPolylogTerm p k z b.val) / (1 - z ^ p ^ m)

theorem modPolylogApprox_def [Field K] (k : ℤ) (m : ℕ) (z : K) :
    modPolylogApprox p k m z =
      (∑ b : Fin (p ^ m), if p ∣ b.val then 0 else (b.val : K) ^ (-k) * z ^ b.val) /
        (1 - z ^ p ^ m) :=
  (rfl)

/-- There are no exponents prime to `p` in the level-zero numerator. -/
@[simp]
theorem modPolylogApprox_level_zero [Field K] (k : ℤ) (z : K) :
    modPolylogApprox p k 0 z = 0 := by
  simp [modPolylogApprox_def]

private theorem modPolylogApprox_add [Field K] (k : ℤ) (z : K) (m r : ℕ) :
    modPolylogApprox p k (m + r) z =
      (∑ j : Fin (p ^ r), ∑ b : Fin (p ^ m), modPolylogTerm p k z (b.val + p ^ m * j.val)) /
        (1 - z ^ (p ^ m * p ^ r)) := by
  rw [modPolylogApprox, pow_add]
  congr 1
  let e : Fin (p ^ r) × Fin (p ^ m) ≃ Fin (p ^ m * p ^ r) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
  rw [← Fintype.sum_prod_type (f := fun jb : Fin (p ^ r) × Fin (p ^ m) ↦
    modPolylogTerm p k z (jb.2.val + p ^ m * jb.1.val))]
  refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
  obtain ⟨jb, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  simp [e]

private theorem modPolylogApprox_common_denominator [Field K] (k : ℤ) (z : K) (m r : ℕ)
    (h : 1 - z ^ (p ^ m * p ^ r) ≠ 0) :
    modPolylogApprox p k m z =
      (∑ j : Fin (p ^ r), ∑ b : Fin (p ^ m), modPolylogTerm p k z b.val *
        z ^ (p ^ m * j.val)) / (1 - z ^ (p ^ m * p ^ r)) := by
  have hsmall : 1 - z ^ p ^ m ≠ 0 := by
    intro he
    apply h
    rw [pow_mul, ← sub_eq_zero.mp he, one_pow, sub_self]
  rw [modPolylogApprox, div_eq_div_iff hsmall h]
  -- The numerator at level `m` is multiplied by the geometric sum of all block shifts.
  have hgeom : (∑ j : Fin (p ^ r), z ^ (p ^ m * j.val)) * (1 - z ^ p ^ m) =
      1 - z ^ (p ^ m * p ^ r) := by
    simp_rw [pow_mul z (p ^ m)]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_mul_neg, ← pow_mul]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.mul_sum, mul_assoc, hgeom]

variable [hp : Fact p.Prime] [NormedField K] [NormedAlgebra ℚ_[p] K]

private theorem norm_modPolylogCoeff_sub_le {a : ℕ} (ha : ¬ p ∣ a)
    (k : ℤ) (m j : ℕ) (hm : m ≠ 0) :
    ‖((a + p ^ m * j : ℕ) : K) ^ (-k) - (a : K) ^ (-k)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hunit (b : ℕ) (hb : ¬ p ∣ b) : ‖(b : K)‖ = 1 := by
    rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hb
  let x : K := ((a + p ^ m * j : ℕ) : K)
  let y : K := (a : K)
  have hy : ‖y‖ = 1 := hunit a ha
  have hdiff : ‖x - y‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    dsimp only [x, y]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_left, norm_mul, norm_pow,
      norm_natCast_p (p := p)]
    apply mul_le_of_le_one_right (by positivity)
    exact IsUltrametricDist.norm_natCast_le_one K j
  have hd : p ∣ p ^ m * j := (dvd_pow_self _ hm).trans (dvd_mul_right _ _)
  have hx : ‖x‖ = 1 := hunit (a + p ^ m * j) ((Nat.dvd_add_iff_left hd).not.mp ha)
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hratio : ‖x / y‖ = 1 := by simp [norm_div, hx, hy]
  have h := norm_zpow_sub_one_le_norm_sub_one hratio (-k)
  rw [div_zpow, div_sub_one (zpow_ne_zero _ hy₀), div_sub_one hy₀, norm_div, norm_div,
    norm_zpow, hy, one_zpow, div_one, div_one] at h
  exact h.trans hdiff

private theorem norm_modPolylogTerm_le (k : ℤ) (z : K) (b : ℕ) :
    ‖modPolylogTerm p k z b‖ ≤ ‖z‖ ^ b := by
  unfold modPolylogTerm
  split_ifs with hb
  · simp
  · have hnorm : ‖(b : K)‖ = 1 := by
      rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
      exact hp.out.coprime_iff_not_dvd.mpr hb
    rw [norm_mul, norm_zpow, hnorm, one_zpow, one_mul, norm_pow]

/-- Each approximation has integral values on the integral locus off the residue disc of `1`. -/
theorem norm_modPolylogApprox_le_one (k : ℤ) (m : ℕ) {z : K} (hz₁ : ‖z - 1‖ = 1) :
    ‖modPolylogApprox p k m z‖ ≤ 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hz : ‖z‖ ≤ 1 := IsUltrametricDist.norm_le_of_norm_sub_le (norm_one (α := K)).le hz₁.le
  have hpK : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_eq_norm_padic (p := p)]
    exact Padic.norm_p_lt_one
  have hden : ‖1 - z ^ p ^ m‖ = 1 := by
    rw [norm_sub_rev]
    simpa only [add_sub_cancel, hz₁, one_pow] using
      norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK hz₁.ge m
  rw [modPolylogApprox, norm_div, hden, div_one]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ ↦
    (norm_modPolylogTerm_le p k z b.val).trans (pow_le_one₀ (norm_nonneg _) hz)

/-- Two approximations agree to the precision of the lower level, uniformly for integral
arguments outside the residue disc of `1`. -/
theorem norm_modPolylogApprox_sub_le (k : ℤ) {z : K} (hz₁ : ‖z - 1‖ = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖modPolylogApprox p k n z - modPolylogApprox p k m z‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using norm_modPolylogApprox_le_one p k n hz₁
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hz : ‖z‖ ≤ 1 := IsUltrametricDist.norm_le_of_norm_sub_le (norm_one (α := K)).le hz₁.le
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hpK : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_eq_norm_padic (p := p)]
    exact Padic.norm_p_lt_one
  have hden : ‖1 - z ^ (p ^ m * p ^ r)‖ = 1 := by
    rw [← pow_add, norm_sub_rev]
    simpa only [add_sub_cancel, hz₁, one_pow] using
      norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK hz₁.ge (m + r)
  have hden₀ : 1 - z ^ (p ^ m * p ^ r) ≠ 0 := norm_ne_zero_iff.mp (hden.trans_ne one_ne_zero)
  rw [modPolylogApprox_add, modPolylogApprox_common_denominator p k z m r hden₀,
    ← sub_div, norm_div, hden, div_one, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ ↦ ?_
  have hd : p ∣ p ^ m * j.val := (dvd_pow_self _ hm).trans (dvd_mul_right _ _)
  by_cases hb : p ∣ b.val
  · simp only [modPolylogTerm, ite_eq_left hb, ite_eq_left (Nat.dvd_add_iff_left hd |>.mp hb),
      zero_mul, sub_self, norm_zero]
    positivity
  · simp only [modPolylogTerm, ite_eq_right hb,
      ite_eq_right ((Nat.dvd_add_iff_left hd).not.mp hb), pow_add]
    rw [← mul_assoc, ← sub_mul, ← sub_mul, norm_mul, norm_mul]
    have hpows (i : ℕ) : ‖z ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    calc
      _ ≤ ‖((b.val + p ^ m * j.val : ℕ) : K) ^ (-k) - (b.val : K) ^ (-k)‖ * 1 * 1 := by
        gcongr <;> apply hpows
      _ ≤ _ := by simpa only [mul_one] using norm_modPolylogCoeff_sub_le p hb k m j.val hm

/-- The modified polylogarithm on the closed unit disc outside the residue disc of `1`,
given by the limit of its rational approximants. -/
noncomputable def modPolylogLimit (k : ℤ) (z : {z : K // ‖z - 1‖ = 1}) : K :=
  limUnder atTop fun m ↦ modPolylogApprox p k m z.val

variable [CompleteSpace K]

/-- The rational approximants converge to the modified polylogarithm. -/
theorem tendsto_modPolylogApprox (k : ℤ) {z : K} (hz₁ : ‖z - 1‖ = 1) :
    Tendsto (fun m ↦ modPolylogApprox p k m z) atTop (𝓝 (modPolylogLimit p k ⟨z, hz₁⟩)) := by
  have hr : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    simpa only [Padic.norm_p] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hr).2 ε hε)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_modPolylogApprox_sub_le p k hz₁ hn).trans_lt (hM _ le_rfl)

/-- The level-`m` approximant differs from the limit by at most `p^(-m)` on its full domain. -/
theorem norm_modPolylogLimit_sub_approx_le (k : ℤ) {z : K} (hz₁ : ‖z - 1‖ = 1)
    (m : ℕ) :
    ‖modPolylogLimit p k ⟨z, hz₁⟩ - modPolylogApprox p k m z‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  refine le_of_tendsto ((tendsto_modPolylogApprox p k hz₁).sub_const _).norm ?_
  exact eventually_atTop.2 ⟨m, fun _ hn ↦ norm_modPolylogApprox_sub_le p k hz₁ hn⟩

/-- The modified polylogarithm takes integral values throughout its domain. -/
theorem norm_modPolylogLimit_le_one (k : ℤ) {z : K} (hz₁ : ‖z - 1‖ = 1) :
    ‖modPolylogLimit p k ⟨z, hz₁⟩‖ ≤ 1 :=
  le_of_tendsto' (tendsto_modPolylogApprox p k hz₁).norm
    fun m ↦ norm_modPolylogApprox_le_one p k m hz₁

/-- The approximants converge uniformly throughout the integral locus off the residue disc
of `1`. -/
theorem tendstoUniformly_modPolylogApprox (k : ℤ) :
    TendstoUniformly (fun m (z : {z : K // ‖z - 1‖ = 1}) ↦ modPolylogApprox p k m z.val)
      (modPolylogLimit p k) atTop := by
  have hr : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    simpa only [Padic.norm_p] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hr).2 ε hε] with m hm z
  rw [dist_eq_norm]
  exact (norm_modPolylogLimit_sub_approx_le p k z.property m).trans_lt hm

/-- The modified polylogarithm is continuous on the closed unit disc outside the residue
disc of `1`. -/
theorem continuous_modPolylogLimit (k : ℤ) :
    Continuous (modPolylogLimit p k : {z : K // ‖z - 1‖ = 1} → K) := by
  refine (tendstoUniformly_modPolylogApprox (K := K) p k).continuous
    (Frequently.of_forall fun m ↦ ?_)
  simp only [modPolylogApprox_def]
  apply Continuous.div
  · apply continuous_finsetSum
    intro b _
    split_ifs <;> fun_prop
  · fun_prop
  · intro z
    have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    have hpK : ‖(p : K)‖ < 1 := by
      rw [norm_natCast_eq_norm_padic (p := p)]
      exact Padic.norm_p_lt_one
    have hden : ‖(z : K) ^ p ^ m - 1‖ = 1 := by
      simpa only [add_sub_cancel, z.property, one_pow] using
        norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK z.property.ge m
    exact sub_ne_zero.mpr (sub_ne_zero.mp (norm_ne_zero_iff.mp (hden.trans_ne one_ne_zero))).symm

/-- On the open unit disc the modified polylogarithm has the series obtained by deleting all
terms with exponent divisible by `p`. -/
theorem modPolylogLimit_eq_tsum (k : ℤ) {z : K} (hz : ‖z‖ < 1) :
    modPolylogLimit p k ⟨z, by
      have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
      rw [norm_sub_rev, norm_one_sub_of_norm_lt_one hz]⟩ =
      ∑' b : ℕ, if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b := by
  have hsum : Summable (modPolylogTerm p k z) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hz).of_norm_bounded
      (norm_modPolylogTerm_le p k z)
  have hlevels : Tendsto (fun m : ℕ ↦ p ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  have hnum := hsum.hasSum.tendsto_sum_nat.comp hlevels
  have hpow := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp hlevels
  have hden := tendsto_const_nhds.sub hpow (a := (1 : K))
  have ht := hnum.div hden (by simp)
  have hz₁ : ‖z - 1‖ = 1 := by
    have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
    rw [norm_sub_rev, norm_one_sub_of_norm_lt_one hz]
  apply tendsto_nhds_unique (tendsto_modPolylogApprox p k hz₁)
  simp only [modPolylogApprox, Fin.sum_univ_eq_sum_range (modPolylogTerm p k z)]
  simpa only [Function.comp_def, sub_zero, div_one, Pi.div_def, modPolylogTerm] using ht

/-- The reduction modulo `p` of the modified polylogarithm on the integral locus off the
residue disc of `1` is given by the weight-`k` finite sum divided by `1 - z^p`. -/
theorem modPolylogLimit_reduction (k : ℤ) {z : K} (hz₁ : ‖z - 1‖ = 1) :
    ‖modPolylogLimit p k ⟨z, hz₁⟩ -
      (∑ b ∈ Ico 1 p, (b : K) ^ (-k) * z ^ b) / (1 - z ^ p)‖ ≤ (p : ℝ)⁻¹ := by
  have h := norm_modPolylogLimit_sub_approx_le p k hz₁ 1
  rw [modPolylogApprox_def, pow_one, pow_one,
    Fin.sum_univ_eq_sum_range (fun b : ℕ ↦ if p ∣ b then 0 else (b : K) ^ (-k) * z ^ b)] at h
  convert h using 4
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (by omega : 0 ≤ 1) hp.out.one_lt.le]
  simp only [Nat.Ico_succ_singleton, sum_singleton, dvd_zero, ite_true, zero_add]
  exact sum_congr rfl fun b hb ↦ by
    have h := mem_Ico.mp hb
    simp [Nat.not_dvd_of_pos_of_lt (by omega : 0 < b) h.2]

end TauCeti
