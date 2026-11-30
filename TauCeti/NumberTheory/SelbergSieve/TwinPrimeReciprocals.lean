/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.AbelSummation
import TauCeti.NumberTheory.SelbergSieve.PrimePairs

/-!
# Brun's reciprocal convergence theorem

The reciprocals of the smaller members of twin-prime pairs form a summable family, as do the
sums of the reciprocals of both members. Abel summation converts Selberg's counting bound
`O(x / log² x)` into the integrable majorant `1 / (x log² x)`.

See D. R. Heath-Brown, *Lectures on sieves*, Corollary 3.3, p. 21,
<https://arxiv.org/abs/math/0209360>.
-/

public section

open Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace TauCeti

private def twinPrimeIndicator (n : ℕ) : ℝ :=
  if n.Prime ∧ (n + 2).Prime then 1 else 0

private lemma twinPrimeIndicator_nonneg (n : ℕ) : 0 ≤ twinPrimeIndicator n := by
  unfold twinPrimeIndicator
  split_ifs <;> norm_num

private lemma sum_twinPrimeIndicator (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, twinPrimeIndicator k =
      ({p ∈ Nat.primesLE n | (p + 2).Prime}.card : ℝ) := by
  classical
  rw [Nat.primesLE_eq_filter_Ioc_zero, ← Finset.Icc_add_one_left_eq_Ioc,
    Finset.filter_filter]
  simp [twinPrimeIndicator]

private lemma inv_mul_sum_twinPrimeIndicator_le_one (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, twinPrimeIndicator k ≤ 1 := by
  have hsum : ∑ k ∈ Finset.Icc 1 n, twinPrimeIndicator k ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _hk
        simp only [twinPrimeIndicator]
        split_ifs <;> norm_num
      _ = n := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc
      _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma twinPrime_deriv_growth
    (hderiv : ∀ t : ℝ, 0 < t → deriv (fun x : ℝ ↦ ‖x⁻¹‖) t = -(t ^ 2)⁻¹) :
    (fun t : ℝ ↦ deriv (fun x : ℝ ↦ ‖x⁻¹‖) t *
      ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖twinPrimeIndicator k‖) =O[atTop]
        (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) := by
  obtain ⟨C, -, hC⟩ := exists_card_filter_primesLE_prime_add_two_le_mul_div_log_sq
  refine .of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hnorm (k : ℕ) : ‖twinPrimeIndicator k‖ = twinPrimeIndicator k :=
    Real.norm_of_nonneg (twinPrimeIndicator_nonneg k)
  simp only [hnorm, hderiv t ht0, norm_mul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹ / Real.log t ^ 2),
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ twinPrimeIndicator_nonneg k)]
  rw [sum_twinPrimeIndicator]
  calc
    _ ≤ (t ^ 2)⁻¹ * (C * t / Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_left (hC t ht0.le) (by positivity)
    _ = C * (t⁻¹ / Real.log t ^ 2) := by field_simp

/-- **Brun's theorem:** the reciprocals of primes `p` such that `p + 2` is prime are summable. -/
theorem summable_inv_on_twin_primes :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} ↦ (p : ℝ)⁻¹) := by
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x : ℝ ↦ ‖x⁻¹‖) (-(t ^ 2)⁻¹) t := by
    convert! (hasDerivAt_abs_pos (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne') using 1
    simp only [one_mul]
  have hint : LocallyIntegrableOn (deriv fun x : ℝ ↦ ‖x⁻¹‖) (Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ContinuousOn.congr (f := fun x : ℝ ↦ -(x ^ 2)⁻¹) ?_
      (fun x hx ↦ (hderiv x (zero_lt_one.trans_le (mem_Ici.1 hx))).deriv)
    exact ((continuousOn_id.pow 2).inv₀ (fun x hx ↦
      pow_ne_zero 2 (zero_lt_one.trans_le (mem_Ici.1 hx)).ne')).neg
  have hbdd : (fun n : ℕ ↦ ‖(n : ℝ)⁻¹‖ *
      ∑ k ∈ Finset.Icc 1 n, ‖twinPrimeIndicator k‖) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine .of_bound 1 (.of_forall fun n ↦ ?_)
    simp only [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Real.norm_of_nonneg (twinPrimeIndicator_nonneg _), norm_one, one_mul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun k _ ↦ twinPrimeIndicator_nonneg k))]
    exact inv_mul_sum_twinPrimeIndicator_le_one n
  have hs : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ * twinPrimeIndicator n) :=
    summable_mul_of_bigO_atTop' (f := fun t : ℝ ↦ t⁻¹) twinPrimeIndicator
      (fun t ht ↦ (hderiv t (zero_lt_one.trans_le (mem_Ici.1 ht))).differentiableAt)
      hint hbdd (twinPrime_deriv_growth (fun t ht ↦ (hderiv t ht).deriv))
      ⟨Ioi 2, Ioi_mem_atTop 2, integrableOn_inv_div_log_sq_Ioi (by norm_num)⟩
  have hi : Summable ({p : ℕ | p.Prime ∧ (p + 2).Prime}.indicator
      (fun n : ℕ ↦ (n : ℝ)⁻¹)) :=
    hs.congr fun n ↦ by simp [Set.indicator, twinPrimeIndicator]
  convert! summable_subtype_iff_indicator.mpr hi using 1

/-- Brun convergence including the reciprocal of the larger member of each twin-prime pair. -/
theorem summable_inv_add_inv_on_twin_primes :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} ↦
      (p : ℝ)⁻¹ + ((p : ℝ) + 2)⁻¹) := by
  refine summable_inv_on_twin_primes.add
    (summable_inv_on_twin_primes.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_))
  exact inv_anti₀ (by exact_mod_cast p.property.1.pos) (by linarith)

end TauCeti
