/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteType
import TauCeti.Analysis.Normed.Module.RademacherSum.PowerGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Nontrivial type from a strict finite test

A real seminormed space has Rademacher type strictly above one if and only if its
finite type-two constant is strictly smaller than the square root of the length
at some positive length. No completeness or separation assumption is required.
The signs remain real when the underlying space also has a complex structure.

Submultiplicativity propagates a strict finite estimate to powers of its length.
Monotonicity then supplies a power bound at every length. The resulting bound on
sums of unit-ball vectors has exponent strictly below one, so the existing dyadic
norm-band argument yields nontrivial type. Conversely, finite sequence-norm
comparison turns any type exponent above one into a strict gain at large lengths.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, Theorems 7.3.19–7.3.20.
-/

public noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem typeConstant_power_bound {N : ℕ} (hN : 1 < N) {a : ℝ} (ha : 0 ≤ a)
    (h : rademacherTypeConstant E N ≤ (N : ℝ) ^ a) {n : ℕ} (hn : 0 < n) :
    rademacherTypeConstant E n ≤ (N : ℝ) ^ a * (n : ℝ) ^ a := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    (by exact_mod_cast hN : (1 : ℝ) < N)
  have hnk : n ≤ N ^ (k + 1) := by exact_mod_cast hk'.le
  calc
    rademacherTypeConstant E n ≤ rademacherTypeConstant E (N ^ (k + 1)) :=
      rademacherTypeConstant_monotone hnk
    _ ≤ rademacherTypeConstant E N ^ (k + 1) := rademacherTypeConstant_pow_le N (k + 1)
    _ ≤ ((N : ℝ) ^ a) ^ (k + 1) :=
      pow_le_pow_left₀ (rademacherTypeConstant_nonneg N) h _
    _ = (N : ℝ) ^ a * ((N : ℝ) ^ k) ^ a := by
      rw [pow_succ, Real.rpow_pow_comm (Nat.cast_nonneg N)]
      ring
    _ ≤ (N : ℝ) ^ a * (n : ℝ) ^ a := by gcongr

omit [NormedSpace ℝ E] in
private theorem typeConstant_exponent {N : ℕ} (hN : 1 < N)
    (h : rademacherTypeConstant E N < Real.sqrt N) :
    ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ rademacherTypeConstant E N ≤ (N : ℝ) ^ a := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hev : ∀ᶠ a : ℝ in 𝓝 (1 / 2), rademacherTypeConstant E N < (N : ℝ) ^ a :=
    (Real.continuousAt_const_rpow hN0).eventually
      (lt_mem_nhds (by simpa only [Real.sqrt_eq_rpow] using h))
  obtain ⟨l, u, hlu, hsub⟩ := hev.exists_Ioo_subset
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hlu.1 (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨a, (le_max_right l 0).trans_lt ha, ha',
    (hsub ⟨(le_max_left l 0).trans_lt ha, ha'.trans hlu.2⟩).le⟩

/-- A strict gain over the square-root bound at one length greater than one gives
Rademacher type strictly above one. The type exponent can be chosen at most two,
and neither completeness nor separation is required. -/
theorem exists_nontrivialType_of_typeConstant_lt_sqrt {N : ℕ} (hN : 1 < N)
    (h : rademacherTypeConstant E N < Real.sqrt N) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  obtain ⟨a, ha, ha', hbound⟩ := typeConstant_exponent hN h
  apply exists_nontrivialType_of_power_growth (C := (N : ℝ) ^ a) (γ := a + 1 / 2)
    (by linarith) (by linarith)
  intro n x hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rademacherSecondMoment_of_isEmpty]
    positivity
  have hxnorm : ‖WithLp.toLp 2 x‖ ≤ Real.sqrt n := by
    have hsup : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hx
    exact (PiLp.norm_le_sqrt_card_mul_norm_ofLp (WithLp.toLp 2 x)).trans
      (by simpa using mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg (n : ℝ)))
  calc
    rademacherSecondMoment x ≤ rademacherTypeConstant E n * ‖WithLp.toLp 2 x‖ :=
      rademacherSecondMoment_le_typeConstant_mul x
    _ ≤ ((N : ℝ) ^ a * (n : ℝ) ^ a) * Real.sqrt n :=
      mul_le_mul (typeConstant_power_bound hN ha.le hbound hn) hxnorm (norm_nonneg _)
        (by positivity)
    _ = (N : ℝ) ^ a * (n : ℝ) ^ (a + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < n)]

/-- Nontrivial type gives a strict square-root gain at some length greater than one. -/
theorem HasType.exists_typeConstant_lt_sqrt {s : ℝ} {T : ℝ≥0}
    (h : HasType E (.ofReal s) T) (hs : 1 < s) (hs2 : s ≤ 2) :
    ∃ N : ℕ, 1 < N ∧ rademacherTypeConstant E N < Real.sqrt N := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have he : 1 / s < 1 := (div_lt_one hs0).mpr hs
  have hlim : Tendsto (fun x : ℝ ↦ (T : ℝ) * x ^ (1 / s - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (y := 1 - 1 / s) (by linarith)).const_mul (T : ℝ)
  have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN, hsmall⟩ := (hev.and (eventually_gt_atTop 1)).exists
  refine ⟨N, hsmall, ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have hbound := h.typeConstant_le (by simpa using hs0) (by simpa using hs2) N
  rw [ENNReal.toReal_ofReal hs0.le] at hbound
  apply hbound.trans_lt
  rw [Real.sqrt_eq_rpow]
  have hmul := mul_lt_mul_of_pos_right hN (Real.rpow_pos_of_pos hN0 (1 / 2))
  have hexp : 1 / s - 1 + 1 / 2 = 1 / s - 1 / 2 := by ring
  simpa only [Function.comp_apply, mul_assoc, ← Real.rpow_add hN0, one_mul, hexp] using hmul

/-- The real-sign finite-test criterion: a real seminormed space has type strictly
above one if and only if one positive length has finite type-two constant strictly
below its square root. This includes spaces with identically zero seminorm. -/
theorem exists_nontrivialType_iff_exists_typeConstant_lt_sqrt :
    (∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T) ↔
      ∃ N : ℕ, 0 < N ∧ rademacherTypeConstant E N < Real.sqrt N := by
  constructor
  · rintro ⟨s, hs, hs2, T, hT⟩
    obtain ⟨N, hN, h⟩ := hT.exists_typeConstant_lt_sqrt hs hs2
    exact ⟨N, by omega, h⟩
  · rintro ⟨N, hN, h⟩
    rcases TopologicalSpace.indiscrete_or_nontrivial E with hE | hE
    · let : IndiscreteTopology E := hE
      refine ⟨2, by norm_num, le_rfl, 0, hasType_iff.mpr fun n x ↦ ?_⟩
      simpa only [NNReal.coe_zero, zero_mul, IndiscreteTopology.norm_eq_zero,
        Finset.sum_const_zero] using rademacherSecondMoment_le_sum_norm x
    · let : NontrivialTopology E := hE
      have hN1 : 1 < N := by
        by_contra hn
        have : N = 1 := by omega
        simp [this] at h
      exact exists_nontrivialType_of_typeConstant_lt_sqrt hN1 h

end TauCeti
