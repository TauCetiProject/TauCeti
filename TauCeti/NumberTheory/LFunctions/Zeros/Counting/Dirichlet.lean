/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.CappedReciprocal
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.InverseSquare
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window

/-!
# Weighted counts of Dirichlet zeros

A height band of radius one contains `O(log (N (|t| + 2)))` zeros with multiplicity, by the
Dirichlet and zeta disc counts. Summing the counts with a reciprocal height weight gives a
logarithmic-square bound. The weight is capped at one so that the estimate does not need a
lower bound for the distance of a low zero from zero.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §10.2, Lemma 10.3, for the uniform local count.
* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, §12, Proposition 12.2, for the use of these weights in the half-interval explicit formula.
-/

public section

open Complex DirichletCharacter Metric Real Set
open scoped Nat

namespace TauCeti

/-- Uniform in the conductor and primitive character, the sum of analytic multiplicities in a
height band of radius one in the closed critical strip is `O(log (N (|t| + 2)))`. The finite set
may include nonzeros, whose multiplicities contribute zero. -/
theorem exists_sum_analyticOrderNatAt_LFunction_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (t : ℝ) (S : Finset ℂ), (∀ ρ ∈ S, ρ.re ∈ Icc 0 1 ∧ |ρ.im - t| ≤ 1) →
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ C * Real.log (N * (|t| + 2)) := by
  classical
  obtain ⟨A, hA⟩ := exists_finsum_analyticOrderAt_LFunction_le 0 2
  obtain ⟨B, hB⟩ := exists_finsum_analyticOrderAt_riemannZeta_le 0 2
  let C := max 1 (max A B)
  refine ⟨C, by positivity, fun {N} _ χ hχ t S hS ↦ ?_⟩
  let c : ℂ := (t : ℂ) * I
  let Z : Set ℂ := {ρ | ‖ρ - c‖ ≤ 2 ∧ χ.LFunction ρ = 0}
  let m (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  have hlog : 0 ≤ Real.log (N * (|t| + 2)) :=
    Real.log_mul_add_two_nonneg (Nat.one_le_cast.mpr NeZero.one_le) (abs_nonneg t)
  have hcount : Z.Finite ∧ (∑ᶠ ρ : Z, m ρ) ≤ C * Real.log (N * (|t| + 2)) := by
    dsimp only [Z, m, analyticOrderNatAt]
    by_cases h : χ = 1
    · obtain rfl := hχ.eq_one_iff.mp h
      rw [LFunction_modOne_eq (χ := χ)]
      simp only [Nat.cast_one, one_mul] at hlog ⊢
      refine ⟨?_, ?_⟩
      · exact (isCompact_closedBall c 2).inter_riemannZetaZeros_finite.subset fun ρ hρ ↦
          ⟨mem_closedBall_iff_norm.mpr hρ.1, mem_riemannZetaZeros.mpr hρ.2⟩
      · have hz := hB c (by simp [c])
        rw [show c.im = t by simp [c]] at hz
        exact hz.trans
          (mul_le_mul_of_nonneg_right ((le_max_right A B).trans (le_max_right ..)) hlog)
    · have ha : AnalyticOnNhd ℂ χ.LFunction univ := fun _ _ ↦ χ.analyticAt_LFunction (.inr h)
      refine ⟨?_, ?_⟩
      · simpa only [mem_closedBall_iff_norm] using
          ha.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ (2 : ℂ))
            (LFunction_ne_zero_of_one_le_re χ (.inl h) (by norm_num))
            (isCompact_closedBall c 2) (subset_univ _)
      · have hz := hA N χ h c (by simp [c])
        simp only [c, mul_I_im, ofReal_re] at hz
        exact hz.trans (mul_le_mul_of_nonneg_right ((le_max_left A B).trans (le_max_right ..)) hlog)
  obtain ⟨hfin, hbound⟩ := hcount
  rw [finsum_subtype_eq_finsum_cond (f := m),
    finsum_cond_eq_sum_of_cond_iff m (t := hfin.toFinset) (by simp)] at hbound
  refine (Finset.sum_filter_ne_zero (f := m) S).symm.le.trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)).trans hbound
  intro ρ hρ
  obtain ⟨hρ, hm⟩ := Finset.mem_filter.mp hρ
  obtain ⟨hre, him⟩ := hS ρ hρ
  refine hfin.mem_toFinset.mpr ⟨(norm_le_abs_re_add_abs_im _).trans ?_,
    apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun h ↦ hm (by simp [m, h]))⟩
  simpa [c, abs_of_nonneg hre.1, one_add_one_eq_two] using add_le_add hre.2 him

/-- For every primitive Dirichlet character of conductor `N`, the sum of analytic multiplicities
weighted by `min(1, 1/‖ρ‖)` over any finite set in `0 ≤ Re ρ ≤ 1`, `|Im ρ| ≤ T`, is at most
`C log²(N (T + 2))`, with an absolute `C`. Points that are not zeros contribute zero. -/
theorem exists_sum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (T : ℝ) (S : Finset ℂ), (∀ ρ ∈ S, ρ.re ∈ Icc 0 1 ∧ |ρ.im| ≤ T) →
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * min 1 ‖ρ‖⁻¹ ≤
          C * Real.log (N * (T + 2)) ^ 2 := by
  obtain ⟨A, hA, hband⟩ := exists_sum_analyticOrderNatAt_LFunction_le_mul_log
  refine ⟨4 * A * (1 + (Real.log 2)⁻¹), by positivity, fun {N} _ χ hχ T S hS ↦ ?_⟩
  obtain rfl | ⟨ρ, hρ⟩ := S.eq_empty_or_nonempty
  · rw [Finset.sum_empty]
    positivity
  have hT := (abs_nonneg _).trans (hS ρ hρ).2
  let L := Real.log (N * (T + 2))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hL : 0 ≤ L := (Real.log_pos one_lt_two).le.trans h2
  have hlog : Real.log (↑(⌊T⌋₊ + 1) : ℝ) ≤ L := by
    apply Real.log_le_log (by positivity)
    push_cast
    have hf := Nat.floor_le hT
    nlinarith
  have hh := (harmonic_le_one_add_log (⌊T⌋₊ + 1)).trans (add_le_add_right hlog 1)
  have hone : 1 ≤ (Real.log 2)⁻¹ * L := by
    rw [inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
    exact h2
  let m (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  have hcount (k : ℕ) (hk : k < ⌊T⌋₊ + 1) :
      ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = k, m ρ ≤ 2 * A * L := by
    rw [two_mul, add_mul]
    apply sum_filter_floor_abs_im_eq_le_of_band_le (B := fun _ ↦ A * L)
    intro t ht V hV htV
    have hkt : (k : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans (Nat.floor_le hT)
    refine (hband χ hχ t V (fun ρ hρ ↦ ⟨(hS ρ (hV hρ)).1, htV ρ hρ⟩)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [ht]
    exact Real.log_le_log (by positivity) (by gcongr)
  have hfloor (ρ : ℂ) (hρ : ρ ∈ S) : ⌊|ρ.im|⌋₊ < ⌊T⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (hS ρ hρ).2)
  refine (sum_mul_min_inv_norm_le_harmonic m (fun _ _ ↦ by positivity) hfloor hcount).trans ?_
  calc
    _ ≤ 2 * (2 * A * L) * ((1 + (Real.log 2)⁻¹) * L) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The logarithmic-square bound summed over all nontrivial zeros up to the given absolute
height, with analytic multiplicity. This includes real zeros and the conductor-one case. -/
theorem exists_finsum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ T : ℝ,
        (∑ᶠ ρ : {z : ℂ // χ.LFunction z = 0 ∧ z.re ∈ Ioo 0 1 ∧ |z.im| ≤ T},
          (analyticOrderNatAt χ.LFunction ρ.val : ℝ) * min 1 ‖ρ.val‖⁻¹) ≤
          C * Real.log (N * (T + 2)) ^ 2 := by
  open TauCeti.LFunctions in
  obtain ⟨C, hC, hbound⟩ := exists_sum_analyticOrderNatAt_LFunction_mul_min_inv_norm_le
  refine ⟨C, hC, fun {N} _ χ hχ T ↦ ?_⟩
  let P (z : ℂ) : Prop := χ.LFunction z = 0 ∧ z.re ∈ Ioo 0 1 ∧ |z.im| ≤ T
  let m (z : ℂ) : ℝ := (analyticOrderNatAt χ.LFunction z : ℝ) * min 1 ‖z‖⁻¹
  let D := MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion univ
  have hfinite : {z | P z}.Finite := by
    let K := Metric.closedBall (0 : ℂ) (1 + T)
    refine ((D.restrict (subset_univ K)).finiteSupport (isCompact_closedBall ..)).subset ?_
    intro z hz
    have ⟨hzero, hre, him⟩ : P z := hz
    have hzK : z ∈ K := Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (norm_le_abs_re_add_abs_im z).trans
        (add_le_add (by simpa [abs_of_pos hre.1] using hre.2.le) him))
    rw [Function.mem_support, Function.locallyFinsuppWithin.restrict_apply, ite_eq_left hzK]
    exact ((zero_lt_divisor_dirichletData_entireCompletion_iff χ hχ).mpr ⟨hzero, hre⟩).ne'
  rw [finsum_subtype_eq_finsum_cond (f := m) P,
    finsum_cond_eq_sum_of_cond_iff m (t := hfinite.toFinset) (by simp)]
  exact hbound χ hχ T hfinite.toFinset fun z hz ↦
    let hz' := (hfinite.mem_toFinset.mp hz).2
    ⟨Ioo_subset_Icc_self hz'.1, hz'.2⟩

/-- Inverse square weights at scale `T` for the zeros of a primitive Dirichlet L-function.
The constant is uniform in the character, its conductor and the finite subset of the strip. -/
theorem exists_sum_analyticOrderNatAt_LFunction_div_add_abs_im_sq_le :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ {T : ℝ}, 2 ≤ T → ∀ (S : Finset ℂ), (∀ ρ ∈ S, ρ.re ∈ Set.Icc 0 1) →
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) / (T + |ρ.im|) ^ 2 ≤
          C * ((1 + Real.log (N * T)) / T) := by
  obtain ⟨A, hA, ha⟩ := exists_sum_analyticOrderNatAt_LFunction_le_mul_log
  refine ⟨4 * A, by positivity, fun {N} _ χ hχ {T} hT S hS ↦ ?_⟩
  refine sum_div_add_abs_im_sq_le_of_band_le _ hT (Nat.one_le_cast.mpr NeZero.one_le)
    (fun _ _ ↦ Nat.cast_nonneg _) fun t V hV h ↦ ?_
  exact ha χ hχ t V fun ρ hρ ↦ ⟨hS ρ (hV hρ), h ρ hρ⟩

end TauCeti
