/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.LSeries.GaussianCutoff
import TauCeti.NumberTheory.LSeries.GaussianWindow
import TauCeti.NumberTheory.LSeries.PrimeWindow.Basic
import TauCeti.NumberTheory.LSeries.PrimeWindow.LeftArc
import TauCeti.NumberTheory.LSeries.ResidueClassTail
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.VonMangoldt

/-!
# Primes in logarithmic windows from bounds near one

Nonvanishing and logarithmic-derivative bounds for the pole-removed Dirichlet L-functions on
one disk about `1` suffice to find a prime in a prescribed reduced class in a logarithmic window.
The bounds on the two outer parts of the series use the same real reference point; in the absence
of primes the middle part is bounded by a convergent series of higher prime powers.

The argument is the Gaussian maximum-modulus method of `New.exists_prime_modEq_one_log_mem` in
[`Lib/Analytic/Primes.lean`][short-proof]. The criterion here is stated for any reduced class and
separates the disk estimates from the prime-existence argument.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Primes.lean
-/

public section

open Complex Filter Finset Metric Set
open ArithmeticFunction.vonMangoldt DirichletCharacter

namespace TauCeti.LSeries

-- Partition the indices by their logarithms, assigning both endpoints to the middle.
private theorem exists_logarithmicWindow_partition (U W : ℝ) :
    ∃ S M : Finset ℕ, Disjoint S M ∧
      (∀ n ∈ S, Real.log n < U) ∧
      (∀ n ∈ M, Real.log n ∈ Icc U (U + W)) ∧
      (∀ n ∉ S ∪ M, U + W < Real.log n) := by
  classical
  let B := (range (⌊Real.exp (U + W)⌋₊ + 1)).filter (fun n : ℕ ↦ Real.log n ≤ U + W)
  let S := B.filter (fun n : ℕ ↦ Real.log n < U)
  let M := B.filter (fun n : ℕ ↦ U ≤ Real.log n)
  have hB (n : ℕ) : n ∈ B ↔ Real.log n ≤ U + W := by
    dsimp only [B]
    rw [mem_filter, and_iff_right_of_imp]
    intro hn
    rcases n.eq_zero_or_pos with rfl | hn₀
    · simp
    · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_pos _).le]
      exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn₀)).mp hn
  refine ⟨S, M, Finset.disjoint_left.mpr (fun n hn hm ↦ ?_),
    fun n hn ↦ (mem_filter.mp hn).2, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · exact (mem_filter.mp hn).2.not_ge (mem_filter.mp hm).2
  · exact ⟨(mem_filter.mp hn).2, (hB n).mp (mem_filter.mp hn).1⟩
  · apply lt_of_not_ge
    intro h
    have hnB := (hB n).mpr h
    by_cases hlt : Real.log n < U
    · exact hn (mem_union_left _ (mem_filter.mpr ⟨hnB, hlt⟩))
    · exact hn (mem_union_right _ (mem_filter.mpr ⟨hnB, le_of_not_gt hlt⟩))

private theorem residueClassNumerator_disk {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {X : ℝ}
    (hd : ∀ (χ : DirichletCharacter ℂ q) (z : ℂ), ‖z‖ ≤ X⁻¹ → χ.entireLFunction (1 + z) ≠ 0) :
    DiffContOnCl ℂ (residueClassTailNumerator a ∅) (ball 0 X⁻¹) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hz' : ‖z‖ ≤ X⁻¹ := by
    simpa only [mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hz
  have ha := analyticAt_residueClassTailNumerator a ∅ (z := z)
    (by simpa only [entireLFunction_one] using hd 1 z hz')
    (fun χ hχ ↦ by simpa only [entireLFunction_of_ne_one hχ] using hd χ z hz')
  exact ha.differentiableAt.differentiableWithinAt

-- The shifted cutoff is at most `2 * U`, so the reference factor is at most one.
private theorem exp_gaussianShift_mul_inv_le_one {X U : ℝ} {z : ℂ}
    (hz : ‖(X : ℂ) * z‖ ≤ 1) (hU : X ^ 2 ≤ U) :
    Real.exp ((U + gaussianShift X z) * U⁻¹ - 2) ≤ 1 := by
  obtain rfl | hUpos := ((sq_nonneg X).trans hU).eq_or_lt
  · norm_num [Real.exp_le_one_iff]
  rw [Real.exp_le_one_iff, ← div_eq_mul_inv, sub_nonpos, div_le_iff₀ hUpos]
  linarith [(gaussianShift_mem_Icc hz).2]

-- Specialize the exact finite-polynomial estimate to the reference point `1 + 1/U`.
private theorem norm_gaussian_mul_residueClassTailNumerator_le_left {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) (S : Finset ℕ) {X U : ℝ} {z : ℂ} (hX : 1 ≤ X) (hU : X ^ 2 ≤ U)
    (hz : ‖(X : ℂ) * z‖ = 1) (hre : z.re ≤ U⁻¹)
    (hS : ∀ n ∈ S, (Real.log n - (U + gaussianShift X z)) * (U⁻¹ - z.re) ≤ 0)
    (hd : ∀ χ : DirichletCharacter ℂ q, ‖logDeriv χ.entireLFunction (1 + z)‖ ≤ X)
    (href : ∑ n ∈ S, ‖_root_.LSeries.term (fun k ↦ (residueClass (a : ZMod q) k : ℂ))
      (1 + (U⁻¹ : ℝ)) n‖ ≤ U) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) *
      residueClassTailNumerator a S z‖ ≤ 3 * U := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hU₁ : 1 ≤ U := by nlinarith
  have hnr : ‖z‖ * X = 1 := by
    rwa [norm_mul, norm_real, Real.norm_of_nonneg hXpos.le, mul_comm] at hz
  have hn : ‖z‖ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (norm_nonneg z)]
  have hf := exp_gaussianShift_mul_inv_le_one hz.le hU
  have hG : ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2)‖ ≤ 1 := by
    rw [norm_exp_gaussian_eq hz]
    refine (Real.exp_le_exp.mpr ?_).trans hf
    have hshift := (gaussianShift_mem_Icc hz.le).1
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hre (by positivity)) _
  have hb := norm_gaussian_mul_residueClassTailNumerator_le a S hz hS
    (by simpa only [entireLFunction_one] using hd 1)
    (fun χ hχ ↦ by simpa only [entireLFunction_of_ne_one hχ] using hd χ)
  refine hb.trans ?_
  rw [hnr]
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h₁ := mul_le_of_le_one_left (by positivity : 0 ≤ (q.totient : ℝ)⁻¹ + 1) hG
  have h₂ := (mul_le_of_le_one_left (by positivity) hn).trans
    ((mul_le_of_le_one_left (by positivity) hf).trans href)
  linarith [inv_le_one_of_one_le₀ ht]

/-- If all the pole-removed L-functions modulo `q` are nonzero with logarithmic derivative at
most `X` in norm on `‖s - 1‖ ≤ 1/X`, every reduced class modulo `q` has a prime with logarithm in
`[U, U + X²]`, provided `X² ≤ U` and `U, φ(q) ≤ X^A`. The threshold for `X` depends only on `A`. -/
theorem eventually_exists_prime_log_mem_Icc_of_logDeriv_bound (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {U : ℝ},
      X ^ 2 ≤ U → U ≤ X ^ A → (q.totient : ℝ) ≤ X ^ A →
      (∀ (χ : DirichletCharacter ℂ q) (s : ℂ), ‖s - 1‖ ≤ X⁻¹ →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ X) →
      ∀ a : (ZMod q)ˣ, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
        Real.log p ∈ Icc U (U + X ^ 2) := by
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp eventually_exists_hasSum_norm_term_one_add_inv_le
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop U₀,
    eventually_exists_prime_log_mem_Icc_of_gaussian_bounds A,
    eventually_norm_gaussian_window_sum_le_one] with X hX hX₀ hdetect hmiddle
  intro q _ U hU hUA hq hd a
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hXsq : X ≤ X ^ 2 := by nlinarith
  have hUpos : 0 < U := hXpos.trans_le (hXsq.trans hU)
  obtain ⟨S, M, hSM, hS, hM, hfar⟩ := exists_logarithmicWindow_partition U (X ^ 2)
  have hd' (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) :=
    hd χ (1 + z) (by simpa only [add_comm (1 : ℂ), add_sub_cancel_right] using hz)
  have hF := residueClassNumerator_disk a (fun χ z hz ↦ (hd' χ z hz).1)
  have href (V : Set ℕ) := hU₀ U (hX₀.trans (hXsq.trans hU))
    (fun k ↦ (residueClass (a : ZMod q) k : ℂ)) V (fun n _ _ ↦ by
      simpa only [norm_real, Real.norm_of_nonneg (residueClass_nonneg _ _)] using
        residueClass_le (a : ZMod q) n)
  refine hdetect (NeZero.ne q) hU hUA hq (a : ZMod q) S M hSM hM (residueClassTailNumerator a ∅)
    hF (residueClassTailNumerator_zero a ∅) ?_ ?_ ?_ ?_
  · intro z hz hre
    have hzn : ‖z‖ = X⁻¹ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hXpos.le] at hz
      exact eq_inv_of_mul_eq_one_right hz
    obtain ⟨B, hB, hBU⟩ := href (↑S : Set ℕ)
    rw [← residueClassTailNumerator_eq_empty_sub]
    refine norm_gaussian_mul_residueClassTailNumerator_le_left a S hX hU hz hre ?_
      (fun χ ↦ (hd' χ z hzn.le).2) (by rwa [← Finset.tsum_subtype', hB.tsum_eq])
    exact fun n hn ↦ mul_nonpos_of_nonpos_of_nonneg
      (by linarith [hS n hn, (gaussianShift_mem_Icc hz.le).1]) (sub_nonneg.mpr hre)
  · intro z _ hre
    have hsum := hasSum_residueClassTailNumerator_div a ∅ ((inv_pos.mpr hUpos).trans hre)
    exact ((Finset.hasSum_iff_compl ∅).mpr (by simpa using hsum))
  · intro z hz hre
    obtain ⟨B, hB, hBU⟩ := href (↑(S ∪ M) : Set ℕ)ᶜ
    obtain ⟨L, hL, hle⟩ := exists_hasSum_term_gaussian_bound _ _ (U := U) hz (fun n hn ↦
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hfar n hn, (gaussianShift_mem_Icc hz.le).2])
        (sub_nonpos.mpr hre.le)) hB
    have hB₀ : 0 ≤ B := by rw [← hB.tsum_eq]; exact tsum_nonneg fun _ ↦ norm_nonneg _
    rw [hL.tsum_eq]
    exact hle.trans ((mul_le_of_le_one_left hB₀
      (exp_gaussianShift_mul_inv_le_one hz.le hU)).trans hBU)
  · intro hfree z hz _
    exact hmiddle (a : ZMod q) M hU hz.le hM fun p hp hp' he ↦ hfree p hp ⟨hp', he⟩

end TauCeti.LSeries
