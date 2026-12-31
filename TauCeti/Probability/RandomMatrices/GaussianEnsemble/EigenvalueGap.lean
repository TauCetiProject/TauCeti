/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Repulsion of the eigenvalues of the Gaussian ensembles

The joint density of the ordered eigenvalues of the GOE (`β = 1`) and the GUE (`β = 2`) contains the
factor `∏_{k<l} |x k - x l| ^ β`, so two eigenvalues are unlikely to be close: the probability that
the distance of two given ordered eigenvalues is at most `ε` is at most `C ε ^ (β + 1)`. One factor
`ε ^ β` comes from the density at the pair, and one factor `ε` from the volume of the set where the
two coordinates are close. The constant `C` depends on `β`, the size `n` and the pair, and is not
made explicit.

## Main results

* `TauCeti.Probability.exists_measure_abs_eigenvalues₀_gaussianEnsemble_sub_le`: the probability of
  an eigenvalue gap of size at most `ε` is `O(ε ^ (β + 1))`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2, for the density.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- The Vandermonde factor `∏_{k<l} |x k - x l| ^ b` is at most its factor at one pair `i < j` times
the exponential of a multiple of `∑ k, |x k|`. -/
private theorem prod_prod_abs_sub_rpow_le {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {i j : Fin M} (hij : i < j)
    (x : Fin M → ℝ) :
    ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ b ≤
      |x i - x j| ^ b * Real.exp (b * (M * M) * ∑ k, |x k|) := by
  have hle (k l : Fin M) (hkl : k ≠ l) : |x k - x l| ^ b ≤ Real.exp (b * ∑ k, |x k|) := by
    rw [mul_comm, Real.exp_mul]
    gcongr
    calc |x k - x l| ≤ |x k| + |x l| := abs_sub _ _
      _ = ∑ a ∈ {k, l}, |x a| := by rw [Finset.sum_pair hkl]
      _ ≤ ∑ a, |x a| := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hmem : (⟨i, j⟩ : Σ _ : Fin M, Fin M) ∈ Finset.univ.sigma fun k ↦ Finset.Ioi k := by
    simp [hij]
  rw [Finset.prod_sigma' _ _ fun k l ↦ |x k - x l| ^ b, ← Finset.mul_prod_erase _ _ hmem]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∏ _a ∈ (Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩,
        Real.exp (b * ∑ k, |x k|) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a ha ↦ hle _ _
          (Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_of_mem_erase ha)).2).ne
    _ ≤ Real.exp (b * ∑ k, |x k|) ^ (M * M) := by
        rw [Finset.prod_const]
        refine pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_
        simpa using Finset.card_le_univ
          ((Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩)
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf

/-- Completing the square: the density `exp (-c ∑ x k ^ 2)` times `exp (L ∑ |x k|)` is at most a
constant times the density of the centred product Gaussian law of variance `1 / c`. -/
private theorem exp_mul_exp_le {ι : Type*} [Fintype ι] {c : ℝ≥0} (hc : c ≠ 0) (L : ℝ) (x : ι → ℝ) :
    Real.exp (-c * ∑ k, x k ^ 2) * Real.exp (L * ∑ k, |x k|) ≤
      (Real.exp (L ^ 2 / (2 * c)) * √(2 * Real.pi * (c⁻¹ : ℝ≥0))) ^ Fintype.card ι *
        ∏ k, gaussianPDFReal 0 c⁻¹ (x k) := by
  rw [← Real.exp_add, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  gcongr with k
  rw [gaussianPDFReal, mul_assoc, mul_inv_cancel_left₀ (by positivity), ← Real.exp_add,
    Real.exp_le_exp, ← sq_abs (x k), sub_zero, ← sq_abs (x k), NNReal.coe_inv]
  have h : 0 ≤ (c * |x k| - L) ^ 2 / (2 * c) := by positivity
  have h' : (c * |x k| - L) ^ 2 / (2 * c) = c * |x k| ^ 2 / 2 - L * |x k| + L ^ 2 / (2 * c) := by
    field_simp
    ring
  have h'' : -|x k| ^ 2 / (2 * (c : ℝ)⁻¹) = - (c * |x k| ^ 2 / 2) := by field_simp
  rw [h'']
  linarith

/-- Where `|x i - x j| ≤ ε`, the eigenvalue density is at most a constant times `ε ^ β` times the
density of the centred product Gaussian law of variance `1 / c`. -/
private theorem exists_density_le {M β : ℕ} {c : ℝ≥0} (hc : c ≠ 0) {i j : Fin M} (hij : i < j)
    (Z : ℝ) : ∃ D : ℝ≥0, ∀ (ε : ℝ≥0) (x : Fin M → ℝ), |x i - x j| ≤ ε →
      ENNReal.ofReal (Z * Real.exp (-c * ∑ k, x k ^ 2) *
        ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ (β : ℝ)) ≤
          D * (ε : ℝ≥0∞) ^ β * ∏ k, gaussianPDF 0 c⁻¹ (x k) := by
  have hL := exp_mul_exp_le (ι := Fin M) hc (β * (M * M))
  generalize hD : (Real.exp ((β * (M * M) : ℝ) ^ 2 / (2 * c)) *
    √(2 * Real.pi * (c⁻¹ : ℝ≥0))) ^ Fintype.card (Fin M) = D at hL
  have hD0 : 0 ≤ D := hD ▸ by positivity
  refine ⟨(|Z| * D).toNNReal, fun ε x hx ↦ ?_⟩
  have hprod : ∏ k, gaussianPDF 0 c⁻¹ (x k) = ENNReal.ofReal (∏ k, gaussianPDFReal 0 c⁻¹ (x k)) :=
    (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _).symm
  rw [hprod, ← ENNReal.ofReal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow ε.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ |Z| * Real.exp (-c * ∑ k, x k ^ 2) *
        ((ε : ℝ) ^ β * Real.exp (β * (M * M) * ∑ k, |x k|)) := by
        gcongr
        · exact le_abs_self Z
        · refine (prod_prod_abs_sub_rpow_le (Nat.cast_nonneg β) hij x).trans ?_
          rw [Real.rpow_natCast]
          gcongr
    _ = |Z| * (ε : ℝ) ^ β *
        (Real.exp (-c * ∑ k, x k ^ 2) * Real.exp (β * (M * M) * ∑ k, |x k|)) := by ring
    _ ≤ |Z| * (ε : ℝ) ^ β * (D * ∏ k, gaussianPDFReal 0 c⁻¹ (x k)) :=
        mul_le_mul_of_nonneg_left (hL x) (by positivity)
    _ = _ := by ring

/-- **Level repulsion.** Let the coordinates be independent standard Gaussians. For the GOE
(`β = 1`) and the GUE (`β = 2`), and two distinct indices `i` and `j`, there is a constant `C` such
that, for every `ε`, the ordered eigenvalues at `i` and `j` are within `ε` of each other with
probability at most `C ε ^ (β + 1)`. -/
theorem exists_measure_abs_eigenvalues₀_gaussianEnsemble_sub_le {β : ℕ} (hβ : β = 1 ∨ β = 2) (n : ℕ)
    {i j : Fin (Fintype.card (Fin n))} (hij : i ≠ j) :
    ∃ C : ℝ≥0, ∀ ε : ℝ≥0, Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      {g | |(isHermitian_gaussianEnsemble β n g).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble β n g).eigenvalues₀ j| ≤ ε} ≤ C * (ε : ℝ≥0∞) ^ (β + 1) := by
  wlog h : i < j generalizing i j
  · obtain ⟨C, hC⟩ := this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
    exact ⟨C, fun ε ↦ by simpa only [abs_sub_comm] using hC ε⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd i.pos (by simp)
  have hβ0 : β ≠ 0 := by rcases hβ with rfl | rfl <;> decide
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = β * n / 4 := ⟨⟨_, by positivity⟩, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    positivity
  have hv : c⁻¹ + c⁻¹ ≠ 0 := by positivity
  obtain ⟨D, hD⟩ := exists_density_le (β := β) hc0 h
    (n ! / hermiteBetaSelbergConst β (β * n / 2) n)
  refine ⟨D * (√(2 / (Real.pi * (c⁻¹ + c⁻¹ : ℝ≥0)))).toNNReal, fun ε ↦ ?_⟩
  have hS : MeasurableSet {x : Fin (Fintype.card (Fin n)) → ℝ | |x i - x j| ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  change Measure.pi _ ((fun g ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀) ⁻¹'
    {x | |x i - x j| ≤ ε}) ≤ _
  rw [← Measure.map_apply (measurable_pi_iff.2 measurable_eigenvalues₀_gaussianEnsemble) hS,
    gaussianEnsemble_eigenvalue_density hβ, withDensity_apply _ hS]
  calc _ ≤ ∫⁻ x in {x : Fin (Fintype.card (Fin n)) → ℝ | |x i - x j| ≤ ε},
        D * (ε : ℝ≥0∞) ^ β * ∏ k, gaussianPDF 0 c⁻¹ (x k) :=
        setLIntegral_mono' hS fun x hx ↦
          (Set.indicator_le_self _ _ x).trans (by simpa only [hc] using hD ε x hx)
    _ = D * (ε : ℝ≥0∞) ^ β * Measure.pi (fun _ ↦ gaussianReal 0 c⁻¹) {x | |x i - x j| ≤ ε} := by
        rw [lintegral_const_mul _ (by fun_prop),
          pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ inv_ne_zero hc0,
          withDensity_apply _ hS]
        rfl
    _ ≤ D * (ε : ℝ≥0∞) ^ β *
        ((√(2 / (Real.pi * (c⁻¹ + c⁻¹ : ℝ≥0)))).toNNReal * ε) := by
        gcongr
        refine (pi_gaussianReal_abs_sub_le_le _ _ hij hv ε).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal]
    _ = _ := by
        rw [ENNReal.coe_mul, pow_succ]
        ring

end TauCeti.Probability
