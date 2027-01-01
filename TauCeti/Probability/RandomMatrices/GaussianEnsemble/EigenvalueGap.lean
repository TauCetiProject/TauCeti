/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.FunctionalCalculus
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.Distributions.Gaussian.Affine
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

* `TauCeti.Probability.exists_pi_gaussianReal_abs_eigenvalues₀_sub_le`: the same bound for shifted
  coordinates, uniformly over variances bounded away from zero.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2, for the density.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- Where `|x i - x j| ≤ ε`, the eigenvalue density is at most a constant times `ε ^ β` times the
density of the centred product Gaussian law of variance `1 / c`. -/
private theorem exists_density_le {M β : ℕ} {c : ℝ≥0} (hc : c ≠ 0) {i j : Fin M} (hij : i < j)
    (Z : ℝ) : ∃ D : ℝ≥0, ∀ (ε : ℝ≥0) (x : Fin M → ℝ), |x i - x j| ≤ ε →
      ENNReal.ofReal (Z * Real.exp (-c * ∑ k, x k ^ 2) *
        ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ (β : ℝ)) ≤
          D * (ε : ℝ≥0∞) ^ β * ∏ k, gaussianPDF 0 c⁻¹ (x k) := by
  have hL := exp_mul_exp_le_mul_prod_gaussianPDFReal (ι := Fin M) hc (β * (M * M))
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
        · refine (prod_prod_abs_sub_rpow_le_mul_exp (Nat.cast_nonneg β) hij x).trans ?_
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
  have hset : {g | |(isHermitian_gaussianEnsemble β n g).eigenvalues₀ i -
      (isHermitian_gaussianEnsemble β n g).eigenvalues₀ j| ≤ ε} =
      (fun g ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀) ⁻¹' {x | |x i - x j| ≤ ε} :=
    by rw [Set.preimage_ofPred_eq]
  rw [hset, ← Measure.map_apply (measurable_pi_iff.2 measurable_eigenvalues₀_gaussianEnsemble) hS,
    gaussianEnsemble_eigenvalue_density hβ, withDensity_apply _ hS]
  calc _ ≤ ∫⁻ x in {x : Fin (Fintype.card (Fin n)) → ℝ | |x i - x j| ≤ ε},
        D * (ε : ℝ≥0∞) ^ β * ∏ k, gaussianPDF 0 c⁻¹ (x k) :=
        setLIntegral_mono' hS fun x hx ↦
          (Set.indicator_le_self _ _ x).trans (by simpa only [hc] using hD ε x hx)
    _ = D * (ε : ℝ≥0∞) ^ β * Measure.pi (fun _ ↦ gaussianReal 0 c⁻¹) {x | |x i - x j| ≤ ε} := by
        rw [lintegral_const_mul _ (by fun_prop),
          pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ inv_ne_zero hc0,
          withDensity_apply _ hS, volume_pi]
    _ ≤ D * (ε : ℝ≥0∞) ^ β *
        ((√(2 / (Real.pi * (c⁻¹ + c⁻¹ : ℝ≥0)))).toNNReal * ε) := by
        gcongr
        refine (pi_gaussianReal_abs_sub_le_le _ _ hij hv ε).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal]
    _ = _ := by
        rw [ENNReal.coe_mul, pow_succ]
        ring

/-- For independent Gaussian coordinates of variance `v ≥ a > 0` and arbitrary means `h`, two given
ordered eigenvalues of the GOE or GUE are within `ε` with probability at most `C ε ^ (β + 1)`,
where `C` does not depend on `v`. -/
theorem exists_pi_gaussianReal_abs_eigenvalues₀_sub_le {β n : ℕ} (hβ : β = 1 ∨ β = 2)
    (h : Fin n × Fin n → ℝ) {a : ℝ≥0}
    (ha : 0 < a) {i j : Fin (Fintype.card (Fin n))} (hij : i ≠ j) :
    ∃ C : ℝ≥0, ∀ v ≥ a, ∀ ε : ℝ≥0, Measure.pi (fun ij ↦ gaussianReal (h ij) v)
      {g | |(isHermitian_gaussianEnsemble β n g).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble β n g).eigenvalues₀ j| ≤ ε} ≤ C * (ε : ℝ≥0∞) ^ (β + 1) := by
  obtain ⟨C, hC⟩ := exists_measure_abs_eigenvalues₀_gaussianEnsemble_sub_le hβ n hij
  refine ⟨(∏ ij, (√2 * Real.exp (h ij ^ 2 / (2 * a))).toNNReal) *
    (C * (NNReal.sqrt (2 * a))⁻¹ ^ (β + 1)),
    fun v hv ε ↦ ?_⟩
  have hv0 : 0 < v := ha.trans_le hv
  refine ((pi_gaussianReal_le_smul_pi_gaussianReal_zero h (v := fun _ ↦ v)
    (fun _ ↦ hv0.ne')) _).trans ?_
  rw [_root_.smul_apply, smul_eq_mul, pi_gaussianReal_zero_eq_map_smul, ENNReal.coe_mul, mul_assoc]
  have hmeas : MeasurableSet {g : Fin n × Fin n → ℝ |
      |(isHermitian_gaussianEnsemble β n g).eigenvalues₀ i -
        (isHermitian_gaussianEnsemble β n g).eigenvalues₀ j| ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.map_apply (by fun_prop) hmeas]
  gcongr
  · rw [ENNReal.ofNNReal_finsetProd]
    refine Finset.prod_le_prod fun ij _ ↦ ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) < a := ha
    gcongr
  · calc _ ≤ Measure.pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
          {g | |(isHermitian_gaussianEnsemble β n g).eigenvalues₀ i -
            (isHermitian_gaussianEnsemble β n g).eigenvalues₀ j| ≤
              ((NNReal.sqrt (2 * a))⁻¹ * ε : ℝ≥0)} := by
          refine measure_mono fun g hg ↦ ?_
          rw [Set.mem_preimage, Set.mem_ofPred_eq] at hg
          let c := √(↑(2 * v : ℝ≥0) : ℝ)
          have hA := isHermitian_gaussianEnsemble β n g
          have heq := (gaussianEnsemble_smul (β := β) c g).trans
            (cfc_const_mul_id c _ hA.isSelfAdjoint).symm
          have hcf := heq ▸ isHermitian_gaussianEnsemble β n (c • g)
          have heig := (Matrix.IsHermitian.eigenvalues₀_congr heq
            (isHermitian_gaussianEnsemble β n (c • g)) hcf).trans
              (hA.eigenvalues₀_cfc (fun _ _ _ _ hle ↦
                mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)) hcf)
          rw [heig, Function.comp_apply, Function.comp_apply, ← mul_sub, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)] at hg
          rw [Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_inv, Real.coe_sqrt,
            ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
          refine le_trans ?_ hg
          gcongr
      _ ≤ _ := (hC _).trans_eq (by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc])

end TauCeti.Probability
