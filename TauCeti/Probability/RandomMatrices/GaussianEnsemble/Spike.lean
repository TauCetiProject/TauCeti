/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.DotProduct
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.FinitelyManySpikes

/-!
# Rank-one spiked GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates, the GOE for `β = 1` and the GUE otherwise, with any coupling of the arrays across `N`,
and let `u = u_N` be deterministic unit vectors. This file proves the Baik–Ben Arous–Péché phase
transition for the rank-one spiked matrices `H_N + θ u uᴴ` in the form of Benaych-Georges and
Nadakuditi: almost surely the largest eigenvalue tends to `θ + 1 / θ` if `θ > 1` and to the edge `2`
of the semicircle law if `θ ≤ 1`, and the squared overlap of the top eigenvectors with `u` tends to
`1 - 1 / θ ^ 2` if `θ > 1` and to `0` if `θ ≤ 1`. Symmetrically, the smallest eigenvalue tends to
`θ + 1 / θ` if `θ < -1` and to `-2` if `θ ≥ -1`.

These are the cases of a single column of the theorems for finitely many spikes in
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.FinitelyManySpikes`.

The unit vectors may be complex also for the GOE: the isotropic law does not need them to be real.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec`,
  `TauCeti.Probability.ae_tendsto_iInf_eigenvalues_gaussianEnsemble_add_smul_vecMulVec`: the
  largest and the smallest eigenvalue of the spiked GOE and GUE.
* `TauCeti.Probability.ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_one_lt`,
  `TauCeti.Probability.ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_le_one`: the
  squared overlap of its top eigenvectors with the spike.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, Theorems 2.1 and 2.3,
  §3.1.
* J. Baik, G. Ben Arous, S. Péché, *Phase transition of the largest eigenvalue for nonnull complex
  sample covariance matrices*, Ann. Probab. 33 (2005), 1643–1697.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.6.6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
  (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1)

/-- The Gram matrix of a single unit column is `1`. -/
private theorem conjTranspose_replicateCol_mul_replicateCol_eq_one {n : ℕ} {u : Fin n → ℂ}
    (hu : ∑ i, ‖u i‖ ^ 2 = 1) : (replicateCol (Fin 1) u)ᴴ * replicateCol (Fin 1) u = 1 := by
  have h : star u ⬝ᵥ u = 1 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    exact_mod_cast hu
  rw [conjTranspose_replicateCol_mul_replicateCol, h, one_smul]

include hG hu

/-- **The largest eigenvalue of a rank-one spiked GOE or GUE** (Benaych-Georges–Nadakuditi,
Theorem 2.1 and §3.1). Let each array `G n` have independent standard Gaussian coordinates, with
any coupling across `n`, and let `u n` be deterministic unit vectors. Then almost surely the largest
eigenvalue of `H_N + θ u uᴴ`, `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, `u = u n`, tends to
`θ + θ⁻¹` if `θ > 1` and to `2` if `θ ≤ 1`. -/
theorem ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec (θ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
        (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i) atTop
      (𝓝 (if 1 < θ then θ + θ⁻¹ else 2)) := by
  filter_upwards [ae_forall_tendsto_eigenvalues₀_gaussianEnsemble_add (β := β) hG (r := 1)
    (tendsto_const_nhds.congr fun n ↦ (conjTranspose_replicateCol_mul_replicateCol_eq_one
      (hu n)).symm) (θ := fun _ ↦ θ) fun _ _ _ ↦ le_rfl] with ω hω
  refine ((hω 0).congr fun n ↦ ?_).trans_eq (congrArg 𝓝 ?_)
  · rw [IsHermitian.iSup_eigenvalues_eq_eigenvalues₀, dite_eq_left Fintype.card_pos]
    exact congrFun (IsHermitian.eigenvalues₀_congr (congrArg _
      (smul_vecMulVec_star_eq_mul_diagonal_mul (Fin 1) (θ : ℂ) (u n) (u n)).symm) _ _) _
  · rcases lt_or_ge 1 θ with h | h
    · simp [h, h.le]
    · simp [h, h.not_gt, one_add_one_eq_two]

/-- **The smallest eigenvalue of a rank-one spiked GOE or GUE** (Benaych-Georges–Nadakuditi,
Theorem 2.1 and §3.1). In the setting of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec`, almost surely
the smallest eigenvalue of `H_N + θ u uᴴ` tends to `θ + θ⁻¹` if `θ < -1` and to `-2` if `θ ≥ -1`. -/
theorem ae_tendsto_iInf_eigenvalues_gaussianEnsemble_add_smul_vecMulVec (θ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨅ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
        (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i) atTop
      (𝓝 (if θ < -1 then θ + θ⁻¹ else -2)) := by
  filter_upwards [ae_forall_tendsto_eigenvalues₀_rev_gaussianEnsemble_add (β := β) hG (r := 1)
    (tendsto_const_nhds.congr fun n ↦ (conjTranspose_replicateCol_mul_replicateCol_eq_one
      (hu n)).symm) (θ := fun _ ↦ θ) fun _ _ _ ↦ le_rfl] with ω hω
  refine ((hω 0).congr fun n ↦ ?_).trans_eq (congrArg 𝓝 ?_)
  · rw [IsHermitian.iInf_eigenvalues_eq_eigenvalues₀, dite_eq_left Fintype.card_pos]
    exact congrFun (IsHermitian.eigenvalues₀_congr (congrArg _
      (smul_vecMulVec_star_eq_mul_diagonal_mul (Fin 1) (θ : ℂ) (u n) (u n)).symm) _ _) _
  · rcases lt_or_ge θ (-1) with h | h
    · simp [h, h.le]
    · simp [h, h.not_gt, ← neg_add, one_add_one_eq_two]

/-- **The overlap of the outlier eigenvector of a supercritical spiked GOE or GUE**
(Benaych-Georges–Nadakuditi, Theorem 2.3 and §3.1). In the setting of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec` with
`θ > 1`, almost surely, for every choice of unit eigenvectors `e n` of `H_N + θ u uᴴ` for its
largest eigenvalue, the squared overlap `‖uᴴ e n‖ ^ 2` tends to `1 - 1 / θ ^ 2`. -/
theorem ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_one_lt {θ : ℝ} (hθ : 1 < θ) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n : ℕ, Fin (n + 1) → ℂ,
      (∀ᶠ n in atTop, (gaussianEnsemble β (n + 1) (G n ω) +
        (θ : ℂ) • vecMulVec (u n) (star (u n))) *ᵥ e n =
          ((⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
            (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
      (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star (u n) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 (1 - 1 / θ ^ 2)) := by
  filter_upwards [
    ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec (β := β) hG u hu θ,
    ae_forall_tendsto_sum_norm_star_col_dotProduct_sq_gaussianEnsemble_add (β := β) hG
      (tendsto_const_nhds.congr fun n ↦ (conjTranspose_replicateCol_mul_replicateCol_eq_one
        (hu n)).symm) (fun _ ↦ θ)] with ω hmax h e he he₁
  rw [ite_eq_left hθ] at hmax
  simpa using h θ (hθ.trans_le (le_abs_self θ)) _ e hmax (he.mono fun n hn ↦
    (congrArg (fun A ↦ (gaussianEnsemble β (n + 1) (G n ω) + A) *ᵥ e n)
      (smul_vecMulVec_star_eq_mul_diagonal_mul (Fin 1) (θ : ℂ) (u n) (u n)).symm).trans hn) he₁

/-- **The overlap of the top eigenvector of a subcritical spiked GOE or GUE**
(Benaych-Georges–Nadakuditi, Theorem 2.3 and §3.1). In the setting of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec` with
`θ ≤ 1`, almost surely, for every choice of unit eigenvectors `e n` of `H_N + θ u uᴴ` for its
largest eigenvalue, the squared overlap `‖uᴴ e n‖ ^ 2` tends to `0`. -/
theorem ae_tendsto_norm_star_dotProduct_sq_gaussianEnsemble_of_le_one {θ : ℝ} (hθ : θ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n : ℕ, Fin (n + 1) → ℂ,
      (∀ᶠ n in atTop, (gaussianEnsemble β (n + 1) (G n ω) +
        (θ : ℂ) • vecMulVec (u n) (star (u n))) *ᵥ e n =
          ((⨆ i, ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
            (isHermitian_ofReal_smul_vecMulVec_self_star θ (u n))).eigenvalues i : ℝ) : ℂ) • e n) →
      (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
      Tendsto (fun n ↦ ‖star (u n) ⬝ᵥ e n‖ ^ 2) atTop (𝓝 0) := by
  have hθ₂ : |θ| ≤ 1 ∨ 2 ≠ θ + θ⁻¹ := by
    refine (le_or_gt (-1) θ).imp (fun h ↦ abs_le.2 ⟨h, hθ⟩) fun h h₂ ↦ ?_
    linarith [inv_lt_zero.2 (h.trans neg_one_lt_zero)]
  filter_upwards [
    ae_tendsto_iSup_eigenvalues_gaussianEnsemble_add_smul_vecMulVec (β := β) hG u hu θ,
    ae_forall_tendsto_norm_star_col_dotProduct_sq_zero_gaussianEnsemble_add (β := β) hG
      (tendsto_const_nhds.congr fun n ↦ (conjTranspose_replicateCol_mul_replicateCol_eq_one
        (hu n)).symm) (fun _ ↦ θ)] with ω hmax h e he he₁
  rw [ite_eq_right hθ.not_gt] at hmax
  exact h 0 2 hθ₂ _ e hmax (he.mono fun n hn ↦
    (congrArg (fun A ↦ (gaussianEnsemble β (n + 1) (G n ω) + A) *ᵥ e n)
      (smul_vecMulVec_star_eq_mul_diagonal_mul (Fin 1) (θ : ℂ) (u n) (u n)).symm).trans hn) he₁

end TauCeti.Probability
