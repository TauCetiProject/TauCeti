/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.BetaGas.Basic
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.WignerCoupling
import TauCeti.Probability.RandomMatrix.Wigner.Edge.Limit

/-!
# Edge limits of the Gaussian orthogonal and unitary ensembles

The largest eigenvalue of `gaussianEnsemble β N` tends to `2`, the smallest tends to `-2`, and
the Euclidean operator norm tends to `2`. For `β ≠ 1` the matrix is the GUE matrix, so the
statements hold for every `β`.

Take one array `ω : ℕ × ℕ → ℝ` of independent standard Gaussians, under the product law
`Measure.infinitePi fun _ ↦ gaussianReal 0 1`. The ensembles built from its `N × N` corners are
the normalized corners of a single Wigner matrix
(`TauCeti.Probability.gaussianEnsemble_corner_eq_wignerMatrix`), whose upper entries are independent
and share a centred law with second absolute moment `1` and Gaussian moments of every order. The
edge limit of Wigner matrices therefore applies, and both extreme eigenvalues converge almost
surely. The operator norm of a Hermitian matrix is the larger of the absolute values of its
extreme eigenvalues, so it converges almost surely as well.

Almost sure convergence implies convergence in probability. Convergence in probability depends
only on the law of each array, so it holds for any arrays with independent standard Gaussian
coordinates, on any probability spaces, with no coupling across sizes.

## Main results

* `TauCeti.Probability.ae_tendsto_eigenvalues₀_zero_and_card_sub_one_gaussianEnsemble_infinitePi`:
  almost surely, for the corners of one Gaussian array, the largest eigenvalue tends to `2` and
  the smallest to `-2`.
* `TauCeti.Probability.ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi`: almost surely, for the
  corners of one Gaussian array, the operator norm tends to `2`.
* `TauCeti.Probability.tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two`,
  `TauCeti.Probability.tendsto_measure_le_abs_eigenvalues₀_card_sub_one_gaussianEnsemble_add_two`
  and `TauCeti.Probability.tendsto_measure_le_abs_l2_opNorm_gaussianEnsemble_sub_two`: for arrays
  with independent standard Gaussian coordinates, the largest eigenvalue tends to `2`, the
  smallest to `-2` and the operator norm to `2`, in probability.
* `TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt`: the same limit for the
  largest particle of the Gaussian beta gas at `β = 1` and `β = 2`, which is the largest eigenvalue
  of the GOE and the GUE.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.6.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), Theorem 2.12.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.L2Operator

namespace TauCeti.Probability

/-- **Edge limits of the GOE and GUE for the corners of one Gaussian array.** Under the product
of standard Gaussians on `ℕ × ℕ → ℝ`, almost surely the largest eigenvalue of the Gaussian
ensemble of the `(n + 1) × (n + 1)` corner tends to `2` and the smallest tends to `-2`. -/
theorem ae_tendsto_eigenvalues₀_zero_and_card_sub_one_gaussianEnsemble_infinitePi (β : ℕ) :
    ∀ᵐ (ω : ℕ × ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1),
      Tendsto (fun n : ℕ ↦ (isHermitian_gaussianEnsemble β (n + 1)
          (fun p ↦ ω (p.1.val, p.2.val))).eigenvalues₀ ⟨0, Fintype.card_pos⟩) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦ (isHermitian_gaussianEnsemble β (n + 1)
          (fun p ↦ ω (p.1.val, p.2.val))).eigenvalues₀
            ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩)
        atTop (𝓝 (-2)) := by
  have hind : iIndepFun (gaussianWignerUpper β) (Measure.infinitePi fun _ ↦ gaussianReal 0 1) :=
    (iIndepFun_gaussianWigner (fun _ ↦ gaussianReal 0 1) β).precomp (g := Sum.inl) Sum.inl_injective
  have h := hind.ae_tendsto_eigenvalues₀_zero_and_card_sub_one_wignerMatrix
    (identDistrib_gaussianWignerUpper (fun _ ↦ gaussianReal 0 1) β)
    (memLp_gaussianWignerUpperEntry β (by simp)) (integral_gaussianWignerUpperEntry β) (v := 1)
    (by simpa using integral_norm_gaussianWignerUpperEntry_sq β)
    (identDistrib_gaussianWignerDiag (fun _ ↦ gaussianReal 0 1) β)
    (memLp_gaussianWignerDiagEntry β (by simp))
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at h
  filter_upwards [h] with ω hω
  simpa only [gaussianEnsemble_corner_eq_wignerMatrix] using hω

/-- **The operator norm of the GOE and GUE for the corners of one Gaussian array.** Under the
product of standard Gaussians on `ℕ × ℕ → ℝ`, almost surely the Euclidean operator norm of the
Gaussian ensemble of the `(n + 1) × (n + 1)` corner tends to `2`. -/
theorem ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi (β : ℕ) :
    ∀ᵐ (ω : ℕ × ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1),
      Tendsto (fun n : ℕ ↦ ‖gaussianEnsemble β (n + 1) fun p ↦ ω (p.1.val, p.2.val)‖)
        atTop (𝓝 2) := by
  filter_upwards [ae_tendsto_eigenvalues₀_zero_and_card_sub_one_gaussianEnsemble_infinitePi β]
    with ω hω
  simp_rw [(isHermitian_gaussianEnsemble β _ _).l2_opNorm_eq_max_abs_eigenvalues₀]
  simpa using hω.1.abs.max hω.2.abs

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  {G : ∀ n, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}

/-- **The largest eigenvalue of the GOE and GUE tends to `2` in probability.** Let `G n` be
arrays with independent standard Gaussian coordinates, on possibly different probability spaces.
For every `ε > 0`, the probability that the largest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `2` tends to `0`. For `β ≠ 1` the matrix is the GUE
matrix, so this holds for every `β`. -/
theorem tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |(isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ - 2|}) atTop (𝓝 0) := by
  simpa only [Real.dist_eq] using tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
    (μ := fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    (fun _ ↦ Fin.val_injective.prodMap Fin.val_injective) hG
    (fun _ ↦ (measurable_eigenvalues₀_gaussianEnsemble _).aemeasurable)
    ((ae_tendsto_eigenvalues₀_zero_and_card_sub_one_gaussianEnsemble_infinitePi β).mono
      fun _ h ↦ h.1) hε

/-- **The smallest eigenvalue of the GOE and GUE tends to `-2` in probability.** Let `G n` be
arrays with independent standard Gaussian coordinates, on possibly different probability spaces.
For every `ε > 0`, the probability that the smallest eigenvalue of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `-2` tends to `0`. -/
theorem tendsto_measure_le_abs_eigenvalues₀_card_sub_one_gaussianEnsemble_add_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |(isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀
      ⟨Fintype.card (Fin (n + 1)) - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩ + 2|})
      atTop (𝓝 0) := by
  simpa only [Real.dist_eq, sub_neg_eq_add] using
    tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      (fun _ ↦ Fin.val_injective.prodMap Fin.val_injective) hG
      (fun _ ↦ (measurable_eigenvalues₀_gaussianEnsemble _).aemeasurable)
      ((ae_tendsto_eigenvalues₀_zero_and_card_sub_one_gaussianEnsemble_infinitePi β).mono
        fun _ h ↦ h.2) hε

/-- **The operator norm of the GOE and GUE tends to `2` in probability.** Let `G n` be arrays with
independent standard Gaussian coordinates, on possibly different probability spaces. For every
`ε > 0`, the probability that the Euclidean operator norm of `gaussianEnsemble β N (G n)`,
`N = n + 1`, is at distance at least `ε` from `2` tends to `0`. -/
theorem tendsto_measure_le_abs_l2_opNorm_gaussianEnsemble_sub_two (β : ℕ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤ |‖gaussianEnsemble β (n + 1) (G n ω)‖ - 2|}) atTop (𝓝 0) := by
  simpa only [Real.dist_eq, Function.comp_apply] using
    tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      (fun _ ↦ Fin.val_injective.prodMap Fin.val_injective) hG
      (fun _ ↦ (continuous_norm.comp continuous_gaussianEnsemble).aemeasurable)
      (ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi β) hε

open Set in
/-- **The largest particle of the Gaussian beta gas at `β = 1, 2` tends to the edge.** For `M > 2`,
the probability that some particle of the `n`-particle Gaussian beta gas at `β = 1` or `β = 2`
exceeds `M` tends to `0`. The gas is the eigenvalue law of the Gaussian orthogonal or unitary
ensemble (`TauCeti.Probability.hasLaw_iSup_eigenvalues_gaussianEnsemble`), whose largest eigenvalue
tends to `2` in probability. -/
theorem tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt {β : ℕ} (hβ : β = 1 ∨ β = 2) {M : ℝ}
    (hM : 2 < M) :
    Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | ∃ j, M < y j}) atTop (𝓝 0) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have h := tendsto_measure_le_abs_eigenvalues₀_zero_gaussianEnsemble_sub_two β
    (P := fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) (G := fun _ ↦ id) (fun _ ↦ HasLaw.id)
    (sub_pos.2 hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun n ↦ ?_
  have hlaw := (hasLaw_iSup_eigenvalues_gaussianEnsemble (n := n + 1) hβ
    (HasLaw.id (μ := Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1))).map_eq
  have hset : {y : Fin (n + 1) → ℝ | ∃ j, M < y j} = (fun y ↦ ⨆ i, y i) ⁻¹' Ioi M := by
    ext y
    simp [lt_ciSup_iff (finite_range y).bddAbove]
  rw [hset, ← Measure.map_apply (.iSup measurable_pi_apply) measurableSet_Ioi, ← hlaw,
    Measure.map_apply measurable_iSup_eigenvalues_gaussianEnsemble measurableSet_Ioi]
  refine measure_mono fun g hg ↦ ?_
  simp only [mem_preimage, mem_Ioi] at hg
  simp only [mem_ofPred_eq, id]
  set hA := isHermitian_gaussianEnsemble β (n + 1) g
  have hle : ⨆ i, hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    ciSup_le fun i ↦ hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.zero_le _))
  exact (by linarith : M - 2 ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - 2).trans (le_abs_self _)

end TauCeti.Probability
