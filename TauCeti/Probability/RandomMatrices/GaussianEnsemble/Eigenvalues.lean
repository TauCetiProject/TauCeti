/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Normalization
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Density
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SimpleSpectrum
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.RandomMatrix.Eigenvalues

/-!
# Eigenvalue laws of the Gaussian orthogonal and unitary ensembles

The decreasing eigenvalues of the Gaussian orthogonal ensemble `goeMeasure n` (`β = 1`) and of the
Gaussian unitary ensemble `gueMeasure n` (`β = 2`) have the density
`n! Z⁻¹ exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` on the strictly decreasing chamber, where
`Z = TauCeti.Probability.hermiteBetaPartition β n` is the Gaussian Selberg integral. Equivalently,
the ordered eigenvalue law is `n!` times the restriction of the Hermite beta ensemble
`TauCeti.Probability.hermiteBetaEnsemble β n` to that chamber. Moreover the matrix is
`U diag(λ) U⋆` for a decreasing eigenvalue vector `λ` with this law and an independent unitary
(for `β = 2`) or orthogonal (for `β = 1`) frame `U` with Haar probability law. The Gaussian Selberg
integral is explicit: `Z` is `(β n / 2) ^ (-(n / 2 + β n (n - 1) / 4)) (2 π) ^ (n / 2)` times
`∏_{j=1}^n Γ(1 + j β / 2) / Γ(1 + β / 2)` (`TauCeti.Probability.hermiteBetaSelbergConst`). At
`β = 2` it is `sf(n) (2π) ^ (n / 2) n ^ (-n² / 2)`, where `sf(n) = 1! 2! ⋯ n!`.

Every statistic of the eigenvalues that does not depend on their order, such as the empirical
spectral measure, the largest eigenvalue or the eigenvalue counts in windows, therefore has the
law of the same statistic of the Hermite beta ensemble. The Hermite ensemble at `β = 2` is the
determinantal ensemble of the dilated Hermite functions, so the joint law of the eigenvalue counts
of the GUE in finitely many windows is the corresponding determinantal count law, and its gap
probabilities and count generating functions are finite determinants.

The proof weights the spectral decomposition of Frobenius volume,
`TauCeti.exists_withDensity_comp_orderedEigenvalues_eq_smul_map`, by the Gaussian density. The
density is `exp (-(β n / 4) ‖H‖²)` up to a constant, and `‖H‖²` is the sum of the squared
eigenvalues. The unknown constants of the decomposition and of the Gaussian density combine to
`n!`, because both sides are probability measures and the Hermite ensemble, being invariant under
permutations of the coordinates, gives the decreasing chamber mass `1 / n!`.

## Main results

* `TauCeti.Probability.gueMeasure_eq_map_prod_haarProb`,
  `TauCeti.Probability.goeMeasure_eq_map_prod_haarProb`: the GUE and GOE are the laws of
  `U diag(λ) U⋆` with independent ordered eigenvalues `λ` and Haar frames `U`.
* `TauCeti.Probability.ae_strictAnti_orderedEigenvalues_gueMeasure`,
  `TauCeti.Probability.ae_strictAnti_orderedEigenvalues_goeMeasure`: the eigenvalues are almost
  surely distinct.
* `TauCeti.Probability.map_orderedEigenvalues_gueMeasure`,
  `TauCeti.Probability.map_orderedEigenvalues_goeMeasure`: the ordered eigenvalue laws.
* `TauCeti.Probability.map_orderedEigenvalues_gueMeasure_eq_withDensity`: the ordered GUE
  eigenvalue density with the explicit normalization.
* `TauCeti.Probability.map_orderedEigenvalues_goeMeasure_eq_withDensity`: the ordered GOE
  eigenvalue density with the explicit normalization.
* `TauCeti.Probability.gaussianEnsemble_eigenvalue_density`: the density of the decreasing
  eigenvalue vector of `TauCeti.Probability.gaussianEnsemble β n` for `β = 1` and `β = 2`.
* `TauCeti.Probability.map_comp_orderedEigenvalues_gueMeasure`,
  `TauCeti.Probability.map_comp_orderedEigenvalues_goeMeasure`: symmetric statistics of the
  eigenvalues have the law of the same statistic of the Hermite beta ensemble.
* `lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure_eq_hermiteBetaEnsemble` in the
  namespace `TauCeti.Probability`: sums of a function of `k` eigenvalues have the same expectation
  as for the Hermite ensemble at `β = 1`.
* `TauCeti.Probability.identDistrib_particleCount_orderedEigenvalues_goeMeasure`: the number of GOE
  eigenvalues in a window has the law of the number of particles of the Hermite ensemble at
  `β = 1` in it. In particular both numbers have the same mean
  (`lintegral_particleCount_orderedEigenvalues_goeMeasure_eq_hermiteBetaEnsemble`) and take each
  value with the same probability
  (`measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_hermiteBetaEnsemble`).
* `TauCeti.Probability.map_comp_eigenvalues_gaussianEnsemble`,
  `TauCeti.Probability.map_spectralMeasure_gaussianEnsemble`: the same, for `β = 1` and `β = 2`,
  for the matrices `TauCeti.Probability.gaussianEnsemble β n` built from independent standard
  Gaussian coordinates, in particular for their empirical spectral measures.
* `ProbabilityTheory.HasLaw.measureReal_comp_eigenvalues_gaussianEnsemble_mem`: the probability of
  a symmetric eigenvalue event of `TauCeti.Probability.gaussianEnsemble 2 n` under any law with
  independent standard Gaussian coordinates is its probability under the GUE measure.
* `ProbabilityTheory.HasLaw.measureReal_comp_eigenvalues_gaussianEnsemble_one_mem_of_goeMatrix`: the
  probability of a symmetric eigenvalue event of `TauCeti.Probability.gaussianEnsemble 1 n` is its
  probability under the GOE measure, when the matrix built from the coordinates has the GOE law.
* `TauCeti.Probability.measurable_spectralMeasure_gaussianEnsemble`,
  `TauCeti.Probability.hasLaw_spectralMeasure_gaussianEnsemble`: the empirical spectral measure of
  `TauCeti.Probability.gaussianEnsemble β n` is a measurable function of the array, and for
  `β = 1, 2` it has the law of the empirical measure of the Gaussian beta gas.
* `TauCeti.Probability.measurable_iSup_eigenvalues_gaussianEnsemble`,
  `TauCeti.Probability.hasLaw_iSup_eigenvalues_gaussianEnsemble`: the largest eigenvalue of
  `TauCeti.Probability.gaussianEnsemble β n` is a measurable function of the array, and for
  `β = 1, 2` it has the law of the largest particle of the Gaussian beta gas.
* `ProbabilityTheory.HasLaw.measureReal_iSup_eigenvalues_gaussianEnsemble_le`: for `β = 1, 2` the
  largest eigenvalue is at most `t` with the probability that all particles of the Hermite ensemble
  are at most `t`.
* `TauCeti.Probability.measurable_eigenvalues₀_gaussianEnsemble`: every ordered eigenvalue of
  `TauCeti.Probability.gaussianEnsemble β n` is a measurable function of the array.
* `TauCeti.Probability.lipschitzWith_eigenvalues₀_gaussianEnsemble` and
  `TauCeti.Probability.lipschitzWith_iSup_eigenvalues_gaussianEnsemble`: for every `β`, the
  ordered eigenvalues and the largest eigenvalue of `TauCeti.Probability.gaussianEnsemble β n`
  are `√2 / √n`-Lipschitz in the Euclidean coordinates of the array, by Weyl's perturbation
  bound and the operator-norm bound `TauCeti.Probability.l2_opNorm_gaussianEnsemble_sub_le`.
* `TauCeti.Probability.map_particleCount_orderedEigenvalues_gueMeasure`,
  `TauCeti.Probability.integral_pow_particleCount_orderedEigenvalues_gueMeasure`,
  `TauCeti.Probability.measureReal_gueMeasure_particleCount_orderedEigenvalues_eq_zero`: the GUE
  eigenvalue counts are determinantal.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2 with (2.5.4), Corollary 2.5.4, and Lemma 3.2.2.
-/

public section

noncomputable section

open MeasureTheory Matrix Matrix.UnitaryGroup Module ProbabilityTheory Real Set selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### Gaussian laws on self-adjoint matrices -/

section Gaussian

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- A probability measure on self-adjoint matrices with density proportional to
`exp (-(β n / 4) ‖H‖²)` against Frobenius volume, where `β` is one over the reals and two over the
complexes, is the law of `U diag(λ) U⋆` for independent `λ`, distributed as `n!` times the
Hermite beta ensemble on the strictly decreasing chamber, and `U` Haar distributed. -/
private theorem eq_map_prod_haarProb_of_eq_withDensity
    {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K)
    (hμ : μ = volume.withDensity fun H ↦
      ENNReal.ofReal (K * rexp (-(finrank ℝ 𝕜 * n / 4 : ℝ) * ‖H‖ ^ 2))) :
    μ = (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble (finrank ℝ 𝕜) n).restrict {x | StrictAnti x}).prod
      (haarProb (unitaryGroup (Fin n) 𝕜))).map
        fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  set β : ℝ := (finrank ℝ 𝕜 : ℝ) with hβdef
  have hβ : 0 < β := Nat.cast_pos.mpr finrank_pos
  -- The density is `K` times a function of the ordered eigenvalues.
  refine eq_map_prod_haarProb_of_withDensity_ofReal_mul
    (w := fun d ↦ rexp (-(β * n / 4) * ∑ i, d i ^ 2)) (by fun_prop) hK
    (hermiteBetaPartition_pos hβ n) ?_ ?_ (hermiteBetaEnsemble_setOf_strictAnti hβ n)
  · rw [hμ]
    simp only [sum_orderedEigenvalues_sq]
  · rw [hermiteBetaEnsemble_def]
    congr 1
    funext d
    rw [hermiteBetaPDF_def, hermiteBetaPDFReal_def, hermiteBetaWeight_eq, hβdef, Real.rpow_natCast]

end Gaussian

/-! ### The unitary ensemble -/

/-- **Eigenvalues and eigenvectors of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 2.5.2 and
Corollary 2.5.4). The GUE is the law of `U diag(λ) U⋆`, where the decreasing eigenvalue vector
`λ` has `n!` times the Hermite ensemble at `β = 2` on the strictly decreasing chamber as its law
and the unitary frame `U` is independent of `λ` with Haar probability law. -/
theorem gueMeasure_eq_map_prod_haarProb (n : ℕ) :
    gueMeasure n = (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 2 n).restrict {x | StrictAnti x}).prod
      (haarProb (unitaryGroup (Fin n) ℂ))).map
        fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  have h := eq_map_prod_haarProb_of_eq_withDensity (μ := gueMeasure n)
    (K := ((n : ℝ) / (2 * π)) ^ ((n : ℝ) ^ 2 / 2)) (by positivity) (by
      rw [gueMeasure_eq_withDensity_volume]
      refine withDensity_congr_ae (ae_of_all _ fun H ↦ ?_)
      simp only [norm_sq_eq_rclike_re_trace_sq, RCLike.re_to_complex, Complex.finrank_real_complex]
      ring_nf)
  simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using h

/-- The eigenvalues of a GUE matrix are almost surely distinct. -/
theorem ae_strictAnti_orderedEigenvalues_gueMeasure (n : ℕ) :
    ∀ᵐ H ∂gueMeasure n, StrictAnti (orderedEigenvalues H) :=
  Measure.ae_strictAnti_orderedEigenvalues (ν := volume) _
    (gueMeasure_eq_withDensity_volume n ▸ withDensity_absolutelyContinuous _ _)

/-- **Ordered eigenvalue law of the GUE** (Anderson–Guionnet–Zeitouni, Theorem 2.5.2). The
decreasing eigenvalue vector of the GUE has `n!` times the Hermite ensemble at `β = 2` on the
strictly decreasing chamber as its law: its density is
`n! Z⁻¹ exp (-(n / 2) ∑ᵢ xᵢ²) ∏_{i<j} (xᵢ - xⱼ)²` there, with
`Z = TauCeti.Probability.hermiteBetaPartition 2 n`. -/
theorem map_orderedEigenvalues_gueMeasure (n : ℕ) :
    (gueMeasure n).map orderedEigenvalues =
      (n ! : ℝ≥0∞) • (hermiteBetaEnsemble 2 n).restrict {x | StrictAnti x} := by
  rw [gueMeasure_eq_map_prod_haarProb,
    map_orderedEigenvalues_map_selfAdjointConj_diagonal_smul_restrict]

/-- **Ordered eigenvalue density of the GUE** with the explicit Gaussian Selberg constant
(Anderson–Guionnet–Zeitouni, Theorem 2.5.2 and (2.5.4), rescaled by `√n`). The decreasing
eigenvalue vector of the GUE has the density
`n! n ^ (n² / 2) / (sf(n) (2π) ^ (n / 2)) exp (-(n / 2) ∑ᵢ xᵢ²) ∏_{i<j} (xᵢ - xⱼ)²` on the
strictly decreasing chamber and zero elsewhere, where `sf(n) = 1! 2! ⋯ n!`. -/
theorem map_orderedEigenvalues_gueMeasure_eq_withDensity (n : ℕ) :
    (gueMeasure n).map orderedEigenvalues = volume.withDensity
      ({x : Fin n → ℝ | StrictAnti x}.indicator fun x ↦
        ENNReal.ofReal (n ! * √n ^ (n ^ 2) / (n.superFactorial * √(2 * π) ^ n) *
          rexp (-(n / 2) * ∑ i, x i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2)) := by
  rw [map_orderedEigenvalues_gueMeasure,
    smul_restrict_setOf_strictAnti_hermiteBetaEnsemble_eq_withDensity, hermiteBetaPartition_two]
  simp only [Real.rpow_two, sq_abs, div_div_eq_mul_div, show (2 * n / 4 : ℝ) = n / 2 by ring]

/-- **Symmetric statistics of the GUE eigenvalues.** A statistic of the eigenvalues that does not
depend on their order has, under the GUE, the law of the same statistic of the Hermite ensemble at
`β = 2`: the eigenvalues in uniformly random order form that ensemble. -/
theorem map_comp_orderedEigenvalues_gueMeasure {X : Type*} [MeasurableSpace X]
    {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    (gueMeasure n).map (F ∘ orderedEigenvalues) = (hermiteBetaEnsemble 2 n).map F := by
  rw [← Measure.map_map hF continuous_orderedEigenvalues.measurable,
    map_orderedEigenvalues_gueMeasure, map_smul_restrict_setOf_strictAnti_hermiteBetaEnsemble _
      hF hFσ]

/-! ### The orthogonal ensemble -/

/-- **Eigenvalues and eigenvectors of the GOE** (Anderson–Guionnet–Zeitouni, Theorem 2.5.2 and
Corollary 2.5.4). The GOE is the law of `U diag(λ) U⋆`, where the decreasing eigenvalue vector
`λ` has `n!` times the Hermite ensemble at `β = 1` on the strictly decreasing chamber as its law
and the orthogonal frame `U` is independent of `λ` with Haar probability law. -/
theorem goeMeasure_eq_map_prod_haarProb (n : ℕ) :
    goeMeasure n = (((n ! : ℝ≥0∞) • (hermiteBetaEnsemble 1 n).restrict {x | StrictAnti x}).prod
      (haarProb (orthogonalGroup (Fin n) ℝ))).map
        fun p ↦ selfAdjointConj p.2 (selfAdjointDiagonal p.1) := by
  have h := eq_map_prod_haarProb_of_eq_withDensity (μ := goeMeasure n)
    (K := ((n : ℝ) / (4 * π)) ^ ((n : ℝ) * ((n : ℝ) + 1) / 4)) (by positivity) (by
      rw [goeMeasure_eq_withDensity_volume]
      refine withDensity_congr_ae (ae_of_all _ fun H ↦ ?_)
      simp only [norm_sq_eq_rclike_re_trace_sq, RCLike.re_to_real, finrank_self]
      ring_nf)
  simpa only [finrank_self, Nat.cast_one] using h

/-- The eigenvalues of a GOE matrix are almost surely distinct. -/
theorem ae_strictAnti_orderedEigenvalues_goeMeasure (n : ℕ) :
    ∀ᵐ H ∂goeMeasure n, StrictAnti (orderedEigenvalues H) :=
  Measure.ae_strictAnti_orderedEigenvalues (ν := volume) _
    (goeMeasure_eq_withDensity_volume n ▸ withDensity_absolutelyContinuous _ _)

/-- **Ordered eigenvalue law of the GOE** (Anderson–Guionnet–Zeitouni, Theorem 2.5.2). The
decreasing eigenvalue vector of the GOE has `n!` times the Hermite ensemble at `β = 1` on the
strictly decreasing chamber as its law: its density is
`n! Z⁻¹ exp (-(n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|` there, with
`Z = TauCeti.Probability.hermiteBetaPartition 1 n`. -/
theorem map_orderedEigenvalues_goeMeasure (n : ℕ) :
    (goeMeasure n).map orderedEigenvalues =
      (n ! : ℝ≥0∞) • (hermiteBetaEnsemble 1 n).restrict {x | StrictAnti x} := by
  rw [goeMeasure_eq_map_prod_haarProb,
    map_orderedEigenvalues_map_selfAdjointConj_diagonal_smul_restrict]

/-- **Ordered eigenvalue density of the GOE** with the explicit Gaussian Selberg constant
(Anderson–Guionnet–Zeitouni, Theorem 2.5.2 and (2.5.4), rescaled by `√n`). The decreasing
eigenvalue vector of the GOE has the density
`n! Z⁻¹ exp (-(n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|` on the strictly decreasing chamber and zero
elsewhere, where `Z = TauCeti.Probability.hermiteBetaSelbergConst 1 (n / 2) n`. -/
theorem map_orderedEigenvalues_goeMeasure_eq_withDensity (n : ℕ) :
    (goeMeasure n).map orderedEigenvalues = volume.withDensity
      ({x : Fin n → ℝ | StrictAnti x}.indicator fun x ↦
        ENNReal.ofReal (n ! / hermiteBetaSelbergConst 1 (n / 2) n *
          rexp (-(n / 4) * ∑ i, x i ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j|)) := by
  rw [map_orderedEigenvalues_goeMeasure,
    smul_restrict_setOf_strictAnti_hermiteBetaEnsemble_eq_withDensity,
    hermiteBetaPartition_eq_hermiteBetaSelbergConst zero_le_one]
  simp only [one_mul, Real.rpow_one]

/-- **Symmetric statistics of the GOE eigenvalues.** A statistic of the eigenvalues that does not
depend on their order has, under the GOE, the law of the same statistic of the Hermite ensemble at
`β = 1`: the eigenvalues in uniformly random order form that ensemble. -/
theorem map_comp_orderedEigenvalues_goeMeasure {X : Type*} [MeasurableSpace X]
    {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    (goeMeasure n).map (F ∘ orderedEigenvalues) = (hermiteBetaEnsemble 1 n).map F := by
  rw [← Measure.map_map hF continuous_orderedEigenvalues.measurable,
    map_orderedEigenvalues_goeMeasure, map_smul_restrict_setOf_strictAnti_hermiteBetaEnsemble _
      hF hFσ]

/-- **Statistics of `k` of the GOE eigenvalues.** For the GOE of size `n` with eigenvalues `λ` and
every measurable `f ≥ 0`, the expected sum of `f (λ ∘ a)` over the injective choices `a` of `k`
indices is the expected sum of `f (x ∘ a)` for the particles `x` of the Hermite ensemble at
`β = 1`. -/
theorem lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure_eq_hermiteBetaEnsemble {k : ℕ}
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, ∑ a : Fin k ↪ Fin n, f (orderedEigenvalues H ∘ a) ∂goeMeasure n =
      ∫⁻ x, ∑ a : Fin k ↪ Fin n, f (x ∘ a) ∂hermiteBetaEnsemble 1 n := by
  let F : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦ ∑ a : Fin k ↪ Fin n, f (x ∘ a)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun a _ ↦ hf.comp (by fun_prop)
  have hFσ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : F (x ∘ σ) = F x :=
    -- Reindexing by `a ↦ σ ∘ a`: `(x ∘ σ) ∘ a = x ∘ (σ ∘ a)`.
    Fintype.sum_equiv ((Equiv.refl _).embeddingCongr σ) _ _ fun a ↦ congrArg f <| by
      ext i
      simp
  have h : IdentDistrib (F ∘ orderedEigenvalues) F (goeMeasure n) (hermiteBetaEnsemble 1 n) :=
    ⟨(hF.comp continuous_orderedEigenvalues.measurable).aemeasurable, hF.aemeasurable,
      map_comp_orderedEigenvalues_goeMeasure hF hFσ⟩
  exact h.lintegral_eq

/-- **Eigenvalue counts of the GOE.** The number of GOE eigenvalues, counted with multiplicity, in a
measurable window has the law of the number of particles of the Hermite ensemble at `β = 1` in
it. -/
theorem identDistrib_particleCount_orderedEigenvalues_goeMeasure {B : Set ℝ}
    (hB : MeasurableSet B) :
    IdentDistrib (fun H ↦ particleCount (orderedEigenvalues H) B) (fun x ↦ particleCount x B)
      (goeMeasure n) (hermiteBetaEnsemble 1 n) where
  aemeasurable_fst :=
    ((measurable_particleCount hB).comp continuous_orderedEigenvalues.measurable).aemeasurable
  aemeasurable_snd := (measurable_particleCount hB).aemeasurable
  map_eq := map_comp_orderedEigenvalues_goeMeasure (measurable_particleCount hB)
    fun σ x ↦ particleCount_comp_equiv σ x B

/-- The expected number of GOE eigenvalues in a measurable window is the expected number of
particles of the Hermite ensemble at `β = 1` in it. -/
theorem lintegral_particleCount_orderedEigenvalues_goeMeasure_eq_hermiteBetaEnsemble {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ H, particleCount (orderedEigenvalues H) B ∂goeMeasure n =
      ∫⁻ x, particleCount x B ∂hermiteBetaEnsemble 1 n := by
  have hc : Measurable fun k : ℕ ↦ (k : ℝ≥0∞) := measurable_of_countable _
  simpa only [Function.comp_def] using
    ((identDistrib_particleCount_orderedEigenvalues_goeMeasure hB).comp hc).lintegral_eq

/-- The probability that exactly `k` GOE eigenvalues lie in a measurable window is the probability
that exactly `k` particles of the Hermite ensemble at `β = 1` do. -/
theorem measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_hermiteBetaEnsemble {B : Set ℝ}
    (hB : MeasurableSet B) (k : ℕ) :
    (goeMeasure n).real {H | particleCount (orderedEigenvalues H) B = k} =
      (hermiteBetaEnsemble 1 n).real {x | particleCount x B = k} := by
  have h := (identDistrib_particleCount_orderedEigenvalues_goeMeasure (n := n) hB).measure_mem_eq
    (measurableSet_singleton k)
  simp only [Set.preimage, Set.mem_singleton_iff] at h
  rw [measureReal_def, measureReal_def, h]

/-! ### The matrices built from Gaussian coordinates -/

/-- The decreasing eigenvalues of `TauCeti.Probability.gaussianEnsemble 1 n g` are the ordered
eigenvalues of the real symmetric matrix `TauCeti.Probability.goeMatrix n g`. -/
theorem eigenvalues₀_gaussianEnsemble_one_eq_orderedEigenvalues_goeMatrix
    (g : Fin n × Fin n → ℝ) :
    (isHermitian_gaussianEnsemble 1 n g).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm =
      orderedEigenvalues (goeMatrix n g) := by
  refine congrArg (· ∘ Fin.cast (Fintype.card_fin n).symm)
    (((isHermitian_gaussianEnsemble 1 n g).eigenvalues₀_congr
      (map_ofReal_coe_goeMatrix n g).symm ?_).trans ?_)
  · simpa using isHermitian_gaussianEnsemble 1 n g
  · exact (isHermitian_coe (goeMatrix n g)).eigenvalues₀_map_algebraMap _

/-- The decreasing eigenvalues of `TauCeti.Probability.gaussianEnsemble 2 n g` are the ordered
eigenvalues of the Hermitian matrix `TauCeti.Probability.gueMatrix n g`. -/
theorem eigenvalues₀_gaussianEnsemble_two_eq_orderedEigenvalues_gueMatrix
    (g : Fin n × Fin n → ℝ) :
    (isHermitian_gaussianEnsemble 2 n g).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm =
      orderedEigenvalues (gueMatrix n g) :=
  congrArg (· ∘ Fin.cast (Fintype.card_fin n).symm)
    ((isHermitian_gaussianEnsemble 2 n g).eigenvalues₀_congr (coe_gueMatrix n g).symm _)

/-- **Ordered eigenvalue density of the Gaussian ensembles** (Anderson–Guionnet–Zeitouni,
Theorem 2.5.2 and (2.5.4), rescaled by `√n`). For `β = 1` (GOE) and `β = 2` (GUE) and independent
standard Gaussian coordinates, the decreasing eigenvalue vector of
`TauCeti.Probability.gaussianEnsemble β n` has the density
`n! Z⁻¹ exp (-(β n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ| ^ β` on the decreasing chamber and zero
elsewhere, where `Z = TauCeti.Probability.hermiteBetaSelbergConst β (β n / 2) n` is the Gaussian
Selberg integral, `(β n / 2) ^ (-(n / 2 + β n (n - 1) / 4)) (2 π) ^ (n / 2)` times
`∏_{j=1}^n Γ(1 + j β / 2) / Γ(1 + β / 2)`. -/
theorem gaussianEnsemble_eigenvalue_density {β : ℕ} (hβ : β = 1 ∨ β = 2) (n : ℕ) :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        (fun g ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀) = volume.withDensity
      ({x : Fin (Fintype.card (Fin n)) → ℝ | Antitone x}.indicator fun x ↦
        ENNReal.ofReal (n ! / hermiteBetaSelbergConst β (β * n / 2) n *
          rexp (-(β * n / 4) * ∑ i, x i ^ 2) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (β : ℝ))) := by
  have hlaw : (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
      (fun g ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀ ∘
        Fin.cast (Fintype.card_fin n).symm) =
      (n ! : ℝ≥0∞) • (hermiteBetaEnsemble β n).restrict {x | StrictAnti x} := by
    rcases hβ with rfl | rfl
    · simp only [eigenvalues₀_gaussianEnsemble_one_eq_orderedEigenvalues_goeMatrix]
      rw [Nat.cast_one, ← map_orderedEigenvalues_goeMeasure, goeMeasure_def,
        Measure.map_map continuous_orderedEigenvalues.measurable (measurable_goeMatrix n),
        Function.comp_def]
    · simp only [eigenvalues₀_gaussianEnsemble_two_eq_orderedEigenvalues_gueMatrix]
      rw [Nat.cast_ofNat, ← map_orderedEigenvalues_gueMeasure, gueMeasure_def,
        Measure.map_map continuous_orderedEigenvalues.measurable (measurable_gueMatrix n),
        Function.comp_def]
  rw [smul_restrict_setOf_strictAnti_hermiteBetaEnsemble_eq_withDensity,
    hermiteBetaPartition_eq_hermiteBetaSelbergConst β.cast_nonneg] at hlaw
  refine (Measure.map_eq_withDensity_of_map_comp_cast (μ := fun _ ↦ volume) (D := fun k ↦
    {x : Fin k → ℝ | StrictAnti x}.indicator fun x ↦
      ENNReal.ofReal (n ! / hermiteBetaSelbergConst β (β * n / 2) n *
        rexp (-(β * n / 4) * ∑ i, x i ^ 2) *
          ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (β : ℝ))) (Fintype.card_fin n) hlaw).trans ?_
  -- The strictly decreasing chamber fills the decreasing one up to a null set of collisions.
  have hinj : ∀ᵐ x : Fin (Fintype.card (Fin n)) → ℝ, Function.Injective x := by
    simpa only [volume_pi] using ae_injective_pi fun _ ↦ (volume : Measure ℝ)
  refine withDensity_congr_ae ?_
  filter_upwards [hinj] with x hx
  have hiff : x ∈ {x : Fin (Fintype.card (Fin n)) → ℝ | StrictAnti x} ↔
      x ∈ {x : Fin (Fintype.card (Fin n)) → ℝ | Antitone x} :=
    ⟨StrictAnti.antitone, fun h ↦ Antitone.strictAnti_of_injective h hx⟩
  classical
  simp only [indicator_apply, hiff]

/-- **Symmetric statistics of the Gaussian ensembles.** For `β = 1` (GOE) and `β = 2` (GUE), a
statistic of the eigenvalues of `TauCeti.Probability.gaussianEnsemble β n g` that does not depend
on their order has, for independent standard Gaussian coordinates `g`, the law of the same
statistic of the Hermite ensemble with parameter `β`. -/
theorem map_comp_eigenvalues_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        (fun g ↦ F (isHermitian_gaussianEnsemble β n g).eigenvalues) =
      (hermiteBetaEnsemble β n).map F := by
  rcases hβ with rfl | rfl
  · have h : (fun g ↦ F (isHermitian_gaussianEnsemble 1 n g).eigenvalues) =
        (F ∘ orderedEigenvalues) ∘ goeMatrix n := funext fun g ↦ by
      rw [IsHermitian.apply_eigenvalues_eq hFσ,
        eigenvalues₀_gaussianEnsemble_one_eq_orderedEigenvalues_goeMatrix, Function.comp_apply,
        Function.comp_apply]
    rw [h, ← Measure.map_map (hF.comp continuous_orderedEigenvalues.measurable)
      (measurable_goeMatrix n), ← goeMeasure_def, map_comp_orderedEigenvalues_goeMeasure hF hFσ,
      Nat.cast_one]
  · have h : (fun g ↦ F (isHermitian_gaussianEnsemble 2 n g).eigenvalues) =
        (F ∘ orderedEigenvalues) ∘ gueMatrix n := funext fun g ↦ by
      rw [IsHermitian.apply_eigenvalues_eq hFσ,
        eigenvalues₀_gaussianEnsemble_two_eq_orderedEigenvalues_gueMatrix, Function.comp_apply,
        Function.comp_apply]
    rw [h, ← Measure.map_map (hF.comp continuous_orderedEigenvalues.measurable)
      (measurable_gueMatrix n), ← gueMeasure_def, map_comp_orderedEigenvalues_gueMeasure hF hFσ,
      Nat.cast_ofNat]

/-- **Law of the empirical spectral measure of the Gaussian ensembles.** For `β = 1` (GOE) and
`β = 2` (GUE) and independent standard Gaussian coordinates, the empirical spectral measure of
`TauCeti.Probability.gaussianEnsemble β n` has the law of the empirical measure of the Hermite
ensemble with parameter `β`. -/
theorem map_spectralMeasure_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) [NeZero n] :
    (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1).map
        (fun g ↦ (gaussianEnsemble β n g).spectralMeasure (isHermitian_gaussianEnsemble β n g)) =
      (hermiteBetaEnsemble β n).map empiricalMeasureOfFintype := by
  simp_rw [spectralMeasure_def]
  exact map_comp_eigenvalues_gaussianEnsemble hβ measurable_empiricalMeasureOfFintype
    fun σ x ↦ empiricalMeasureOfFintype_comp_equiv σ x

/-- The empirical spectral measure of `TauCeti.Probability.gaussianEnsemble β n g` is a measurable
function of the array `g`. -/
@[fun_prop]
theorem measurable_spectralMeasure_gaussianEnsemble {β : ℕ} [NeZero n] :
    Measurable fun g : Fin n × Fin n → ℝ ↦
      (gaussianEnsemble β n g).spectralMeasure (isHermitian_gaussianEnsemble β n g) :=
  measurable_spectralMeasure.comp
    (measurable_gaussianEnsemble.subtype_mk (h := isHermitian_gaussianEnsemble β n))

/-- The largest eigenvalue of `TauCeti.Probability.gaussianEnsemble β n g` is a measurable function
of the array `g`. -/
@[fun_prop]
theorem measurable_iSup_eigenvalues_gaussianEnsemble {β : ℕ} :
    Measurable fun g : Fin n × Fin n → ℝ ↦
      ⨆ i, (isHermitian_gaussianEnsemble β n g).eigenvalues i :=
  .iSup fun i ↦ (measurable_pi_apply i).comp <| measurable_eigenvalues.comp
    (measurable_gaussianEnsemble.subtype_mk (h := isHermitian_gaussianEnsemble β n))

/-- The ordered eigenvalue `eigenvalues₀ k` of `TauCeti.Probability.gaussianEnsemble β n g` is a
measurable function of the array `g`. -/
@[fun_prop]
theorem measurable_eigenvalues₀_gaussianEnsemble {β : ℕ} (k : Fin (Fintype.card (Fin n))) :
    Measurable fun g : Fin n × Fin n → ℝ ↦ (isHermitian_gaussianEnsemble β n g).eigenvalues₀ k :=
  (measurable_pi_apply k).comp <| measurable_eigenvalues₀.comp
    (measurable_gaussianEnsemble.subtype_mk (h := isHermitian_gaussianEnsemble β n))

section Lipschitz

/-- Every ordered eigenvalue of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function of the
Euclidean coordinates `g`. -/
theorem lipschitzWith_eigenvalues₀_gaussianEnsemble (β n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues₀ k) :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦
    ((isHermitian_gaussianEnsemble β n x.ofLp).abs_eigenvalues₀_sub_le_norm
      (isHermitian_gaussianEnsemble β n y.ofLp) k).trans <|
      l2_opNorm_gaussianEnsemble_sub_le β n x y

/-- The largest eigenvalue `⨆ i, λᵢ` of `gaussianEnsemble β n g` is a `√2 / √n`-Lipschitz function
of the Euclidean coordinates `g`. -/
theorem lipschitzWith_iSup_eigenvalues_gaussianEnsemble (β n : ℕ) :
    LipschitzWith (NNReal.sqrt 2 / NNReal.sqrt n)
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ⨆ i, (isHermitian_gaussianEnsemble β n x.ofLp).eigenvalues i) :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦
    ((isHermitian_gaussianEnsemble β n x.ofLp).abs_iSup_eigenvalues_sub_le_norm
      (isHermitian_gaussianEnsemble β n y.ofLp)).trans <|
      l2_opNorm_gaussianEnsemble_sub_le β n x y

end Lipschitz

/-- **Law of the GOE and GUE spectral measures.** For `β = 1` (GOE) and `β = 2` (GUE), if the array
`G` has independent standard Gaussian coordinates, the empirical spectral measure of
`TauCeti.Probability.gaussianEnsemble β n G` has the law of the empirical measure of the beta gas of
`n` particles with potential `x ^ 2 / 2`. -/
theorem hasLaw_spectralMeasure_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (gaussianEnsemble β n (G ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β n (G ω)))
      ((betaGasMeasure n β fun x ↦ x ^ 2 / 2).map empiricalMeasureOfFintype) P := by
  rw [betaGasMeasure_quadratic_eq_hermite, ← map_spectralMeasure_gaussianEnsemble hβ]
  exact (hasLaw_map measurable_spectralMeasure_gaussianEnsemble.aemeasurable).comp hG

/-- **Law of the GOE and GUE largest eigenvalue.** For `β = 1` (GOE) and `β = 2` (GUE), if the
array `G` has independent standard Gaussian coordinates, the largest eigenvalue of
`TauCeti.Probability.gaussianEnsemble β n G` has the law of the largest particle of the Gaussian
beta gas of `n` particles, with potential `x ^ 2 / 2`. -/
theorem hasLaw_iSup_eigenvalues_gaussianEnsemble {β : ℕ} (hβ : β = 1 ∨ β = 2) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ⨆ i, (isHermitian_gaussianEnsemble β n (G ω)).eigenvalues i)
      ((betaGasMeasure n β fun x ↦ x ^ 2 / 2).map fun y ↦ ⨆ i, y i) P := by
  rw [betaGasMeasure_quadratic_eq_hermite, ← map_comp_eigenvalues_gaussianEnsemble hβ
    (.iSup measurable_pi_apply) fun σ y ↦ σ.iSup_comp (g := y)]
  exact (hasLaw_map measurable_iSup_eigenvalues_gaussianEnsemble.aemeasurable).comp hG

/-! ### Eigenvalue counts of the GUE -/

/-- **The GUE eigenvalue counts are determinantal** (Anderson–Guionnet–Zeitouni, Lemma 3.2.2).
The joint law of the numbers of GUE eigenvalues, counted with multiplicity, in a family of
measurable windows is the count law of the determinantal ensemble of the dilated Hermite
functions `TauCeti.Probability.hermiteEnsembleFunction n k`, `k < n`. -/
theorem map_particleCount_orderedEigenvalues_gueMeasure {κ : Type*} {B : κ → Set ℝ}
    (hB : ∀ j, MeasurableSet (B j)) :
    (gueMeasure n).map (fun H j ↦ particleCount (orderedEigenvalues H) (B j)) =
      determinantalCountLaw volume (fun k : Fin n ↦ hermiteEnsembleFunction n k) B := by
  rw [determinantalCountLaw_def, ← hermiteBetaEnsemble_two_eq_determinantalEnsemble]
  exact map_comp_orderedEigenvalues_gueMeasure (F := fun x j ↦ particleCount x (B j))
    (Measurable.of_eval fun j ↦ measurable_particleCount (hB j))
    fun σ x ↦ funext fun j ↦ particleCount_comp_equiv σ x (B j)

/-- The number of GUE eigenvalues in a measurable window has the law of the number of particles
of the Hermite ensemble at `β = 2` in it. -/
private theorem map_particleCount_orderedEigenvalues_gueMeasure_eq {B : Set ℝ}
    (hB : MeasurableSet B) :
    (gueMeasure n).map (fun H ↦ particleCount (orderedEigenvalues H) B) =
      (hermiteBetaEnsemble 2 n).map fun x ↦ particleCount x B :=
  map_comp_orderedEigenvalues_gueMeasure (measurable_particleCount hB)
    fun σ x ↦ particleCount_comp_equiv σ x B

/-- **Generating function of a GUE eigenvalue count.** For a measurable window `B`, the expectation
of `z ^ N(B)` for the number `N(B)` of GUE eigenvalues in `B` is `det (I + (z - 1) G_B)`, where
`G_B = [∫_B φᵢ φⱼ]` is the matrix of pairwise integrals over `B` of the dilated Hermite functions
`φₖ = TauCeti.Probability.hermiteEnsembleFunction n k`, `k < n`. -/
theorem integral_pow_particleCount_orderedEigenvalues_gueMeasure {B : Set ℝ}
    (hB : MeasurableSet B) (z : ℝ) :
    ∫ H, z ^ particleCount (orderedEigenvalues H) B ∂gueMeasure n =
      det (1 + (z - 1) • Matrix.of fun i j : Fin n ↦
        ∫ x in B, hermiteEnsembleFunction n i x * hermiteEnsembleFunction n j x) := by
  have hF : Measurable fun H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      particleCount (orderedEigenvalues H) B :=
    (measurable_particleCount hB).comp continuous_orderedEigenvalues.measurable
  have hz : Measurable fun k : ℕ ↦ z ^ k := measurable_of_countable _
  rw [← integral_map hF.aemeasurable hz.aestronglyMeasurable,
    map_particleCount_orderedEigenvalues_gueMeasure_eq hB,
    integral_map (measurable_particleCount hB).aemeasurable hz.aestronglyMeasurable,
    integral_pow_particleCount_hermiteBetaEnsemble_two n hB.nullMeasurableSet z]

/-- **Gap probabilities of the GUE.** The probability that no GUE eigenvalue lies in a measurable
window `B` is `det (I - G_B)`, where `G_B = [∫_B φᵢ φⱼ]` is the matrix of pairwise integrals over
`B` of the dilated Hermite functions `φₖ = TauCeti.Probability.hermiteEnsembleFunction n k`,
`k < n`. -/
theorem measureReal_gueMeasure_particleCount_orderedEigenvalues_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) :
    (gueMeasure n).real {H | particleCount (orderedEigenvalues H) B = 0} =
      det (1 - Matrix.of fun i j : Fin n ↦
        ∫ x in B, hermiteEnsembleFunction n i x * hermiteEnsembleFunction n j x) := by
  have hF : Measurable fun H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      particleCount (orderedEigenvalues H) B :=
    (measurable_particleCount hB).comp continuous_orderedEigenvalues.measurable
  have h := congrArg (fun ν : Measure ℕ ↦ ν.real {0})
    (map_particleCount_orderedEigenvalues_gueMeasure_eq (n := n) hB)
  simp only [map_measureReal_apply hF (measurableSet_singleton 0),
    map_measureReal_apply (measurable_particleCount hB) (measurableSet_singleton 0)] at h
  rw [← measureReal_hermiteBetaEnsemble_two_particleCount_eq_zero n hB.nullMeasurableSet]
  exact h

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {n : ℕ}

/-- **Symmetric eigenvalue events of GUE matrices in Gaussian coordinates.** Let `G` have
independent standard Gaussian coordinates, so that `TauCeti.Probability.gaussianEnsemble 2 n G` is
a GUE matrix. For a measurable statistic `F` of the eigenvalues that does not depend on their
order and a measurable set `B`, the probability that `F` of its eigenvalues lies in `B` is the
probability under the GUE measure that `F` of the ordered eigenvalues does. -/
theorem measureReal_comp_eigenvalues_gaussianEnsemble_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) {X : Type*} [MeasurableSpace X]
    {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) {B : Set X}
    (hB : MeasurableSet B) :
    P.real {ω | F (isHermitian_gaussianEnsemble 2 n (G ω)).eigenvalues ∈ B} =
      (gueMeasure n).real {H | F (orderedEigenvalues H) ∈ B} :=
  hG.gueMatrix_gueMeasure.measureReal_comp_eigenvalues_mem _
    (.of_forall fun ω ↦ eigenvalues₀_gaussianEnsemble_two_eq_orderedEigenvalues_gueMatrix (G ω))
    hF hFσ hB

/-- **Symmetric eigenvalue events of GOE matrices.** Let `G` be a random array for which
`TauCeti.Probability.goeMatrix n G` has the GOE law. Only the entries of `G` on and above the
diagonal enter this matrix, and the others are arbitrary; independent standard Gaussian entries on
and above the diagonal suffice (`TauCeti.Probability.hasLaw_goeMatrix_of_upperTriangle`). For a
measurable statistic `F` of the eigenvalues that does not depend on their order and a measurable
set `B`, the probability that `F` of the eigenvalues of `TauCeti.Probability.gaussianEnsemble 1 n G`
lies in `B` is the probability under the GOE measure that `F` of the ordered eigenvalues does. -/
theorem measureReal_comp_eigenvalues_gaussianEnsemble_one_mem_of_goeMatrix {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw (fun ω ↦ goeMatrix n (G ω)) (goeMeasure n) P) {X : Type*} [MeasurableSpace X]
    {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) {B : Set X}
    (hB : MeasurableSet B) :
    P.real {ω | F (isHermitian_gaussianEnsemble 1 n (G ω)).eigenvalues ∈ B} =
      (goeMeasure n).real {H | F (orderedEigenvalues H) ∈ B} :=
  hG.measureReal_comp_eigenvalues_mem _
    (.of_forall fun ω ↦ eigenvalues₀_gaussianEnsemble_one_eq_orderedEigenvalues_goeMatrix (G ω))
    hF hFσ hB

/-- **The distribution function of the largest eigenvalue of the Gaussian ensembles.** For `β = 1`
(GOE) and `β = 2` (GUE), if `G` has independent standard Gaussian coordinates, the largest
eigenvalue of `TauCeti.Probability.gaussianEnsemble β n G`, `n ≠ 0`, is at most `t` with the
probability that all particles of the Hermite ensemble with parameter `β` are at most `t`. -/
theorem measureReal_iSup_eigenvalues_gaussianEnsemble_le [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) {β : ℕ} (hβ : β = 1 ∨ β = 2) (t : ℝ) :
    P.real {ω | ⨆ i, (isHermitian_gaussianEnsemble β n (G ω)).eigenvalues i ≤ t} =
      (hermiteBetaEnsemble β n).real {x | ∀ i, x i ≤ t} := by
  have ht : MeasurableSet {x | x ≤ t} := measurableSet_Iic
  have hS : Measurable fun x : Fin n → ℝ ↦ ⨆ i, x i := .iSup measurable_pi_apply
  have h := (hasLaw_iSup_eigenvalues_gaussianEnsemble hβ hG).measureReal_eq ht
  rw [betaGasMeasure_quadratic_eq_hermite, map_measureReal_apply hS ht] at h
  exact h.trans (congrArg _ (Set.ext fun x ↦ ciSup_le_iff (Finite.bddAbove_range x)))

end ProbabilityTheory.HasLaw
