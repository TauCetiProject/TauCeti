/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Matrix.Polarization
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvectors
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.Distributions.Semicircle.Spike
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle
import TauCeti.Topology.Order.Lattice

/-!
# GOE and GUE with finitely many spikes

Let `H_N` be a GOE or GUE matrix, let `U` have `r` deterministic columns which are orthonormal for
all large `N`, and let `θ₀ ≥ ⋯ ≥ θ_{r - 1}` be real numbers. This file describes the largest
eigenvalues of the deformed matrix `H_N + U diag(θ) Uᴴ` and their eigenvectors as `N → ∞`. A spike
`θᵢ > 1` creates the outlier `θᵢ + θᵢ⁻¹` above the edge `2` of the semicircle law; any other spike
sends the `i`-th largest eigenvalue to the edge. The compression by `U` of the spectral projector at
the outlier of `θᵢ` tends to `1 - 1 / θᵢ ^ 2` times the projector on the coordinates of the spikes
equal to `θᵢ`.

The proof combines the isotropic law for `H_N` in the directions `U` with the deterministic theorems
on finite-rank perturbations.

## Main results

* `TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`:
  the isotropic law compressed by `U`, at every real point above the edge.
* `TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`: the
  almost-sure limits of the `r` largest eigenvalues, with the version `_of_le` for the next ones.
* `TauCeti.Probability.ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_mul`: the
  almost-sure limits of the spectral projectors at the outliers.
* `TauCeti.Probability.ae_tendsto_norm_star_col_dotProduct_sq_gaussianEnsemble`: the almost-sure
  limits of the squared overlaps of the eigenvectors of a simple spike.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace TauCeti.Probability

/-! ### The outlier locations -/

/-- The limit of the eigenvalue created by an additive spike `θ`. -/
private abbrev spikeLimit (θ : ℝ) : ℝ := if 1 < θ then θ + θ⁻¹ else 2

private lemma two_lt_spikeLimit_iff {θ : ℝ} : 2 < spikeLimit θ ↔ 1 < θ := by
  unfold spikeLimit
  split_ifs with h
  · refine iff_of_true ?_ h
    have := strictMonoOn_add_inv (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
    norm_num at this
    exact this
  · exact iff_of_false (lt_irrefl _) h

private lemma two_le_spikeLimit (θ : ℝ) : 2 ≤ spikeLimit θ := by
  by_cases h : 1 < θ
  · exact (two_lt_spikeLimit_iff.2 h).le
  · exact (ite_eq_right h).ge

private lemma monotone_spikeLimit : Monotone spikeLimit := by
  intro θ θ' h
  by_cases hθ : 1 < θ
  · have hθ' := hθ.trans_le h
    simpa only [spikeLimit, hθ, hθ', ↓reduceIte] using
      strictMonoOn_add_inv.monotoneOn (Set.mem_Ici.2 hθ.le) (Set.mem_Ici.2 hθ'.le) h
  · exact (ite_eq_right hθ).trans_le (two_le_spikeLimit θ')

private lemma spikeLimit_eq_iff {θ θ' : ℝ} (hθ' : 1 < θ') :
    spikeLimit θ = spikeLimit θ' ↔ θ = θ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hθ : 1 < θ := two_lt_spikeLimit_iff.1 (h ▸ two_lt_spikeLimit_iff.2 hθ')
  simp only [spikeLimit, hθ, hθ', ↓reduceIte] at h
  exact strictMonoOn_add_inv.injOn (Set.mem_Ici.2 hθ.le) (Set.mem_Ici.2 hθ'.le) h

private lemma secular_neg_of_lt_spikeLimit {θ x : ℝ} (hx : 2 < x) (h : x < spikeLimit θ) :
    1 + θ * resolventTransform (semicircleReal 0 1) x < 0 := by
  have hθ : 1 < θ := two_lt_spikeLimit_iff.1 (hx.trans h)
  simp only [spikeLimit, hθ, ↓reduceIte] at h
  exact (one_add_mul_resolventTransform_semicircleReal_neg_iff (by simpa using hx)).2
    ⟨by simpa using hθ, by simpa using h⟩

private lemma secular_pos_of_spikeLimit_lt {θ x : ℝ} (hx : 2 < x) (h : spikeLimit θ < x) :
    0 < 1 + θ * resolventTransform (semicircleReal 0 1) x := by
  refine (one_add_mul_resolventTransform_semicircleReal_pos_iff (by simpa using hx)).2 ?_
  by_cases hθ : 1 < θ
  · simp only [spikeLimit, hθ, ↓reduceIte] at h
    exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using hθ)

/-- The derivative of the semicircle transform at an outlier location. -/
private lemma hasDerivAt_resolventTransform_add_inv {θ : ℝ} (hθ : 1 < θ) :
    HasDerivAt (resolventTransform (semicircleReal 0 1) : ℝ → ℝ)
      (deriv (resolventTransform (semicircleReal 0 1)) (θ + θ⁻¹)) (θ + θ⁻¹) := by
  have h : 2 < θ + θ⁻¹ := by
    simpa only [spikeLimit, hθ, ↓reduceIte] using two_lt_spikeLimit_iff.2 hθ
  have hnot : θ + θ⁻¹ ∉ (semicircleReal 0 1).support :=
    notMem_support_semicircleReal_of_lt (by simpa using h)
  exact (hasDerivAt_resolventTransform (θ + θ⁻¹)
    (by simpa using hnot)).differentiableAt.hasDerivAt

private lemma inv_sq_mul_deriv_resolventTransform_add_inv {θ : ℝ} (hθ : 1 < θ) :
    (θ ^ 2 * deriv (resolventTransform (semicircleReal 0 1)) (θ + θ⁻¹))⁻¹ = 1 - 1 / θ ^ 2 := by
  simpa using inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (a := 0) (v := 1)
    (θ := θ) (by simpa [abs_of_pos (one_pos.trans hθ)] using hθ)

/-! ### The isotropic law in finitely many deterministic directions -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β r : ℕ}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ} {θ : Fin r → ℝ}

/-- The resolvent quadratic form in the direction `U a`, for `U` with eventually orthonormal
columns. -/
private lemma ae_forall_tendsto_quadraticForm_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (a : Fin r → ℂ) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 2 < x → Tendsto (fun n ↦
      star a ⬝ᵥ ((U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ * U n) *ᵥ a) atTop
        (𝓝 (((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ) * (star a ⬝ᵥ a))) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set t : ℝ := ∑ i, ‖a i‖ ^ 2
  have hta : star a ⬝ᵥ a = (t : ℂ) := by
    simp only [t, dotProduct, Complex.ofReal_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      Complex.ofReal_pow, Complex.coe_algebraMap]
  have ht : 0 < t := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i, mem_univ i, by
      have := norm_pos_iff.2 hi
      positivity⟩
  -- Normalize the direction, and use any unit vector while the columns are not orthonormal.
  let u (n : ℕ) : Fin (n + 1) → ℂ :=
    if (U n)ᴴ * U n = 1 then (((√t)⁻¹ : ℝ) : ℂ) • (U n *ᵥ a) else Pi.single 0 1
  have htt : (((√t)⁻¹ : ℝ) : ℂ) * (((√t)⁻¹ : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le]
  have hform {n : ℕ} (hn : (U n)ᴴ * U n = 1) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      star (u n) ⬝ᵥ M *ᵥ u n = ((t⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ ((U n)ᴴ * M * U n) *ᵥ a) := by
    simp only [u, hn, ↓reduceIte, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, htt,
      star_dotProduct_conjTranspose_mul_mul_mulVec]
  have hu (n : ℕ) : ∑ i, ‖u n i‖ ^ 2 = 1 := by
    by_cases hn : (U n)ᴴ * U n = 1
    swap
    · simp [u, hn, Pi.single_apply, apply_ite]
    have h := hform hn 1
    rw [one_mulVec, Matrix.mul_one, hn, one_mulVec, hta, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne'] at h
    rw [← Complex.ofReal_inj, ← h]
    simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      Complex.ofReal_pow, Complex.coe_algebraMap]
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso x hx
  have h := (tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) hu h2 (fun z hz ↦ hiso z hz.ne') x
      hx).const_mul (t : ℂ)
  rw [hta, mul_comm]
  refine h.congr' (hU.mono fun n hn ↦ ?_)
  rw [hform hn, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
    one_mul]

/-- **The isotropic semicircle law in finitely many directions.** Let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `U n` be
deterministic matrices whose `r` columns are orthonormal for all large `n`. Then almost surely, at
every real `x` above the edge `2`, the compressions `Uᴴ (H_N - x)⁻¹ U` of the resolvents of
`H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, tend to `m(x) • 1`, where `m` is the resolvent
transform of the standard semicircle law. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 2 < x → Tendsto (fun n ↦
      (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ * U n) atTop
        (𝓝 (((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ) • 1)) := by
  have hdir := ae_all_iff.2 fun i : Fin r ↦ ae_all_iff.2 fun j : Fin r ↦
    (ae_ball_iff (Set.toFinite ({0, 1, Complex.I} : Set ℂ)).countable).2 fun c _ ↦
      ae_forall_tendsto_quadraticForm_gaussianEnsemble (β := β) hG hU
        (Pi.single i 1 + c • Pi.single j 1)
  filter_upwards [hdir] with ω hω x hx
  refine tendsto_of_forall_tendsto_star_dotProduct_mulVec fun i j c hc ↦ ?_
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact hω i j c hc x hx

/-! ### Finitely many spikes -/

/-- The bounds for the spectrum of the unperturbed matrices used below. -/
private lemma ae_edge_and_bulk_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, (∀ x : ℝ, 2 < x → ∀ᶠ n in atTop, ∀ j,
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j < x) ∧
      ∀ x : ℝ, x < 2 → Tendsto (fun n ↦ #{j | x <
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues₀ j}) atTop atTop := by
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw (β := β) hG] with ω h2 hsc
  refine ⟨fun x hx ↦ eventually_forall_lt_of_tendsto_ciSup h2 hx, fun x hx ↦
    tendsto_card_lt_eigenvalues₀_atTop_of_tendsto_spectralMeasure hsc ?_ ?_ hx⟩
  · rw [Measure.coe_toProbabilityMeasure, support_semicircleReal]
    simp
  · simpa only [Fintype.card_fin] using tendsto_add_atTop_nat 1

/-- **The largest eigenvalues of the GOE and GUE with finitely many spikes** (Benaych-Georges–
Nadakuditi, Theorem 2.1). Let each array `G n` have independent standard Gaussian coordinates, with
any coupling across `n`, let `U n` be deterministic matrices whose `r` columns are orthonormal for
all large `n`, and let `θ₀ ≥ ⋯ ≥ θ_{r - 1}` be real numbers. Then almost surely, for every `i < r`,
the `i`-th largest eigenvalue of `H_N + U diag(θ) Uᴴ`, `H_N = gaussianEnsemble β N (G n)`,
`N = n + 1`, tends to `θᵢ + θᵢ⁻¹` if `θᵢ > 1` and to the edge `2` if `θᵢ ≤ 1`. Eigenvalues are
counted from `i = 0` and with multiplicity, and the spikes may be repeated or negative. -/
theorem ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (hθ : Antitone θ) :
    ∀ᵐ ω ∂P, ∀ (i : Fin r) (j : ∀ n : ℕ, Fin (Fintype.card (Fin (n + 1)))),
      (∀ᶠ n in atTop, (j n : ℕ) = i) → Tendsto (fun n ↦
        ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add (isHermitian_mul_mul_conjTranspose
          (U n) (isHermitian_diagonal_ofReal θ))).eigenvalues₀ (j n)) atTop
        (𝓝 (if 1 < θ i then θ i + (θ i)⁻¹ else 2)) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU]
    with ω ⟨hedge, hbulk⟩ hiso i j hj
  exact (tendsto_eigenvalues₀_max_of_tendsto_resolvent _ _ hedge hiso
    (fun i x hx h ↦ secular_neg_of_lt_spikeLimit hx h)
    (fun i x hx h ↦ secular_pos_of_spikeLimit_lt hx h) hbulk
    (monotone_spikeLimit.comp_antitone hθ) i (hj.mono fun n hn ↦
      ⟨hn ▸ (j n).isLt, congrArg _ (Fin.ext hn.symm)⟩)).trans_eq
      (congrArg 𝓝 (max_eq_left (two_le_spikeLimit (θ i))))

/-- **The eigenvalues beyond the spikes.** Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`, for arbitrary
real `θ₀, …, θ_{r - 1}`, almost surely the `i`-th largest eigenvalue of `H_N + U diag(θ) Uᴴ` tends
to the edge `2` for every fixed `i ≥ r`. -/
theorem ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul_of_le
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (θ : Fin r → ℝ) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (j : ∀ n : ℕ, Fin (Fintype.card (Fin (n + 1)))), r ≤ i →
      (∀ᶠ n in atTop, (j n : ℕ) = i) → Tendsto (fun n ↦
        ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add (isHermitian_mul_mul_conjTranspose
          (U n) (isHermitian_diagonal_ofReal θ))).eigenvalues₀ (j n)) atTop (𝓝 2) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU]
    with ω ⟨hedge, hbulk⟩ hiso i j hi hj
  exact tendsto_eigenvalues₀_edge_of_tendsto_resolvent _ _ hedge hiso
    (fun i x hx h ↦ secular_neg_of_lt_spikeLimit hx h)
    (fun i x hx h ↦ secular_pos_of_spikeLimit_lt hx h) hbulk
    ((card_le_univ _).trans ((Fintype.card_fin r).trans_le hi)) (hj.mono fun n hn ↦
      ⟨hn ▸ (j n).isLt, congrArg _ (Fin.ext hn.symm)⟩)

private lemma sum_norm_sq_col_eq_one {n : ℕ} {V : Matrix (Fin n) (Fin r) ℂ} (hV : Vᴴ * V = 1)
    (i : Fin r) : ∑ a, ‖V a i‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hV i) i
  rw [Matrix.mul_apply, one_apply_eq] at h
  rw [← Complex.ofReal_inj, Complex.ofReal_one, ← h]
  simp only [conjTranspose_apply, Complex.ofReal_sum, RCLike.star_def, RCLike.conj_mul,
    Complex.ofReal_pow, Complex.coe_algebraMap]

/-- **The spectral projectors of the GOE and GUE with finitely many spikes** (Benaych-Georges–
Nadakuditi, Theorem 2.2). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`, for arbitrary
real `θ₀, …, θ_{r - 1}`, the following holds almost surely. Let `t > 1` and let `O` be a compact
neighbourhood of the outlier `t + t⁻¹` above the edge `2` that contains the outlier of no other
spike. Then the compression by `U` of the spectral projector of `H_N + U diag(θ) Uᴴ` on `O` tends to
`1 - 1 / t ^ 2` times the projector on the coordinates `i` with `θᵢ = t`. -/
theorem ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_mul
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (θ : Fin r → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 1 < t → ∀ O ∈ 𝓝 (t + t⁻¹), IsCompact O → (∀ x ∈ O, 2 < x) →
      (∀ i, 1 < θ i → θ i + (θ i)⁻¹ ∈ O → θ i = t) → Tendsto (fun n ↦ (U n)ᴴ *
        cfc (O.indicator 1) (gaussianEnsemble β (n + 1) (G n ω) +
          U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ) * U n) atTop
        (𝓝 (diagonal fun i ↦ if θ i = t then ((1 - 1 / t ^ 2 : ℝ) : ℂ) else 0)) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU]
    with ω ⟨hedge, _⟩ hiso t ht O hO hOc hOb hOθ
  have hlim : spikeLimit t = t + t⁻¹ := ite_eq_left ht
  have hOρ (i : Fin r) (hi : spikeLimit (θ i) ∈ O) : spikeLimit (θ i) = t + t⁻¹ := by
    have hθi : 1 < θ i := two_lt_spikeLimit_iff.1 (hOb _ hi)
    rw [hOθ i hθi (by simpa only [spikeLimit, hθi, ↓reduceIte] using hi), hlim]
  have h := tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) (C := 1)
    (hU.mono fun n hn i ↦ (sum_norm_sq_col_eq_one hn i).le) hedge hiso
    (fun i x hx h ↦ secular_neg_of_lt_spikeLimit hx h)
    (fun i x hx h ↦ secular_pos_of_spikeLimit_lt hx h) (hasDerivAt_resolventTransform_add_inv ht)
    hO hOc hOb hOρ (f := 1) continuousAt_const
  refine h.trans_eq (congrArg (fun d ↦ 𝓝 (diagonal d)) (funext fun i ↦ ?_))
  by_cases hi : θ i = t
  · rw [ite_eq_left hi, ite_eq_left (by rw [hi, hlim]), hi, Pi.one_apply, one_div,
      inv_sq_mul_deriv_resolventTransform_add_inv ht]
    norm_num
  · rw [ite_eq_right hi, ite_eq_right fun h' ↦ hi ((spikeLimit_eq_iff ht).1 (h'.trans hlim.symm))]

/-- **The eigenvectors of the GOE and GUE with finitely many spikes** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`, the following
holds almost surely. Let `θᵢ > 1` be a spike different from all the others. For every choice of unit
eigenvectors `e n` of `H_N + U diag(θ) Uᴴ` for its `i`-th largest eigenvalue, the squared overlap
of `e n` with the column `k` of `U` tends to `1 - 1 / θᵢ ^ 2` if `k = i` and to `0` if `k ≠ i`. -/
theorem ae_tendsto_norm_star_col_dotProduct_sq_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (hθ : Antitone θ) :
    ∀ᵐ ω ∂P, ∀ i : Fin r, 1 < θ i → (∀ k, θ k = θ i → k = i) →
      ∀ (j : ∀ n : ℕ, Fin (Fintype.card (Fin (n + 1)))) (e : ∀ n : ℕ, Fin (n + 1) → ℂ),
        (∀ᶠ n in atTop, (j n : ℕ) = i) →
        (∀ᶠ n in atTop, (gaussianEnsemble β (n + 1) (G n ω) +
            U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ) *ᵥ e n =
          ((((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
            (isHermitian_mul_mul_conjTranspose (U n)
              (isHermitian_diagonal_ofReal θ))).eigenvalues₀ (j n) : ℝ) : ℂ) • e n) →
        (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
        ∀ k, Tendsto (fun n ↦ ‖star ((U n).col k) ⬝ᵥ e n‖ ^ 2) atTop
          (𝓝 (if k = i then 1 - 1 / θ i ^ 2 else 0)) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU,
    ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul (β := β) hG hU hθ]
    with ω ⟨hedge, _⟩ hiso hlam i hi hsimple j e hj he he₁ k
  have hlim : spikeLimit (θ i) = θ i + (θ i)⁻¹ := ite_eq_left hi
  rw [← inv_sq_mul_deriv_resolventTransform_add_inv hi]
  exact tendsto_norm_star_col_dotProduct_sq_of_tendsto_resolvent (ρ := fun i ↦ spikeLimit (θ i))
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) (C := 1)
    (hU.mono fun n hn i ↦ (sum_norm_sq_col_eq_one hn i).le) hedge hiso
    (fun i x hx h ↦ secular_neg_of_lt_spikeLimit hx h)
    (fun i x hx h ↦ secular_pos_of_spikeLimit_lt hx h) (two_lt_spikeLimit_iff.2 hi)
    (fun k hk ↦ hsimple k ((spikeLimit_eq_iff hi).1 hk))
    (by simpa only [hlim] using hasDerivAt_resolventTransform_add_inv hi) (hlam i j hj) he he₁ k

end TauCeti.Probability
