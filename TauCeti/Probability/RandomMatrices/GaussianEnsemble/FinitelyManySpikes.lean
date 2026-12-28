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
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Hermitian.IsotropicFrame
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.Data.Fin.PrefixCount
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.Distributions.Semicircle.Spike
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent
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

The proof combines the isotropic law for `H_N` in the directions `U`
(`TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`)
with the deterministic theorems on finite-rank perturbations.

## Main results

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

/-! ### Finitely many spikes -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β r : ℕ}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ} {θ : Fin r → ℝ}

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

/-- The ordered eigenvalues converge, the ones beyond the spikes to the edge. -/
private lemma ae_forall_tendsto_eigenvalues₀
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (θ : Fin r → ℝ) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (μ : ℕ → ℝ), (∀ᶠ n in atTop, ∃ h : i < Fintype.card (Fin (n + 1)),
        ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add (isHermitian_mul_mul_conjTranspose
          (U n) (isHermitian_diagonal_ofReal θ))).eigenvalues₀ ⟨i, h⟩ = μ n) →
      (r ≤ i → Tendsto μ atTop (𝓝 2)) ∧
        (Antitone θ → ∀ h : i < r, Tendsto μ atTop (𝓝 (spikeLimit (θ ⟨i, h⟩)))) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul (β := β) hG hU]
    with ω ⟨hedge, hbulk⟩ hiso i μ hμ
  have h {c : ℝ} (hc : 2 ≤ c) (hi : #{k | c < spikeLimit (θ k)} ≤ i)
      (hi' : 2 < c → i < #{k | c ≤ spikeLimit (θ k)}) : Tendsto μ atTop (𝓝 c) :=
    tendsto_eigenvalues₀_of_tendsto_resolvent _ _ hedge hiso
      (fun i x hx h ↦ secular_neg_of_lt_spikeLimit hx h)
      (fun i x hx h ↦ secular_pos_of_spikeLimit_lt hx h) hbulk hc hi hi' hμ
  refine ⟨fun hi ↦ h le_rfl ((card_le_univ _).trans ((Fintype.card_fin r).trans_le hi))
    fun h ↦ (lt_irrefl _ h).elim, fun hθ hi ↦ ?_⟩
  have hanti := monotone_spikeLimit.comp_antitone hθ
  exact h (two_le_spikeLimit _) (not_lt.1 (mt (hanti.lt_card_filter_lt_iff ⟨i, hi⟩).1
    (lt_irrefl _))) fun _ ↦ hanti.lt_card_filter_le ⟨i, hi⟩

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
  filter_upwards [ae_forall_tendsto_eigenvalues₀ (β := β) hG hU θ] with ω h i j hj
  exact (h i _ (hj.mono fun n hn ↦ ⟨hn ▸ (j n).isLt, congrArg _ (Fin.ext hn.symm)⟩)).2 hθ i.isLt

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
  filter_upwards [ae_forall_tendsto_eigenvalues₀ (β := β) hG hU θ] with ω h i j hi hj
  exact (h i _ (hj.mono fun n hn ↦ ⟨hn ▸ (j n).isLt, congrArg _ (Fin.ext hn.symm)⟩)).1 hi

private lemma eventually_forall_sum_norm_sq_col_le_one
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) :
    ∀ᶠ n in atTop, ∀ i, ∑ a, ‖U n a i‖ ^ 2 ≤ 1 := by
  refine hU.mono fun n hn i ↦ ?_
  have h := conjTranspose_mul_self_apply_self (U n) i
  rw [hn, one_apply_eq] at h
  exact ((EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ((U n).col i))).symm.trans
    (Complex.ofReal_injective (by push_cast; exact h.symm))).le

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
    (eventually_forall_sum_norm_sq_col_le_one hU) hedge hiso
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
  filter_upwards [ae_forall_tendsto_eigenvalues₀ (β := β) hG hU θ,
    ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_mul (β := β) hG hU θ]
    with ω hlam hproj i hi hsimple j e hj he he₁ k
  have hB (n : ℕ) : (gaussianEnsemble β (n + 1) (G n ω) +
      U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ).IsHermitian :=
    (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
      (isHermitian_mul_mul_conjTranspose (U n) (isHermitian_diagonal_ofReal θ))
  -- The limits of all ordered eigenvalues.
  let lam (m : ℕ) : ℝ := if h : m < r then spikeLimit (θ ⟨m, h⟩) else 2
  have hlam_coe (k : Fin r) : lam k = spikeLimit (θ k) := dite_eq_left k.isLt
  have hlam' (m : ℕ) : Tendsto (fun n ↦ if h : m < Fintype.card (Fin (n + 1)) then
      (hB n).eigenvalues₀ ⟨m, h⟩ else 0) atTop (𝓝 (lam m)) := by
    have h := hlam m (fun n ↦ if h : m < Fintype.card (Fin (n + 1)) then
      (hB n).eigenvalues₀ ⟨m, h⟩ else 0) ((eventually_ge_atTop m).mono fun n hn ↦
        have hm : m < Fintype.card (Fin (n + 1)) := by rw [Fintype.card_fin]; omega
        ⟨hm, by rw [dite_eq_left hm]⟩)
    by_cases hm : m < r
    · simpa only [lam, hm, ↓reduceDIte] using h.2 hθ hm
    · simpa only [lam, hm, ↓reduceDIte] using h.1 (not_lt.1 hm)
  have hinj (m : ℕ) (hm : lam m = lam i) : m = i := by
    rw [hlam_coe i] at hm
    by_cases hmr : m < r
    · exact congrArg Fin.val (hsimple ⟨m, hmr⟩
        ((spikeLimit_eq_iff hi).1 ((dite_eq_left hmr).symm.trans hm)))
    · exact absurd ((dite_eq_right hmr).symm.trans hm) (two_lt_spikeLimit_iff.2 hi).ne
  obtain ⟨O, hO, hOc, hOb, hOθ, hP⟩ := exists_mem_nhds_eventually_cfc_indicator_eq_vecMulVec hB
    hlam' (fun m hm ↦ (dite_eq_right hm.not_gt).le) (hlam_coe i ▸ two_lt_spikeLimit_iff.2 hi) hinj
    (hj.mp (he.mono fun n hn hjn ↦ ⟨hjn ▸ (j n).isLt,
      by rwa [show j n = ⟨i, _⟩ from Fin.ext hjn] at hn⟩)) he₁
  have h := (RCLike.continuous_re.tendsto _).comp (((hproj (θ i) hi O
    (by simpa only [hlam_coe, spikeLimit, hi, ↓reduceIte] using hO) hOc hOb fun k hk hkO ↦
      congrArg θ (Fin.ext (hOθ k (by simpa only [hlam_coe, spikeLimit, hk, ↓reduceIte] using hkO)))
        ).apply_nhds k).apply_nhds k)
  refine (h.congr' (hP.mono fun n hn ↦ ?_)).trans_eq ?_
  · rw [Function.comp_apply, hn, conjTranspose_mul_mul_apply, dotProduct_mulVec, vecMul_vecMulVec,
      smul_dotProduct, smul_eq_mul, star_dotProduct (e n), RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  · rcases eq_or_ne k i with rfl | hki
    · simp only [diagonal_apply_eq, ↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re]
    · simp [hki, mt (hsimple k) hki]

end TauCeti.Probability
