/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Hermitian.IsotropicFrame
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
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

## Main results in the namespace `TauCeti.Probability`

* `ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`: the almost-sure limits of the `r`
  largest eigenvalues, with the version `_of_le` for the next ones and arbitrary deterministic `U`.
* `ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_add_mul_diagonal_mul_mul`: the
  almost-sure limits of the spectral projectors at the outliers.
* `ae_tendsto_norm_star_col_dotProduct_sq_gaussianEnsemble_add_mul_diagonal_mul`: the almost-sure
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
  · exact iff_of_true ((by norm_num : (2 : ℝ) = 1 + 1⁻¹).trans_lt
      (strictMonoOn_add_inv (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h)) h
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
    hsc.card_lt_eigenvalues₀_atTop_of_spectralMeasure ?_ ?_ hx⟩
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
  exact tendsto_eigenvalues₀_of_tendsto_resolvent_of_antitone _ _ hedge hiso
    (fun _ _ ↦ secular_neg_of_lt_spikeLimit) (fun _ _ ↦ secular_pos_of_spikeLimit_lt)
    (monotone_spikeLimit.comp_antitone hθ) (two_le_spikeLimit _) (fun _ ↦ hbulk)
    (hj.mono fun n hn ↦ ⟨hn ▸ (j n).isLt, congrArg _ (Fin.ext hn.symm)⟩)

/-- **The eigenvalues beyond the spikes.** Let each array `G n` have independent standard Gaussian
coordinates, with any coupling across `n`. For arbitrary deterministic matrices `U n` with `r`
columns and arbitrary real `θ₀, …, θ_{r - 1}`, almost surely the `i`-th largest eigenvalue of
`H_N + U diag(θ) Uᴴ` tends to the edge `2` for every fixed `i ≥ r`. -/
theorem ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul_of_le
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ) (θ : Fin r → ℝ) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (j : ∀ n : ℕ, Fin (Fintype.card (Fin (n + 1)))), r ≤ i →
      (∀ᶠ n in atTop, (j n : ℕ) = i) → Tendsto (fun n ↦
        ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add (isHermitian_mul_mul_conjTranspose
          (U n) (isHermitian_diagonal_ofReal θ))).eigenvalues₀ (j n)) atTop (𝓝 2) := by
  filter_upwards [ae_edge_and_bulk_gaussianEnsemble (β := β) hG] with ω ⟨hedge, hbulk⟩ i j hi hj
  refine tendsto_eigenvalues₀_of_rank_sub_le _ _ (hj.mono fun n hn ↦ ⟨hn ▸ (j n).isLt,
    congrArg _ (Fin.ext hn.symm)⟩) hedge hbulk (.of_forall fun n ↦ ?_)
  rw [add_sub_cancel_left]
  exact (rank_mul_le_left _ _).trans
    ((rank_le_card_width _).trans ((Fintype.card_fin r).trans_le hi))

private lemma eventually_forall_sum_norm_sq_col_le_one (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) :
    ∀ᶠ n in atTop, ∀ i, ∑ a, ‖U n a i‖ ^ 2 ≤ 1 := by
  refine hU.mono fun n hn i ↦ ?_
  have h := conjTranspose_mul_self_apply_self (U n) i
  rw [hn, one_apply_eq, ← RCLike.ofReal_pow, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h
  simpa only [EuclideanSpace.norm_sq_eq, col_apply] using h.ge

/-- **The spectral projectors of the GOE and GUE with finitely many spikes** (Benaych-Georges–
Nadakuditi, Theorem 2.2). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`, for arbitrary
real `θ₀, …, θ_{r - 1}`, the following holds almost surely. Let `t > 1` and let `O` be a compact
neighbourhood of the outlier `t + t⁻¹` above the edge `2` that contains the outlier of no other
spike. Then the compression by `U` of the spectral projector of `H_N + U diag(θ) Uᴴ` on `O` tends to
`1 - 1 / t ^ 2` times the projector on the coordinates `i` with `θᵢ = t`. -/
theorem ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_add_mul_diagonal_mul_mul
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
  have ht2 : 2 < t + t⁻¹ := hlim ▸ two_lt_spikeLimit_iff.2 ht
  have hOρ (i : Fin r) (hi : spikeLimit (θ i) ∈ O) : spikeLimit (θ i) = t + t⁻¹ := by
    have hθi : 1 < θ i := two_lt_spikeLimit_iff.1 (hOb _ hi)
    rw [hOθ i hθi (by simpa only [spikeLimit, hθi, ↓reduceIte] using hi), hlim]
  have hderiv : (t ^ 2 * deriv (resolventTransform (semicircleReal 0 1)) (t + t⁻¹))⁻¹ =
      1 - 1 / t ^ 2 := by
    simpa using inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (a := 0) (v := 1)
      (θ := t) (by simpa [abs_of_pos (one_pos.trans ht)] using ht)
  have h := tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) (C := 1)
    (eventually_forall_sum_norm_sq_col_le_one hU) hedge hiso
    (fun _ _ ↦ secular_neg_of_lt_spikeLimit) (fun _ _ ↦ secular_pos_of_spikeLimit_lt)
    (hasDerivAt_resolventTransform_semicircleReal_of_lt (a := 0) (v := 1)
      (by simpa using ht2)).differentiableAt.hasDerivAt hO hOc hOb hOρ (f := 1) continuousAt_const
  refine h.trans_eq (congrArg (fun d ↦ 𝓝 (diagonal d)) (funext fun i ↦ ?_))
  by_cases hi : θ i = t
  · rw [ite_eq_left hi, ite_eq_left (by rw [hi, hlim]), hi, Pi.one_apply, one_div, hderiv]
    norm_num
  · rw [ite_eq_right hi, ite_eq_right fun h' ↦ hi ((spikeLimit_eq_iff ht).1 (h'.trans hlim.symm))]

/-- **The eigenvectors of the GOE and GUE with finitely many spikes** (Benaych-Georges–Nadakuditi,
Theorem 2.2). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul`, the following
holds almost surely. Let `θᵢ > 1` be a spike different from all the others. For every choice of unit
eigenvectors `e n` of `H_N + U diag(θ) Uᴴ` for its `i`-th largest eigenvalue, the squared overlap
of `e n` with the column `k` of `U` tends to `1 - 1 / θᵢ ^ 2` if `k = i` and to `0` if `k ≠ i`. -/
theorem ae_tendsto_norm_star_col_dotProduct_sq_gaussianEnsemble_add_mul_diagonal_mul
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
  filter_upwards [ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul (β := β) hG hU hθ,
    ae_tendsto_eigenvalues₀_gaussianEnsemble_add_mul_diagonal_mul_of_le (β := β) hG U θ,
    ae_tendsto_conjTranspose_mul_cfc_indicator_gaussianEnsemble_add_mul_diagonal_mul_mul (β := β) hG
      hU θ] with ω hlam hedge hproj i hi hsimple j e hj he he₁ k
  have hB (n : ℕ) : (gaussianEnsemble β (n + 1) (G n ω) +
      U n * diagonal (fun i ↦ (θ i : ℂ)) * (U n)ᴴ).IsHermitian :=
    (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).add
      (isHermitian_mul_mul_conjTranspose (U n) (isHermitian_diagonal_ofReal θ))
  -- The limits of all ordered eigenvalues.
  let lam (m : ℕ) : ℝ := if h : m < r then spikeLimit (θ ⟨m, h⟩) else 2
  have hlam_coe (k : Fin r) : lam k = spikeLimit (θ k) := dite_eq_left k.isLt
  have hlam' (m : ℕ) : Tendsto (fun n ↦ if h : m < Fintype.card (Fin (n + 1)) then
      (hB n).eigenvalues₀ ⟨m, h⟩ else 0) atTop (𝓝 (lam m)) := by
    let j' (n : ℕ) : Fin (Fintype.card (Fin (n + 1))) := ⟨min m n, by rw [Fintype.card_fin]; omega⟩
    have hj' : ∀ᶠ n in atTop, (j' n : ℕ) = m := (eventually_ge_atTop m).mono fun n ↦ min_eq_left
    refine Tendsto.congr' (f₁ := fun n ↦ (hB n).eigenvalues₀ (j' n)) ?_ ?_
    · filter_upwards [hj'] with n hn
      rw [dite_eq_left (hn ▸ (j' n).isLt)]
      exact congrArg _ (Fin.ext hn)
    by_cases hm : m < r
    · simpa only [lam, hm, ↓reduceDIte] using hlam ⟨m, hm⟩ j' hj'
    · simpa only [lam, hm, ↓reduceDIte] using hedge m j' (not_lt.1 hm) hj'
  have hinj (m : ℕ) (hm : lam m = lam i) : m = i := by
    rw [hlam_coe i] at hm
    by_cases hmr : m < r
    · exact congrArg Fin.val (hsimple ⟨m, hmr⟩
        ((spikeLimit_eq_iff hi).1 ((dite_eq_left hmr).symm.trans hm)))
    · exact absurd ((dite_eq_right hmr).symm.trans hm) (two_lt_spikeLimit_iff.2 hi).ne
  obtain ⟨O, hO, hOc, hOb, hOθ, hP⟩ := exists_mem_nhds_eventually_cfc_indicator_eq_vecMulVec hB
    hlam' (fun m hm ↦ (dite_eq_right hm.not_gt).le) (hlam_coe i ▸ two_lt_spikeLimit_iff.2 hi) hinj
  replace hP := hP e (hj.mp (he.mono fun n hn hjn ↦ ⟨hjn ▸ (j n).isLt,
    by rwa [show j n = ⟨i, _⟩ from Fin.ext hjn] at hn⟩)) he₁
  have h := (RCLike.continuous_re.tendsto _).comp (((hproj (θ i) hi O
    (by simpa only [hlam_coe, spikeLimit, hi, ↓reduceIte] using hO) hOc hOb fun k hk hkO ↦
      congrArg θ (Fin.ext (hOθ k (by simpa only [hlam_coe, spikeLimit, hk, ↓reduceIte] using hkO)))
        ).apply_nhds k).apply_nhds k)
  have hquad (n : ℕ) : star ((U n).col k) ⬝ᵥ vecMulVec (e n) (star (e n)) *ᵥ (U n).col k =
      ((‖star ((U n).col k) ⬝ᵥ e n‖ ^ 2 : ℝ) : ℂ) := by
    simp [vecMulVec_mulVec, star_dotProduct (e n), Complex.conj_mul']
  refine (h.congr' (hP.mono fun n hn ↦ ?_)).trans_eq ?_
  · rw [Function.comp_apply, hn, conjTranspose_mul_mul_apply, hquad, RCLike.re_to_complex,
      Complex.ofReal_re]
  · rcases eq_or_ne k i with rfl | hki
    · simp only [diagonal_apply_eq, ↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re]
    · simp [hki, mt (hsimple k) hki]

end TauCeti.Probability
