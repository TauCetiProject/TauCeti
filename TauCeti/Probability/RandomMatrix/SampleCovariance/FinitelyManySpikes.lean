/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SampleCovariance.Companion
import TauCeti.Analysis.Matrix.SampleCovariance.Spike
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Probability.Distributions.MarchenkoPastur.Spike
import TauCeti.Probability.RandomMatrix.SampleCovariance.Companion
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
import TauCeti.Topology.Order.Lattice

/-!
# Sample covariance matrices with finitely many spikes

Let `Xₙ` be the top-left `p(n) × n` corner of an array of independent real or complex entries with a
common sub-Gaussian law of unit second absolute moment, where `p(n) / n → y > 0`, and let `T` be
diagonal with entries `τ₀ ≥ ⋯ ≥ τ_{r - 1}` and `τᵢ = 1` for `i ≥ r`. This file describes the largest
eigenvalues of the sample covariance `Sₙ = T^{1/2} Xₙ Xₙᴴ T^{1/2} / n` and their eigenvectors. A
spike `τⱼ > 1 + √y` creates the outlier `τⱼ (1 + y / (τⱼ - 1))` above the edge `(1 + √y)²` of the
Marchenko–Pastur law `MP_y`; any other spike sends the `j`-th largest eigenvalue to the edge. The
spectral projector at an outlier, compressed to finitely many coordinates, tends to a multiple of
the projector on the coordinates of the spikes that create it. This covers repeated spikes; the
overlaps of individual eigenvectors are computed for simple spikes only.

## Proof

The companion `Xₙᴴ T Xₙ / n` has the same nonzero eigenvalues as `Sₙ`. It is a perturbation
`A + U Θ Uᴴ` of the companion `A` of the rows `r, r + 1, …`, where the columns of `U` come from the
rows `0, …, r - 1` and `Θ` holds the spikes. The isotropic law for `A` in the directions `U` reduces
the claims to the deterministic theorems on finite-rank perturbations, and a spectral projector of
`Sₙ` is recovered from the functional calculus of its companion.

## Main results

* `TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul`: the almost-sure
  limits of the ordered eigenvalues.
* `TauCeti.Probability.ae_tendsto_cfc_indicator_sampleCovariance_diagonal_mul_apply`: the
  almost-sure limits of the entries of the spectral projectors at the outliers.
* `TauCeti.Probability.ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_mul`: the almost-sure
  limits of the squared overlaps of the eigenvectors of a simple spike.

## References

* J. Baik, J. W. Silverstein, *Eigenvalues of large sample covariance matrices of spiked
  population models*, J. Multivariate Anal. 97 (2006), 1382–1408.
* D. Paul, *Asymptotics of sample eigenstructure for a large dimensional spiked covariance model*,
  Statistica Sinica 17 (2007), 1617–1642.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace TauCeti.Probability

variable {y : ℝ≥0} {τ : ℕ → ℝ} {r : ℕ}

/-! ### The limits of the sample eigenvalues -/

/-- The limit of the sample eigenvalue of a population spike `ℓ`. -/
private abbrev spikeLimit (y : ℝ≥0) (ℓ : ℝ) : ℝ :=
  if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2

private lemma edge_le_spikeLimit (y : ℝ≥0) (ℓ : ℝ) : (1 + √(y : ℝ)) ^ 2 ≤ spikeLimit y ℓ := by
  unfold spikeLimit
  split_ifs with h
  · exact (one_add_sqrt_sq_lt_mul_one_add_div_sub_one h).le
  · exact le_rfl

private lemma edge_lt_spikeLimit_iff {ℓ : ℝ} :
    (1 + √(y : ℝ)) ^ 2 < spikeLimit y ℓ ↔ 1 + √(y : ℝ) < ℓ := by
  unfold spikeLimit
  split_ifs with h
  · exact iff_of_true (one_add_sqrt_sq_lt_mul_one_add_div_sub_one h) h
  · exact iff_of_false (lt_irrefl _) h

private lemma monotone_spikeLimit (y : ℝ≥0) : Monotone (spikeLimit y) := by
  intro ℓ ℓ' h
  by_cases hℓ : 1 + √(y : ℝ) < ℓ
  · have hℓ' := hℓ.trans_le h
    simpa only [spikeLimit, hℓ, hℓ', ↓reduceIte] using
      y.strictMonoOn_mul_one_add_div_sub_one.monotoneOn hℓ hℓ' h
  · exact (ite_eq_right hℓ).trans_le (edge_le_spikeLimit y ℓ')

private lemma spikeLimit_eq_iff {ℓ ℓ' : ℝ} (hℓ' : 1 + √(y : ℝ) < ℓ') :
    spikeLimit y ℓ = spikeLimit y ℓ' ↔ ℓ = ℓ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hℓ : 1 + √(y : ℝ) < ℓ := edge_lt_spikeLimit_iff.1 (h ▸ edge_lt_spikeLimit_iff.2 hℓ')
  simp only [spikeLimit, hℓ, hℓ', ↓reduceIte] at h
  exact y.strictMonoOn_mul_one_add_div_sub_one.injOn hℓ hℓ' h

private lemma spikeLimit_eq_edge (hτ : ∀ i, r ≤ i → τ i = 1) {i : ℕ} (hi : r ≤ i) :
    spikeLimit y (τ i) = (1 + √(y : ℝ)) ^ 2 := by
  rw [hτ i hi]
  exact ite_eq_right (by linarith [Real.sqrt_nonneg (y : ℝ)])

/-- Below the limit of the spike `ℓ`, the secular function of `max ℓ 0` is negative. -/
private lemma secular_neg_of_lt_spikeLimit {ℓ t : ℝ} (ht : (1 + √(y : ℝ)) ^ 2 < t)
    (h : t < spikeLimit y ℓ) : 1 + max ℓ 0 * marchenkoPasturCompanion y t < 0 := by
  have hℓ : 1 + √(y : ℝ) < ℓ := edge_lt_spikeLimit_iff.1 (ht.trans h)
  have hℓ0 : 0 ≤ ℓ := by linarith [Real.sqrt_nonneg (y : ℝ)]
  simp only [spikeLimit, hℓ, ↓reduceIte] at h
  rw [max_eq_left hℓ0]
  exact (one_add_mul_marchenkoPasturCompanion_neg_iff ht).2 ⟨hℓ, h⟩

/-- Above the limit of the spike `ℓ`, the secular function of `max ℓ 0` is positive. -/
private lemma secular_pos_of_spikeLimit_lt {ℓ t : ℝ} (ht : (1 + √(y : ℝ)) ^ 2 < t)
    (h : spikeLimit y ℓ < t) : 0 < 1 + max ℓ 0 * marchenkoPasturCompanion y t := by
  have hr := Real.sqrt_nonneg (y : ℝ)
  refine (one_add_mul_marchenkoPasturCompanion_pos_iff ht).2 ?_
  by_cases hℓ : 1 + √(y : ℝ) < ℓ
  · simp only [spikeLimit, hℓ, ↓reduceIte] at h
    rw [max_eq_left (by linarith)]
    exact Or.inr h
  · exact Or.inl (max_le (not_lt.1 hℓ) (by linarith))

/-! ### The companion of a data matrix with finitely many spiked rows -/

/-- The top-left `p × n` corner of the array `a`, with its rows scaled by the square roots of the
population variances `τ`. -/
private abbrev spikedCorner {𝕜 : Type*} [RCLike 𝕜] (τ : ℕ → ℝ) (a : ℕ × ℕ → 𝕜) (p n : ℕ) :
    Matrix (Fin p) (Fin n) 𝕜 :=
  diagonal (fun i : Fin p ↦ ((√(τ i) : ℝ) : 𝕜)) * Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)

private lemma spikedCorner_apply {𝕜 : Type*} [RCLike 𝕜] (τ : ℕ → ℝ) (a : ℕ × ℕ → 𝕜) {p n : ℕ}
    (i : Fin p) (j : Fin n) : spikedCorner τ a p n i j = ((√(τ i) : ℝ) : 𝕜) * a (i, j) := by
  rw [spikedCorner, diagonal_mul, of_apply]

/-- The companion `Xᴴ X / n` of the `s × n` array formed by the rows `r, …, r + s - 1` of `a`. -/
private abbrev bulkCompanion (a : ℕ × ℕ → ℂ) (r s n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin s) (j : Fin n) ↦ a (i + r, j))ᴴ *
    Matrix.of fun (i : Fin s) (j : Fin n) ↦ a (i + r, j))

/-- The matrix whose columns are the conjugates of the rows `0, …, r - 1` of `a`, divided by
`√n`. -/
private abbrev spikeRows (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (a (i, j))

private lemma isHermitian_bulkCompanion (a : ℕ × ℕ → ℂ) (r s n : ℕ) :
    (bulkCompanion a r s n).IsHermitian :=
  (isHermitian_conjTranspose_mul_self _).smul (by simp [IsSelfAdjoint])

/-- The companion of the rows `r, …, r + s - 1` plus the finite-rank term of the rows
`0, …, r - 1`, scaled by their population variances. -/
private abbrev spikedCompanion (τ : ℕ → ℝ) (a : ℕ × ℕ → ℂ) (r s n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  bulkCompanion a r s n +
    spikeRows a r n * diagonal (fun i : Fin r ↦ ((max (τ i) 0 : ℝ) : ℂ)) * (spikeRows a r n)ᴴ

private lemma isHermitian_spikedCompanion (τ : ℕ → ℝ) (a : ℕ × ℕ → ℂ) (r s n : ℕ) :
    (spikedCompanion τ a r s n).IsHermitian :=
  (isHermitian_bulkCompanion a r s n).add (isHermitian_mul_mul_conjTranspose _
    (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)))

private lemma spikeRows_eq_smul (a : ℕ × ℕ → ℂ) (r n : ℕ) : spikeRows a r n =
    (((√n)⁻¹ : ℝ) : ℂ) • (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ := by
  ext j i
  simp only [of_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]

private lemma spikeRows_mul_mul_conjTranspose (a : ℕ × ℕ → ℂ) (r n : ℕ)
    (D : Matrix (Fin r) (Fin r) ℂ) : spikeRows a r n * D * (spikeRows a r n)ᴴ =
      (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ * D *
        Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)) := by
  rw [spikeRows_eq_smul, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ofReal_inv_sqrt_mul_self, Complex.coe_smul, Fintype.card_fin]

private lemma conjTranspose_spikeRows_mul_mul (a : ℕ × ℕ → ℂ) (r n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ) : (spikeRows a r n)ᴴ * M * spikeRows a r n =
      (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)) * M *
        (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ) := by
  rw [spikeRows_eq_smul, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ofReal_inv_sqrt_mul_self, Complex.coe_smul, Fintype.card_fin]

/-- The companion of the spiked data matrix is a finite-rank perturbation of the companion of the
rows without a spike. -/
private lemma companion_spikedCorner (hτ : ∀ i, r ≤ i → τ i = 1) (a : ℕ × ℕ → ℂ) {p s : ℕ}
    (hp : s + r = p) (n : ℕ) :
    (1 / (Fintype.card (Fin n) : ℝ)) • ((spikedCorner τ a p n)ᴴ * spikedCorner τ a p n) =
      spikedCompanion τ a r s n := by
  let e : Fin r ⊕ Fin s ≃ Fin p := finSumFinEquiv.trans (finCongr (by omega))
  have hl (i : Fin r) : (e (.inl i) : ℕ) = i := by simp [e]
  have hr (i : Fin s) : (e (.inr i) : ℕ) = i + r := by simp [e, Nat.add_comm]
  have h := conjTranspose_mul_self_diagonal_sqrt_mul (τ := fun i : Fin p ↦ τ i) e
    (fun k ↦ hτ _ (by rw [hr]; exact Nat.le_add_left r k))
    (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j))
  have hXl : (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)).submatrix (e ∘ Sum.inl) id =
      Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j) := by
    ext i j
    simp only [submatrix_apply, Function.comp_apply, of_apply, hl, id_eq]
  have hXr : (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)).submatrix (e ∘ Sum.inr) id =
      Matrix.of fun (i : Fin s) (j : Fin n) ↦ a (i + r, j) := by
    ext i j
    simp only [submatrix_apply, Function.comp_apply, of_apply, hr, id_eq]
  simp only [hXl, hXr, hl] at h
  rw [spikedCorner, h, smul_add, spikedCompanion, spikeRows_mul_mul_conjTranspose]
  simp only [RCLike.ofReal_eq_complex_ofReal]

/-- The entries of a spectral projector of the spiked sample covariance at the first coordinates in
terms of the functional calculus of its companion. -/
private lemma cfc_indicator_sampleCovariance_spikedCorner_apply (hτ : ∀ i, r ≤ i → τ i = 1)
    (a : ℕ × ℕ → ℂ) {p s : ℕ} (hp : s + r = p) (n : ℕ) {O : Set ℝ} (hO : 0 ∉ O) {i j : Fin r}
    {i' j' : Fin p} (hi : (i' : ℕ) = i) (hj : (j' : ℕ) = j) :
    cfc (O.indicator 1) (sampleCovariance (spikedCorner τ a p n)) i' j' =
      ((√(τ i) * √(τ j) : ℝ) : ℂ) * ((spikeRows a r n)ᴴ *
        cfc (O.indicator (·⁻¹)) (spikedCompanion τ a r s n) * spikeRows a r n) i j := by
  rw [cfc_indicator_sampleCovariance_diagonal_sqrt_mul_apply (fun i : Fin p ↦ τ i) _ hO,
    companion_spikedCorner hτ a hp, conjTranspose_spikeRows_mul_mul,
    RCLike.ofReal_eq_complex_ofReal]
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, hi, hj]

/-! ### The spiked sample covariance along a fixed array -/

variable {p : ℕ → ℕ} {a : ℕ × ℕ → ℂ}

/-- The properties of an array `a` on which the limits of the spiked sample covariances depend. For
every `r`, the companions of the rows `r, r + 1, …` have no eigenvalue above the edge of `MP_y` in
the limit, more and more eigenvalues close to the edge, and a Marchenko–Pastur isotropic law in the
directions of the rows `0, …, r - 1`. -/
private structure IsGoodArray (y : ℝ≥0) (p : ℕ → ℕ) (a : ℕ × ℕ → ℂ) : Prop where
  size (r : ℕ) : ∀ᶠ n in atTop, max (p n - r) 1 + r = p n
  edge (r : ℕ) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) : ∀ᶠ n in atTop, ∀ j,
    (isHermitian_bulkCompanion a r (max (p n - r) 1) n).eigenvalues j < t
  bulk (r : ℕ) (t : ℝ) (ht : t < (1 + √(y : ℝ)) ^ 2) : Tendsto (fun n ↦
    #{j | t < (isHermitian_bulkCompanion a r (max (p n - r) 1) n).eigenvalues₀ j}) atTop atTop
  iso (r : ℕ) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) : Tendsto (fun n ↦ (spikeRows a r n)ᴴ *
    (bulkCompanion a r (max (p n - r) 1) n - (t : ℂ) • 1)⁻¹ * spikeRows a r n) atTop
      (𝓝 (((marchenkoPasturCompanion y t : ℝ) : ℂ) • 1))
  norm (r : ℕ) : ∀ᶠ n in atTop, ∀ i, ∑ j, ‖spikeRows a r n j i‖ ^ 2 ≤ 2

/-- The eigenvalues of the companions converge. -/
private lemma IsGoodArray.tendsto_eigenvalues₀_spikedCompanion (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) (j : ℕ) {μ : ℕ → ℝ}
    (hμ : ∀ᶠ n in atTop, ∃ h : j < Fintype.card (Fin n),
      (isHermitian_spikedCompanion τ a r (max (p n - r) 1) n).eigenvalues₀ ⟨j, h⟩ = μ n) :
    Tendsto μ atTop (𝓝 (spikeLimit y (τ j))) := by
  have hH (n : ℕ) := isHermitian_bulkCompanion a r (max (p n - r) 1) n
  have hB (n : ℕ) := isHermitian_spikedCompanion τ a r (max (p n - r) 1) n
  have hneg (i : Fin r) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : t < spikeLimit y (τ i)) :=
    secular_neg_of_lt_spikeLimit ht h
  have hpos (i : Fin r) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : spikeLimit y (τ i) < t) :=
    secular_pos_of_spikeLimit_lt ht h
  have hanti' : Antitone fun i : Fin r ↦ spikeLimit y (τ i) := fun i i' h ↦
    monotone_spikeLimit y (hanti i.isLt i'.isLt h)
  rcases lt_or_ge j r with hj | hj
  · exact tendsto_eigenvalues₀_of_tendsto_resolvent hH hB (ha.edge r) (ha.iso r) hneg hpos
      (ha.bulk r) (edge_le_spikeLimit y (τ j))
      (not_lt.1 (mt (hanti'.lt_card_filter_lt_iff ⟨j, hj⟩).1 (lt_irrefl _)))
      (fun _ ↦ hanti'.lt_card_filter_le ⟨j, hj⟩) hμ
  · rw [spikeLimit_eq_edge hτ hj]
    exact tendsto_eigenvalues₀_of_tendsto_resolvent hH hB (ha.edge r) (ha.iso r) hneg hpos
      (ha.bulk r) le_rfl ((Finset.card_le_univ _).trans ((Fintype.card_fin r).trans_le hj))
      (fun h ↦ (lt_irrefl _ h).elim) hμ

/-- The eigenvalues of the spiked sample covariances converge. -/
private lemma IsGoodArray.tendsto_eigenvalues₀ (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) (j : ℕ) :
    Tendsto (fun n ↦ if h : j < Fintype.card (Fin (p n)) then
      (isHermitian_sampleCovariance (spikedCorner τ a (p n) n)).eigenvalues₀ ⟨j, h⟩ else 0)
      atTop (𝓝 (spikeLimit y (τ j))) := by
  refine ha.tendsto_eigenvalues₀_spikedCompanion hτ hanti j ?_
  filter_upwards [ha.size r, ha.size (j + 1), eventually_gt_atTop j] with n hpn hjn hn
  have hC : ((1 / (Fintype.card (Fin n) : ℝ)) • ((spikedCorner τ a (p n) n)ᴴ *
      spikedCorner τ a (p n) n)).IsHermitian := by
    rw [companion_spikedCorner hτ a hpn]
    exact isHermitian_spikedCompanion τ a r _ _
  have hjp : j < Fintype.card (Fin (p n)) := by
    rw [Fintype.card_fin]
    omega
  have hj : j < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  refine ⟨hj, ?_⟩
  rw [dite_eq_left hjp, eigenvalues₀_sampleCovariance_eq_dite _ hC, dite_eq_left hj,
    IsHermitian.eigenvalues₀_congr (companion_spikedCorner hτ a hpn n) hC
      (isHermitian_spikedCompanion τ a r _ _)]

/-- The limiting squared overlap in terms of the derivative of the companion transform. -/
private lemma sqrt_mul_self_mul_inv_div_eq {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) :
    √ℓ * √ℓ * ((ℓ * (1 + y / (ℓ - 1)))⁻¹ / (max ℓ 0 ^ 2 *
      deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))))) =
        (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) := by
  have hℓ0 : 0 < ℓ := by linarith [Real.sqrt_nonneg (y : ℝ)]
  rw [← inv_mul_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ,
    Real.mul_self_sqrt hℓ0.le, max_eq_left hℓ0.le, mul_inv (ℓ * _), mul_inv ℓ, div_eq_mul_inv,
    mul_inv, sq, mul_inv]
  field_simp

/-- The entries of the spectral projectors of the spiked sample covariances converge. -/
private lemma IsGoodArray.tendsto_cfc_indicator_apply (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) {O : Set ℝ}
    (hO : O ∈ 𝓝 (ℓ * (1 + y / (ℓ - 1)))) (hOc : IsCompact O)
    (hOb : ∀ t ∈ O, (1 + √(y : ℝ)) ^ 2 < t)
    (hOτ : ∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ O → τ i = ℓ) (i j : ℕ) :
    Tendsto (fun n ↦ if h : i < p n ∧ j < p n then cfc (O.indicator 1)
      (sampleCovariance (spikedCorner τ a (p n) n)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) atTop
      (𝓝 (if i = j ∧ τ i = ℓ then
        (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : ℂ) else 0)) := by
  have hO0 : (0 : ℝ) ∉ O := fun h ↦ ((sq_nonneg _).trans_lt (hOb 0 h)).false
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  have hψ0 := pos_of_one_add_sqrt_sq_lt hψ
  -- Treat the coordinates `i` and `j` as spikes, possibly equal to `1`.
  set R := max r (max i j + 1)
  have hτR (k : ℕ) (hk : R ≤ k) : τ k = 1 := hτ k ((le_max_left _ _).trans hk)
  have hiR : i < R := by omega
  have hjR : j < R := by omega
  have hlim (ℓ' : ℝ) : spikeLimit y ℓ' = ℓ * (1 + y / (ℓ - 1)) ↔ ℓ' = ℓ := by
    rw [← spikeLimit_eq_iff hℓ]
    simp only [spikeLimit, hℓ, ↓reduceIte]
  have hOρ (i : Fin R) (hi : spikeLimit y (τ i) ∈ O) :
      spikeLimit y (τ i) = ℓ * (1 + y / (ℓ - 1)) := by
    have hτi : 1 + √(y : ℝ) < τ i := edge_lt_spikeLimit_iff.1 (hOb _ hi)
    refine (hlim _).2 (hOτ i hτi ?_)
    simpa only [spikeLimit, hτi, ↓reduceIte] using hi
  have h := tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent
    (H := fun n ↦ bulkCompanion a R (max (p n - R) 1) n) (U := fun n ↦ spikeRows a R n)
    (θ := fun i : Fin R ↦ max (τ i) 0) (ρ := fun i ↦ spikeLimit y (τ i))
    (fun n ↦ isHermitian_bulkCompanion a R _ n) (ha.norm R) (ha.edge R) (ha.iso R)
    (fun i t ht h ↦ secular_neg_of_lt_spikeLimit ht h)
    (fun i t ht h ↦ secular_pos_of_spikeLimit_lt ht h)
    ((hasDerivAt_marchenkoPasturCompanion (A := ℝ)
      (by simpa using notMem_support_marchenkoPastur_of_lt hψ) hψ0.ne').differentiableAt.hasDerivAt)
    hO hOc hOb hOρ (continuousAt_inv₀ hψ0.ne')
  have hent := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h ⟨i, hiR⟩) ⟨j, hjR⟩).const_mul
    ((√(τ i) * √(τ j) : ℝ) : ℂ)
  convert hent.congr' ?_ using 2
  · rw [diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hτi : τ i = ℓ
      · simp only [hτi, (hlim ℓ).2 rfl, and_self, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_mul, sqrt_mul_self_mul_inv_div_eq hℓ]
      · simp only [hτi, hlim, and_false, ↓reduceIte, mul_zero]
    · simp only [hij, false_and, Fin.mk.injEq, ↓reduceIte, mul_zero]
  · filter_upwards [ha.size R] with n hpn
    rw [dite_eq_left ⟨by omega, by omega⟩]
    exact (cfc_indicator_sampleCovariance_spikedCorner_apply hτR a hpn n hO0 (i := ⟨i, hiR⟩)
      (j := ⟨j, hjR⟩) rfl rfl).symm

/-! ### Almost-sure limits -/

section Complex

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℝ≥0}

/-- The sample arrays are almost surely good. -/
private lemma ae_isGoodArray {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, IsGoodArray y p fun ij ↦ x ij ω := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have hν : IsSubgaussianVector id K ν := (hx (0, 0)).isSubgaussianVector_id_iff.2 (hsub (0, 0))
  have hy' : (0 : ℝ) < y := NNReal.coe_pos.2 hy
  have hinj (r : ℕ) : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  have hq (r : ℕ) := hp.natCast_max_sub_one_div hy' r
  have (r n : ℕ) : NeZero (max (p n - r) 1) := ⟨by omega⟩
  filter_upwards [ae_all_iff.2 fun r ↦ ae_tendsto_iSup_eigenvalues_companion
      (x := fun ij ↦ x (ij.1 + r, ij.2)) (fun ij ↦ hx _) (hindep.precomp (hinj r))
        hν.integral_eq_zero hvar (hν.memLp 4) hy (hq r),
    ae_all_iff.2 fun r ↦ marchenkoPastur_ae (x := fun ij ↦ x (ij.1 + r, ij.2)) (fun ij ↦ hx _)
      (hindep.precomp (hinj r)) hν.integral_eq_zero hvar hy (hq r),
    ae_all_iff.2 fun r ↦ ae_forall_tendsto_conjTranspose_mul_inv_companion_sub_smul_one_mul
      (r := r) hx hindep hvar hsub hy (hq r),
    ae_forall_tendsto_sum_norm_sq_row hx hindep hvar] with ω hedge hbulk hiso hnorm
  have hptop (r : ℕ) : Tendsto (fun n ↦ Fintype.card (Fin (max (p n - r) 1))) atTop atTop := by
    simp only [Fintype.card_fin]
    refine tendsto_natCast_atTop_iff.1 (((hq r).pos_mul_atTop hy'
      tendsto_natCast_atTop_atTop).congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  refine ⟨hp.eventually_max_sub_one_add_eq_of_natCast_div hy', fun r t ht ↦ ?_, fun r t ht ↦ ?_,
    hiso, fun r ↦ eventually_all.2 fun i ↦ (hnorm i).eventually (ge_mem_nhds one_lt_two)⟩
  · exact eventually_forall_lt_of_tendsto_ciSup
      (hedge r fun n ↦ isHermitian_bulkCompanion (fun ij ↦ x ij ω) r _ n) ht
  · -- Count at a nonnegative level, where the companion has at least as many eigenvalues.
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_card_lt_eigenvalues₀_atTop_of_tendsto_spectralMeasure (hbulk r)
        (one_add_sqrt_sq_mem_support_marchenkoPastur y) (hptop r)
        (max_lt ht (by positivity : (0 : ℝ) < (1 + √(y : ℝ)) ^ 2)))
    refine (card_lt_eigenvalues₀_sampleCovariance_le
      (Matrix.of fun (i : Fin (max (p n - r) 1)) (j : Fin n) ↦ x (i + r, j) ω)
      (isHermitian_bulkCompanion (fun ij ↦ x ij ω) r _ n) (le_max_right t 0)).trans
        (Finset.card_le_card fun j hj ↦ ?_)
    rw [mem_filter_univ] at hj ⊢
    exact (le_max_left t 0).trans_lt hj

end Complex

/-! ### Real or complex entries -/

section RCLike

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace Ω]
  {P : Measure Ω} {K : ℝ≥0} {x : ℕ × ℕ → Ω → 𝕜} {ν : Measure 𝕜}

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The canonical embedding into `ℂ` commutes with the formation of the spiked sample
covariance. -/
private lemma sampleCovariance_spikedCorner_toComplexStarAlgHom (τ : ℕ → ℝ) (a : ℕ × ℕ → 𝕜)
    (p n : ℕ) : sampleCovariance (spikedCorner τ (fun ij ↦ toComplexStarAlgHom 𝕜 (a ij)) p n) =
      (sampleCovariance (spikedCorner τ a p n)).map (toComplexStarAlgHom 𝕜) := by
  rw [← sampleCovariance_map]
  congr 1
  ext i j
  rw [map_apply, spikedCorner_apply, spikedCorner_apply, map_mul]
  exact congrArg (· * _) ((toComplexStarAlgHom 𝕜).toAlgHom.commutes √(τ i)).symm

/-- The images of the sample arrays in `ℂ` are almost surely good. -/
private lemma ae_isGoodArray_toComplexStarAlgHom (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, IsGoodArray y p fun ij ↦ toComplexStarAlgHom 𝕜 (x ij ω) := by
  obtain ⟨hx', hindep', hvar', hsub'⟩ :=
    hasLaw_and_iIndepFun_and_isSubgaussianVector_toComplexStarAlgHom hx hindep hvar hsub
  exact ae_isGoodArray hx' hindep' hvar' hsub' hy hp

/-- **The largest eigenvalues of a sample covariance with finitely many spikes** (Baik–Silverstein;
Benaych-Georges–Nadakuditi). Let the entries of an array indexed by `ℕ × ℕ` be independent real or
complex variables with a common law `ν` of unit second absolute moment that is sub-Gaussian in every
direction, for instance real or proper complex Gaussian. Let `p(n) / n → y > 0`, let `Xₙ` be the
top-left `p(n) × n` corner and `Tₙ = diag(τ₀, …, τ_{p(n) - 1})`, where `τ₀ ≥ ⋯ ≥ τ_{r - 1}` are the
spikes and `τᵢ = 1` for `i ≥ r`. Then almost surely, for every `j`, the `j`-th largest eigenvalue of
`Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` tends to `τⱼ (1 + y / (τⱼ - 1))` if `τⱼ > 1 + √y` and to the
Marchenko–Pastur edge `(1 + √y)²` if `τⱼ ≤ 1 + √y`. Eigenvalues are counted from `j = 0` and with
multiplicity, and spikes may be repeated. A negative `τᵢ` acts as the variance `0`. The `j`-th
largest eigenvalue is read as `0` for the finitely many `n` with `p(n) ≤ j`. -/
theorem ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n ↦ if h : j < Fintype.card (Fin (p n)) then
      (isHermitian_sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
        Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues₀ ⟨j, h⟩ else 0) atTop
        (𝓝 (if 1 + √(y : ℝ) < τ j then τ j * (1 + y / (τ j - 1)) else (1 + √(y : ℝ)) ^ 2)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with ω hω j
  refine (hω.tendsto_eigenvalues₀ hτ hanti j).congr fun n ↦ dite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  have hS := sampleCovariance_spikedCorner_toComplexStarAlgHom τ (fun ij ↦ x ij ω) (p n) n
  have hS' := hS ▸ isHermitian_sampleCovariance _
  rw [IsHermitian.eigenvalues₀_congr hS _ hS',
    (isHermitian_sampleCovariance _).eigenvalues₀_map_starAlgHom]

/-- **The spectral projectors of a sample covariance with finitely many spikes**
(Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul`, except that the spikes
need not be ordered, the following holds almost surely. Let `ℓ > 1 + √y` and let `O` be a compact
neighbourhood of the outlier `ℓ (1 + y / (ℓ - 1))` above the edge `(1 + √y)²` that contains the
outlier of no other spike. Then the spectral projector on `O` of the sample covariance, compressed
to finitely many coordinates, tends to `(1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))` times the projector
on the coordinates `i` with `τᵢ = ℓ`. The entry at `(i, j)` is read as `0` for the finitely many `n`
with `p(n) ≤ i` or `p(n) ≤ j`. -/
theorem ae_tendsto_cfc_indicator_sampleCovariance_diagonal_mul_apply
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) :
    ∀ᵐ ω ∂P, ∀ ℓ : ℝ, 1 + √(y : ℝ) < ℓ → ∀ O ∈ 𝓝 (ℓ * (1 + y / (ℓ - 1))), IsCompact O →
      (∀ t ∈ O, (1 + √(y : ℝ)) ^ 2 < t) →
      (∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ O → τ i = ℓ) →
      ∀ i j : ℕ, Tendsto (fun n ↦ if h : i < p n ∧ j < p n then cfc (O.indicator 1)
        (sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
          Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) atTop
        (𝓝 (if i = j ∧ τ i = ℓ then
          (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with
    ω hω ℓ hℓ O hO hOc hOb hOτ i j
  have hiso : Isometry (toComplexStarAlgHom 𝕜) := isometry_toComplexStarAlgHom 𝕜
  refine hiso.isEmbedding.tendsto_nhds_iff.2 ?_
  have h := hω.tendsto_cfc_indicator_apply hτ hℓ hO hOc hOb hOτ i j
  have hlim : toComplexStarAlgHom 𝕜 (if i = j ∧ τ i = ℓ then
      (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0) = if i = j ∧ τ i = ℓ then
        (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : ℂ) else 0 := by
    rw [apply_ite (toComplexStarAlgHom 𝕜), map_zero]
    exact congrArg (ite _ · _) ((toComplexStarAlgHom 𝕜).toAlgHom.commutes _)
  rw [hlim]
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, apply_dite (toComplexStarAlgHom 𝕜), map_zero,
    sampleCovariance_spikedCorner_toComplexStarAlgHom τ (fun ij ↦ x ij ω),
    (isHermitian_sampleCovariance _).cfc_map_starAlgHom]
  rfl

/-- **The eigenvectors of a sample covariance with finitely many spikes** (Paul;
Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul`, the following holds
almost surely. Let `τⱼ > 1 + √y` be a spike different from all the others, and let `e n` be vectors
which, for all large `n`, are unit eigenvectors of `Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` for its `j`-th
largest eigenvalue. Then the squared overlap `‖e n k‖ ^ 2` with the `k`-th population eigenvector,
read as `0` for the finitely many `n` with `p(n) ≤ k`, tends to
`(1 - y / (τⱼ - 1)²) / (1 + y / (τⱼ - 1))` if `k = j` and to `0` if `k ≠ j`. -/
theorem ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_mul
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) :
    ∀ᵐ ω ∂P, ∀ j, 1 + √(y : ℝ) < τ j → (∀ i, τ i = τ j → i = j) →
      ∀ e : ∀ n, Fin (p n) → 𝕜, (∀ᶠ n in atTop, ∃ h : j < Fintype.card (Fin (p n)),
          sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
            Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω) *ᵥ e n =
          ((isHermitian_sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
            Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues₀ ⟨j, h⟩ : 𝕜) •
              e n) →
        (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
        ∀ k : ℕ, Tendsto (fun n ↦ if h : k < p n then ‖e n ⟨k, h⟩‖ ^ 2 else 0) atTop
          (𝓝 (if k = j then (1 - y / (τ j - 1) ^ 2) / (1 + y / (τ j - 1)) else 0)) := by
  filter_upwards [ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul hx hindep hvar hsub hy hp
      hτ hanti,
    ae_tendsto_cfc_indicator_sampleCovariance_diagonal_mul_apply hx hindep hvar hsub hy hp hτ]
    with ω hlam hproj j hj hsimple e he he₁ k
  obtain ⟨O, hO, hOc, hOb, hOτ, hP⟩ := exists_mem_nhds_eventually_cfc_indicator_eq_vecMulVec
    (lam := fun i ↦ spikeLimit y (τ i)) (fun n ↦ isHermitian_sampleCovariance _) hlam
    (fun i hi ↦ (spikeLimit_eq_edge hτ hi).le) (edge_lt_spikeLimit_iff.2 hj)
    (fun i h ↦ hsimple i ((spikeLimit_eq_iff hj).1 h)) he he₁
  have h := (RCLike.continuous_re.tendsto _).comp (hproj (τ j) hj O
    (by simpa only [spikeLimit, hj, ↓reduceIte] using hO) hOc hOb (fun i hi hiO ↦
      congrArg τ (hOτ i (by simpa only [spikeLimit, hi, ↓reduceIte] using hiO))) k k)
  refine (h.congr' (hP.mono fun n hn ↦ ?_)).trans_eq ?_
  · by_cases hk : k < p n
    · simp only [Function.comp_apply, hn, hk, and_self, ↓reduceDIte, vecMulVec_apply, Pi.star_apply,
        RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    · simp [hk]
  · rcases eq_or_ne k j with rfl | hkj
    · simp only [and_self, ↓reduceIte, RCLike.ofReal_re]
    · simp [hkj, mt (hsimple k) hkj]

end RCLike

end TauCeti.Probability
