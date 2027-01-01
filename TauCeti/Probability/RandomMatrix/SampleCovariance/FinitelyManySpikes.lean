/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.MarchenkoPastur.Spike
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SampleCovariance.Eigenvalues
import TauCeti.Analysis.Matrix.SampleCovariance.Spike
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
import TauCeti.Probability.Moments.SubGaussian.ToComplex
import TauCeti.Probability.RandomMatrix.SampleCovariance.Companion
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
import TauCeti.Topology.Instances.Matrix

/-!
# Sample covariance matrices with finitely many spikes

Let `Xₙ` be the top-left `p(n) × n` corner of an array of independent real or complex entries with a
common sub-Gaussian law of unit second absolute moment, where `p(n) / n → y > 0`, and let `T` be
diagonal with spikes `τ₀, …, τ_{r - 1}` and `τᵢ = 1` for `i ≥ r`. This file describes the largest
eigenvalues of the sample covariance `Sₙ = T^{1/2} Xₙ Xₙᴴ T^{1/2} / n` and their eigenvectors. Here
`T^{1/2}` has the entries `√τᵢ`, which are `0` for negative `τᵢ`, so `T^{1/2}` is the square root of
`T₊ = diag(max τᵢ 0)`. A spike `τⱼ > 1 + √y` creates the outlier `τⱼ (1 + y / (τⱼ - 1))` above the
edge `(1 + √y)²` of the Marchenko–Pastur law `MP_y`; any other spike sends the `j`-th largest
eigenvalue to the edge. For the limits of the ordered eigenvalues, the spikes above `1 + √y` come
first and in nonincreasing order, and the other spikes follow in any order.

The spectral projector at an outlier, compressed to finitely many coordinates, tends to a multiple
of the projector on the coordinates of the spikes that create it. This covers repeated spikes; the
overlaps of individual eigenvectors are computed for simple supercritical spikes only, that is, for
`τⱼ > 1 + √y` different from all the other `τᵢ`.

## Proof

The companion `Xₙᴴ T₊ Xₙ / n` has the same nonzero eigenvalues as `Sₙ`. It is a perturbation
`A + U Θ₊ Uᴴ` of the companion `A` of the rows `r, r + 1, …`, where the columns of `U` are the
conjugates of the rows `0, …, r - 1`, divided by `√n`, and `Θ₊` is the block of `T₊` with the
entries `max τᵢ 0`, `i < r`. The isotropic law for `A` in the directions `U` reduces the claims to
the deterministic theorems on finite-rank perturbations, and a spectral projector of `Sₙ` is
recovered from the functional calculus of its companion.

## Main results

* `TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul`: the almost-sure
  limits of the ordered eigenvalues.
* `TauCeti.Probability.ae_tendsto_cfc_indicator_sampleCovariance_diagonal_sqrt_mul_apply`: the
  almost-sure limits of the entries of the spectral projectors at the outliers.
* `TauCeti.Probability.ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_sqrt_mul`: the almost-sure
  limits of the squared overlaps of the eigenvectors of a simple supercritical spike.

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

/-- An index without a spike sends the sample eigenvalue to the edge. -/
private lemma marchenkoPasturSpikeLimit_eq_one_add_sqrt_sq (hτ : ∀ i, r ≤ i → τ i = 1) {i : ℕ}
    (hi : r ≤ i) : y.marchenkoPasturSpikeLimit (τ i) = (1 + √(y : ℝ)) ^ 2 :=
  NNReal.marchenkoPasturSpikeLimit_of_le ((hτ i hi).trans_le (by simp))

/-- Below the limit for the spike `ℓ`, the limiting secular function of `max ℓ 0` is negative. -/
private lemma one_add_max_zero_mul_marchenkoPasturCompanion_neg {ℓ t : ℝ}
    (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : t < y.marchenkoPasturSpikeLimit ℓ) :
    1 + max ℓ 0 * marchenkoPasturCompanion y t < 0 := by
  rwa [one_add_mul_marchenkoPasturCompanion_neg_iff_lt_marchenkoPasturSpikeLimit ht,
    y.marchenkoPasturSpikeLimit_max_zero]

/-- Above the limit for the spike `ℓ`, the limiting secular function of `max ℓ 0` is positive. -/
private lemma one_add_max_zero_mul_marchenkoPasturCompanion_pos {ℓ t : ℝ}
    (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : y.marchenkoPasturSpikeLimit ℓ < t) :
    0 < 1 + max ℓ 0 * marchenkoPasturCompanion y t := by
  rwa [one_add_mul_marchenkoPasturCompanion_pos_iff_marchenkoPasturSpikeLimit_lt ht,
    y.marchenkoPasturSpikeLimit_max_zero]

/-- A compact interval around the outlier of a simple spike `τ j`, above the edge, that contains the
limit of no other sample eigenvalue. -/
private lemma exists_Icc_mem_nhds_marchenkoPasturSpikeLimit (hτ : ∀ i, r ≤ i → τ i = 1) {j : ℕ}
    (hj : 1 + √(y : ℝ) < τ j) (hsimple : ∀ i, τ i = τ j → i = j) :
    ∃ c d, Set.Icc c d ∈ 𝓝 (y.marchenkoPasturSpikeLimit (τ j)) ∧
      (∀ t ∈ Set.Icc c d, (1 + √(y : ℝ)) ^ 2 < t) ∧
        ∀ i, y.marchenkoPasturSpikeLimit (τ i) ∈ Set.Icc c d → i = j := by
  have hedge := NNReal.one_add_sqrt_sq_lt_marchenkoPasturSpikeLimit_iff.2 hj
  have hfin : ∀ᶠ t in 𝓝 (y.marchenkoPasturSpikeLimit (τ j)), ∀ i ∈ Set.Iio r,
      i ≠ j → t ≠ y.marchenkoPasturSpikeLimit (τ i) :=
    (Set.finite_Iio r).eventually_all.2 fun i _ ↦ eventually_imp_distrib_left.2 fun hij ↦
      eventually_ne_nhds fun h ↦
        hij (hsimple i ((NNReal.marchenkoPasturSpikeLimit_inj hj).1 h.symm))
  obtain ⟨c, d, -, hcd, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((eventually_gt_nhds hedge).and hfin)
  refine ⟨c, d, hcd, fun t ht ↦ (hsub ht).1, fun i hi ↦ ?_⟩
  by_contra hij
  have hir : i < r := not_le.1 fun h ↦
    (hsub hi).1.ne' (marchenkoPasturSpikeLimit_eq_one_add_sqrt_sq hτ h)
  exact (hsub hi).2 i hir hij rfl

/-! ### The companion of a data matrix with finitely many spiked rows -/

/-- The top-left `p × n` corner of the array `a`, with the row `i` scaled by `√(τ i)`, the square
root of the population variance `max (τ i) 0`. -/
private abbrev spikedCorner {𝕜 : Type*} [RCLike 𝕜] (τ : ℕ → ℝ) (a : ℕ × ℕ → 𝕜) (p n : ℕ) :
    Matrix (Fin p) (Fin n) 𝕜 :=
  diagonal (fun i : Fin p ↦ ((√(τ i) : ℝ) : 𝕜)) * Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)

/-- The `s × n` matrix of the first `n` entries of the rows `r, …, r + s - 1` of the array `a`. -/
private abbrev bulkCorner (a : ℕ × ℕ → ℂ) (r s n : ℕ) : Matrix (Fin s) (Fin n) ℂ :=
  Matrix.of fun (i : Fin s) (j : Fin n) ↦ a (i + r, j)

/-- The matrix whose columns are the conjugated rows `0, …, r - 1` of `a`, divided by `√n`. -/
private abbrev spikeRows (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (a (i, j))

/-- The companion of the rows `r, …, r + s - 1` plus the finite-rank term of the rows
`0, …, r - 1`, scaled by their population variances `max (τ i) 0`. -/
private abbrev spikedCompanion (τ : ℕ → ℝ) (a : ℕ × ℕ → ℂ) (r s n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  sampleCovarianceCompanion (bulkCorner a r s n) +
    spikeRows a r n * diagonal (fun i : Fin r ↦ ((max (τ i) 0 : ℝ) : ℂ)) * (spikeRows a r n)ᴴ

private lemma isHermitian_spikedCompanion (τ : ℕ → ℝ) (a : ℕ × ℕ → ℂ) (r s n : ℕ) :
    (spikedCompanion τ a r s n).IsHermitian :=
  (isHermitian_sampleCovarianceCompanion _).add
    (isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_ofReal _))

private lemma spikeRows_eq_smul (a : ℕ × ℕ → ℂ) (r n : ℕ) :
    spikeRows a r n = (√n)⁻¹ • (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ := by
  ext j i
  simp only [of_apply, Matrix.smul_apply, conjTranspose_apply, Complex.real_smul]

private lemma spikeRows_mul_mul_conjTranspose (a : ℕ × ℕ → ℂ) (r n : ℕ)
    (D : Matrix (Fin r) (Fin r) ℂ) : spikeRows a r n * D * (spikeRows a r n)ᴴ =
      (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ * D *
        Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)) := by
  simp only [spikeRows_eq_smul, conjTranspose_smul, conjTranspose_conjTranspose, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.inv_sqrt_mul_inv_sqrt n.cast_nonneg,
    Fintype.card_fin, one_div]

private lemma conjTranspose_spikeRows_mul_mul (a : ℕ × ℕ → ℂ) (r n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ) : (spikeRows a r n)ᴴ * M * spikeRows a r n =
      (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)) * M *
        (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ) := by
  simp only [spikeRows_eq_smul, conjTranspose_smul, conjTranspose_conjTranspose, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.inv_sqrt_mul_inv_sqrt n.cast_nonneg,
    Fintype.card_fin, one_div]

/-- The companion of the spiked data is a finite-rank perturbation of that of the other rows. -/
private lemma companion_spikedCorner (hτ : ∀ i, r ≤ i → τ i = 1) (a : ℕ × ℕ → ℂ) {p s : ℕ}
    (hp : s + r = p) (n : ℕ) :
    sampleCovarianceCompanion (spikedCorner τ a p n) = spikedCompanion τ a r s n := by
  let e : Fin r ⊕ Fin s ≃ Fin p := finSumFinEquiv.trans (finCongr (by omega))
  have hl (i : Fin r) : (e (.inl i) : ℕ) = i := by simp [e]
  have hr (i : Fin s) : (e (.inr i) : ℕ) = i + r := by simp [e, Nat.add_comm]
  have h := conjTranspose_mul_self_diagonal_sqrt_mul
    (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)) (τ := fun i : Fin p ↦ τ i) e
    fun k ↦ hτ _ (by rw [hr]; exact Nat.le_add_left r k)
  have hXl : (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)).submatrix (e ∘ Sum.inl) id =
      Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j) := by ext; simp [hl]
  have hXr : (Matrix.of fun (i : Fin p) (j : Fin n) ↦ a (i, j)).submatrix (e ∘ Sum.inr) id =
      bulkCorner a r s n := by ext; simp [hr]
  simp only [hXl, hXr, hl] at h
  rw [sampleCovarianceCompanion_def, spikedCorner, h, smul_add, spikedCompanion,
    sampleCovarianceCompanion_def, spikeRows_mul_mul_conjTranspose]
  simp only [RCLike.ofReal_eq_complex_ofReal]

/-- The entries of a spectral projector of the spiked sample covariance at the first coordinates in
terms of the functional calculus of its companion. -/
private lemma cfc_indicator_sampleCovariance_spikedCorner_apply (hτ : ∀ i, r ≤ i → τ i = 1)
    (a : ℕ × ℕ → ℂ) {p s : ℕ} (hp : s + r = p) (n : ℕ) {O : Set ℝ} (hO : 0 ∉ O) {i j : Fin r}
    {i' j' : Fin p} (hi : (i' : ℕ) = i) (hj : (j' : ℕ) = j) :
    cfc (O.indicator 1) (sampleCovariance (spikedCorner τ a p n)) i' j' =
      ((√(τ i) * √(τ j) : ℝ) : ℂ) * ((spikeRows a r n)ᴴ *
        cfc (O.indicator (·⁻¹)) (spikedCompanion τ a r s n) * spikeRows a r n) i j := by
  rw [cfc_indicator_sampleCovariance _ hO, ← cfc_mul_id_sampleCovariance,
    cfc_mul_id_sampleCovariance_diagonal_sqrt_mul_apply (fun i : Fin p ↦ τ i),
    companion_spikedCorner hτ a hp, conjTranspose_spikeRows_mul_mul,
    RCLike.ofReal_eq_complex_ofReal]
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, hi, hj]

/-! ### The spiked sample covariance along a fixed array -/

variable {p : ℕ → ℕ} {a : ℕ × ℕ → ℂ}

/-- The properties of an array `a` on which the limits of the spiked sample covariances depend. For
every `r`, the companions of the rows `r, r + 1, …` have no eigenvalue above the edge of `MP_y` in
the limit, more and more eigenvalues close to the edge, and a Marchenko–Pastur isotropic law in the
directions of the conjugates of the rows `0, …, r - 1`. Moreover, `p n > r` for large `n`. -/
private structure IsGoodArray (y : ℝ≥0) (p : ℕ → ℕ) (a : ℕ × ℕ → ℂ) : Prop where
  size (r : ℕ) : ∀ᶠ n in atTop, max (p n - r) 1 + r = p n
  edge (r : ℕ) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) : ∀ᶠ n in atTop, ∀ j,
    (isHermitian_sampleCovarianceCompanion (bulkCorner a r (max (p n - r) 1) n)).eigenvalues j < t
  bulk (r : ℕ) (t : ℝ) (ht : t < (1 + √(y : ℝ)) ^ 2) : Tendsto (fun n ↦ #{j | t <
    (isHermitian_sampleCovarianceCompanion (bulkCorner a r (max (p n - r) 1) n)).eigenvalues₀ j})
      atTop atTop
  iso (r : ℕ) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) : Tendsto (fun n ↦ (spikeRows a r n)ᴴ *
    (sampleCovarianceCompanion (bulkCorner a r (max (p n - r) 1) n) - (t : ℂ) • 1)⁻¹ *
      spikeRows a r n) atTop (𝓝 (((marchenkoPasturCompanion y t : ℝ) : ℂ) • 1))

/-- The eigenvalues of the companions converge, for spikes ordered by their limits. -/
private lemma IsGoodArray.tendsto_eigenvalues₀_spikedCompanion (ha : IsGoodArray y p a)
    (hanti : Antitone fun i : Fin r ↦ y.marchenkoPasturSpikeLimit (τ i)) (j : Fin r) {μ : ℕ → ℝ}
    (hμ : ∀ᶠ n in atTop, ∃ h : j < Fintype.card (Fin n),
      (isHermitian_spikedCompanion τ a r (max (p n - r) 1) n).eigenvalues₀ ⟨j, h⟩ = μ n) :
    Tendsto μ atTop (𝓝 (y.marchenkoPasturSpikeLimit (τ j))) :=
  tendsto_eigenvalues₀_of_tendsto_resolvent_of_antitone (θ := fun i : Fin r ↦ max (τ i) 0) _ _
    (ha.edge r) (ha.iso r)
    (fun _ _ ↦ one_add_max_zero_mul_marchenkoPasturCompanion_neg)
    (fun _ _ ↦ one_add_max_zero_mul_marchenkoPasturCompanion_pos)
    hanti (y.one_add_sqrt_sq_le_marchenkoPasturSpikeLimit (τ j))
    (fun _ t ht ↦ (ha.bulk r t ht).eventually_gt_atTop _) hμ

/-- The eigenvalues of the spiked sample covariances converge. -/
private lemma IsGoodArray.tendsto_eigenvalues₀ (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn (y.marchenkoPasturSpikeLimit ∘ τ) (Set.Iio r))
    (j : ℕ) :
    Tendsto (fun n ↦ if h : j < Fintype.card (Fin (p n)) then
      (isHermitian_sampleCovariance (spikedCorner τ a (p n) n)).eigenvalues₀ ⟨j, h⟩ else 0)
      atTop (𝓝 (y.marchenkoPasturSpikeLimit (τ j))) := by
  -- Treat the coordinate `j` as a spike, possibly equal to `1`.
  set R := max r (j + 1)
  have hjR : j < R := by omega
  refine ha.tendsto_eigenvalues₀_spikedCompanion (r := R) (fun i i' h ↦ ?_) ⟨j, hjR⟩ ?_
  · rcases lt_or_ge (i' : ℕ) r with hi' | hi'
    · exact hanti (Set.mem_Iio.2 ((Fin.le_def.1 h).trans_lt hi')) hi' h
    · exact (marchenkoPasturSpikeLimit_eq_one_add_sqrt_sq hτ hi').trans_le
        (y.one_add_sqrt_sq_le_marchenkoPasturSpikeLimit _)
  filter_upwards [ha.size R, eventually_gt_atTop j] with n hpn hn
  have hjp : j < Fintype.card (Fin (p n)) := by rw [Fintype.card_fin]; omega
  have hj : j < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  refine ⟨hj, ?_⟩
  rw [dite_eq_left hjp, eigenvalues₀_sampleCovariance_eq_dite, dite_eq_left hj,
    IsHermitian.eigenvalues₀_congr
      (companion_spikedCorner (fun i hi ↦ hτ i ((le_max_left _ _).trans hi)) a hpn n) _
      (isHermitian_spikedCompanion τ a R _ _)]

/-- The limiting squared overlap in terms of the derivative of the companion transform. -/
private lemma sqrt_mul_self_mul_inv_div_eq {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) :
    √ℓ * √ℓ * ((ℓ * (1 + y / (ℓ - 1)))⁻¹ / (max ℓ 0 ^ 2 *
      deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))))) =
        (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) := by
  have hℓ0 : 0 < ℓ := by linarith [Real.sqrt_nonneg (y : ℝ)]
  rw [← inv_mul_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ,
    Real.mul_self_sqrt hℓ0.le, max_eq_left hℓ0.le]
  simp only [div_eq_mul_inv, mul_inv, sq]
  field_simp

/-- The entries of the spectral projectors of the spiked sample covariances converge. -/
private lemma IsGoodArray.tendsto_cfc_indicator_apply (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) {O : Set ℝ}
    (hO : O ∈ 𝓝 (ℓ * (1 + y / (ℓ - 1)))) (hOb : ∀ t ∈ closure O, (1 + √(y : ℝ)) ^ 2 < t)
    (hOτ : ∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ closure O → τ i = ℓ) (i j : ℕ) :
    Tendsto (fun n ↦ if h : i < p n ∧ j < p n then cfc (O.indicator 1)
      (sampleCovariance (spikedCorner τ a (p n) n)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) atTop
      (𝓝 (if i = j ∧ τ i = ℓ then
        (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : ℂ) else 0)) := by
  have hO0 : (0 : ℝ) ∉ O := fun h ↦ ((sq_nonneg _).trans_lt (hOb 0 (subset_closure h))).false
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  -- Treat the coordinates `i` and `j` as spikes, possibly equal to `1`.
  set R := max r (max i j + 1)
  have hτR (k : ℕ) (hk : R ≤ k) : τ k = 1 := hτ k ((le_max_left _ _).trans hk)
  have hiR : i < R := by omega
  have hjR : j < R := by omega
  have hlim (ℓ' : ℝ) : y.marchenkoPasturSpikeLimit ℓ' = ℓ * (1 + y / (ℓ - 1)) ↔ ℓ' = ℓ := by
    rw [← NNReal.marchenkoPasturSpikeLimit_inj hℓ, NNReal.marchenkoPasturSpikeLimit_of_lt hℓ]
  have hOρ (i : Fin R) (hi : y.marchenkoPasturSpikeLimit (τ i) ∈ closure O) :
      y.marchenkoPasturSpikeLimit (τ i) = ℓ * (1 + y / (ℓ - 1)) := by
    have hτi := NNReal.one_add_sqrt_sq_lt_marchenkoPasturSpikeLimit_iff.1 (hOb _ hi)
    exact (hlim _).2 (hOτ i hτi (NNReal.marchenkoPasturSpikeLimit_of_lt hτi ▸ hi))
  have h := tendsto_conjTranspose_mul_cfc_indicator_mul_of_tendsto_resolvent
    (θ := fun i : Fin R ↦ max (τ i) 0) (fun n ↦ isHermitian_sampleCovarianceCompanion _)
    (ha.edge R) (ha.iso R)
    (fun _ _ ↦ one_add_max_zero_mul_marchenkoPasturCompanion_neg)
    (fun _ _ ↦ one_add_max_zero_mul_marchenkoPasturCompanion_pos)
    (hasDerivAt_marchenkoPasturCompanion_of_lt hψ).differentiableAt.hasDerivAt hO hOb hOρ
    (continuousAt_inv₀ (pos_of_one_add_sqrt_sq_lt hψ).ne')
  have hent := (tendsto_iff_tendsto_apply.1 h ⟨i, hiR⟩ ⟨j, hjR⟩).const_mul
    ((√(τ i) * √(τ j) : ℝ) : ℂ)
  convert hent.congr' ?_ using 2
  · rw [diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · by_cases hτi : τ i = ℓ
      · simp only [hτi, (hlim ℓ).2 rfl, and_self, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_mul, sqrt_mul_self_mul_inv_div_eq hℓ]
      · simp only [hτi, hlim, and_false, ↓reduceIte, mul_zero]
    · simp only [hij, false_and, Fin.mk.injEq, ↓reduceIte, mul_zero]
  · filter_upwards [ha.size R] with n hpn
    rw [dite_eq_left ⟨by omega, by omega⟩]
    exact (cfc_indicator_sampleCovariance_spikedCorner_apply hτR a hpn n hO0 (i := ⟨i, hiR⟩)
      (j := ⟨j, hjR⟩) rfl rfl).symm

/-! ### Almost-sure limits -/

section RCLike

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace Ω]
  {P : Measure Ω} {K : ℝ≥0} {x : ℕ × ℕ → Ω → 𝕜} {ν : Measure 𝕜}

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The canonical embedding into `ℂ` commutes with forming the spiked sample covariance. -/
private lemma sampleCovariance_spikedCorner_toComplexStarAlgHom (τ : ℕ → ℝ) (a : ℕ × ℕ → 𝕜)
    (p n : ℕ) : sampleCovariance (spikedCorner τ (fun ij ↦ toComplexStarAlgHom 𝕜 (a ij)) p n) =
      (sampleCovariance (spikedCorner τ a p n)).map (toComplexStarAlgHom 𝕜) := by
  simp only [spikedCorner, ← sampleCovariance_map_mul_of,
    diagonal_map (map_zero (toComplexStarAlgHom 𝕜)), ← RCLike.algebraMap_eq_ofReal,
    AlgHomClass.commutes]

/-- The images of the sample arrays in `ℂ` are almost surely good. -/
private lemma ae_isGoodArray_toComplexStarAlgHom (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, IsGoodArray y p fun ij ↦ toComplexStarAlgHom 𝕜 (x ij ω) := by
  have hf := (isometry_toComplexStarAlgHom 𝕜).continuous.measurable
  let z ij ω := toComplexStarAlgHom 𝕜 (x ij ω)
  replace hsub ij : IsSubgaussianVector (z ij) K P := ((hx ij).isSubgaussianVector_id_iff.1
    (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 hsub)).toComplexStarAlgHom_comp
  replace hx ij : HasLaw (z ij) (ν.map (toComplexStarAlgHom 𝕜)) P :=
    (hasLaw_map hf.aemeasurable).fun_comp (hx ij)
  replace hindep : iIndepFun z P := hindep.comp (fun _ ↦ _) fun _ ↦ hf
  replace hvar := (integral_comp_norm_map_toComplexStarAlgHom ν (· ^ 2)).trans hvar
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have hν := (hx (0, 0)).isSubgaussianVector_id_iff.2 (hsub (0, 0))
  have hy' : (0 : ℝ) < y := NNReal.coe_pos.2 hy
  have hinj (r : ℕ) : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  have hq (r : ℕ) := hp.natCast_max_sub_one_div tendsto_id r
  have (r n : ℕ) : NeZero (max (p n - r) 1) := ⟨by omega⟩
  filter_upwards [ae_all_iff.2 fun r ↦ ae_forall_eventually_eigenvalues_sampleCovarianceCompanion_lt
      (x := fun ij ↦ z (ij.1 + r, ij.2)) (fun ij ↦ hx _) (hindep.precomp (hinj r))
        hν.integral_eq_zero hvar (hν.memLp 4) (hq r),
    ae_all_iff.2 fun r ↦ marchenkoPastur_ae (x := fun ij ↦ z (ij.1 + r, ij.2)) (fun ij ↦ hx _)
      (hindep.precomp (hinj r)) hν.integral_eq_zero hvar hy (hq r),
    ae_all_iff.2 fun r ↦
      ae_forall_tendsto_conjTranspose_mul_inv_sampleCovarianceCompanion_sub_smul_one_mul (r := r)
        hx hindep hvar hsub (hq r)] with ω hedge hbulk hiso
  have hptop (r : ℕ) : Tendsto (fun n ↦ Fintype.card (Fin (max (p n - r) 1))) atTop atTop := by
    simpa only [Fintype.card_fin] using (hq r).atTop_of_natCast_div hy' tendsto_id
  refine ⟨(hp.atTop_of_natCast_div hy' tendsto_id).eventually_max_sub_one_add_eq,
    hedge, fun r t ht ↦ ?_, hiso⟩
  -- Count at a nonnegative level, where the companion has equally many eigenvalues.
  refine tendsto_atTop_mono (fun n ↦ ?_) ((hbulk r).card_lt_eigenvalues₀_atTop_of_spectralMeasure
    (one_add_sqrt_sq_mem_support_marchenkoPastur y) (hptop r)
      (max_lt ht (by positivity : (0 : ℝ) < (1 + √(y : ℝ)) ^ 2)))
  exact (card_lt_eigenvalues₀_sampleCovariance _ (le_max_right t 0)).trans_le
    (card_le_card (monotone_filter_right _ fun _ _ h ↦ (le_max_left t 0).trans_lt h))

/-- **The largest eigenvalues of a sample covariance with finitely many spikes** (Baik–Silverstein;
Benaych-Georges–Nadakuditi). Let the entries of an array indexed by `ℕ × ℕ` be independent real or
complex variables with a common law `ν` of unit second absolute moment that is sub-Gaussian in every
direction, for instance real or proper complex Gaussian. Let `p(n) / n → y > 0`, let `Xₙ` be the
top-left `p(n) × n` corner and `Tₙ = diag(τ₀, …, τ_{p(n) - 1})`, where `τ₀, …, τ_{r - 1}` are the
spikes and `τᵢ = 1` for `i ≥ r`. Let the limits `y.marchenkoPasturSpikeLimit τᵢ` be nonincreasing in
`i < r`, that is, let the spikes above `1 + √y` come first and in nonincreasing order; the other
spikes may follow in any order. This holds if `τ₀ ≥ ⋯ ≥ τ_{r - 1}`, by
`NNReal.monotone_marchenkoPasturSpikeLimit`. Then almost surely, for every `j`, the
`j`-th largest eigenvalue of `Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` tends to `τⱼ (1 + y / (τⱼ - 1))` if
`τⱼ > 1 + √y` and to the Marchenko–Pastur edge `(1 + √y)²` if `τⱼ ≤ 1 + √y`. Eigenvalues are counted
from `j = 0` and with multiplicity, and spikes may be repeated. A negative `τᵢ` acts as the variance
`0`. The `j`-th largest eigenvalue is read as `0` for the finitely many `n` with `p(n) ≤ j`. -/
theorem ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn (y.marchenkoPasturSpikeLimit ∘ τ) (Set.Iio r)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n ↦ if h : j < Fintype.card (Fin (p n)) then
      (isHermitian_sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
        Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues₀ ⟨j, h⟩ else 0) atTop
        (𝓝 (if 1 + √(y : ℝ) < τ j then τ j * (1 + y / (τ j - 1)) else (1 + √(y : ℝ)) ^ 2)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with ω hω j
  rw [← NNReal.marchenkoPasturSpikeLimit_def]
  refine (hω.tendsto_eigenvalues₀ hτ hanti j).congr fun n ↦ dite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  have hS := sampleCovariance_spikedCorner_toComplexStarAlgHom τ (fun ij ↦ x ij ω) (p n) n
  have hS' := hS ▸ isHermitian_sampleCovariance _
  rw [IsHermitian.eigenvalues₀_congr hS _ hS',
    (isHermitian_sampleCovariance _).eigenvalues₀_map_starAlgHom]

/-- **The spectral projectors of a sample covariance with finitely many spikes**
(Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul`, except that the
spikes need not be ordered, the following holds almost surely. Let `ℓ > 1 + √y` and let `O` be a
neighbourhood of the outlier `ℓ (1 + y / (ℓ - 1))` whose closure lies above the edge `(1 + √y)²` and
contains the outlier of no spike `τᵢ > 1 + √y` other than `ℓ`. For the largest spike this can be a
half-line `[c, ∞)`. Then the spectral projector on `O` of the sample covariance, compressed to
finitely many coordinates, tends to `(1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))` times the projector on
the coordinates `i` with `τᵢ = ℓ`. The entry at `(i, j)` is read as `0` for the finitely many `n`
with `p(n) ≤ i` or `p(n) ≤ j`. -/
theorem ae_tendsto_cfc_indicator_sampleCovariance_diagonal_sqrt_mul_apply
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hτ : ∀ i, r ≤ i → τ i = 1) :
    ∀ᵐ ω ∂P, ∀ ℓ : ℝ, 1 + √(y : ℝ) < ℓ → ∀ O ∈ 𝓝 (ℓ * (1 + y / (ℓ - 1))),
      (∀ t ∈ closure O, (1 + √(y : ℝ)) ^ 2 < t) →
      (∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ closure O → τ i = ℓ) →
      ∀ i j : ℕ, Tendsto (fun n ↦ if h : i < p n ∧ j < p n then cfc (O.indicator 1)
        (sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
          Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) atTop
        (𝓝 (if i = j ∧ τ i = ℓ then
          (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with
    ω hω ℓ hℓ O hO hOb hOτ i j
  refine (isometry_toComplexStarAlgHom 𝕜).isEmbedding.tendsto_nhds_iff.2 ?_
  have h := hω.tendsto_cfc_indicator_apply hτ hℓ hO hOb hOτ i j
  have hlim : toComplexStarAlgHom 𝕜 (if i = j ∧ τ i = ℓ then
      (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0) = if i = j ∧ τ i = ℓ then
        (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : ℂ) else 0 := by
    rw [apply_ite (toComplexStarAlgHom 𝕜), map_zero, ← RCLike.algebraMap_eq_ofReal,
      AlgHomClass.commutes, Complex.coe_algebraMap]
  refine hlim ▸ h.congr fun n ↦ ?_
  simp only [Function.comp_apply, apply_dite (toComplexStarAlgHom 𝕜), map_zero,
    sampleCovariance_spikedCorner_toComplexStarAlgHom τ (fun ij ↦ x ij ω),
    cfc_map_starAlgHom, map_apply]

/-- **The eigenvectors of a sample covariance with finitely many spikes** (Paul;
Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul`, the following
holds almost surely. Let `τⱼ > 1 + √y` be a spike different from all the others, and let `e n` be
vectors which, for all large `n`, are unit eigenvectors of `Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` for its
`j`-th largest eigenvalue. Then the squared overlap `‖e n k‖ ^ 2` with the `k`-th population
eigenvector, read as `0` for the finitely many `n` with `p(n) ≤ k`, tends to
`(1 - y / (τⱼ - 1)²) / (1 + y / (τⱼ - 1))` if `k = j` and to `0` if `k ≠ j`. -/
theorem ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_sqrt_mul
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn (y.marchenkoPasturSpikeLimit ∘ τ) (Set.Iio r)) :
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
  filter_upwards [ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul hx hindep hvar hsub hy
      hp hτ hanti,
    ae_tendsto_cfc_indicator_sampleCovariance_diagonal_sqrt_mul_apply hx hindep hvar hsub hy hp hτ]
    with ω hlam hproj j hj hsimple e he he₁ k
  obtain ⟨c, d, hO, hOb, hOτ⟩ := exists_Icc_mem_nhds_marchenkoPasturSpikeLimit hτ hj hsimple
  have hlim := NNReal.marchenkoPasturSpikeLimit_of_lt hj
  have h := (RCLike.continuous_re.tendsto _).comp (hproj (τ j) hj (Set.Icc c d) (hlim ▸ hO)
    (by rwa [isClosed_Icc.closure_eq]) (fun i hi hiO ↦ congrArg τ (hOτ i (by
      rwa [NNReal.marchenkoPasturSpikeLimit_of_lt hi, ← isClosed_Icc.closure_eq]))) k k)
  -- Eventually the eigenvalue with index `j` lies in the window, and its two neighbours do not.
  have hlam' (i : ℕ) := y.marchenkoPasturSpikeLimit_def (τ i) ▸ hlam i
  have hout (i : ℕ) (hi : i ≠ j) := (hlam' i).eventually
    (isClosed_Icc.isOpen_compl.mem_nhds (mt (hOτ i) hi))
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [(hlam' j).eventually hO, hout (j + 1) j.succ_ne_self,
      eventually_imp_distrib_left.2 (hout (j - 1)), he, he₁] with n hjO hj₁ hj₂ ⟨hjn, hen⟩ hen₁
    rw [dite_eq_left hjn] at hjO
    have hP := (isHermitian_sampleCovariance _).cfc_indicator_eq_vecMulVec_of_ordConnected
      Set.ordConnected_Icc hjO (fun m hm hmO ↦ ?_) hen₁ hen
    · by_cases hk : k < p n
      · simp only [Function.comp_apply, hP, hk, and_self, ↓reduceDIte, vecMulVec_apply,
          Pi.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      · simp [hk]
    · simp only at hm
      rcases hm with rfl | hm
      · exact hj₂ (by omega) (by rwa [Nat.add_sub_cancel, dite_eq_left m.isLt])
      · exact hj₁ (by rwa [← hm, dite_eq_left m.isLt])
  · rcases eq_or_ne k j with rfl | hkj
    · simp only [and_self, ↓reduceIte, RCLike.ofReal_re]
    · simp [hkj, mt (hsimple k) hkj]

end RCLike

end TauCeti.Probability
