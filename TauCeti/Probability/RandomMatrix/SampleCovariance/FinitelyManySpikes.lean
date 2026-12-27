/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.SpectralProjector
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvalues
import TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector
import TauCeti.Analysis.Matrix.SampleCovariance.Companion
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
import TauCeti.Probability.Distributions.MarchenkoPastur.Spike
import TauCeti.Probability.Moments.SubGaussian.Vector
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
the projector on the coordinates of the spikes that create it. This covers repeated spikes, for
which the individual eigenvectors have no limiting overlaps.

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
      (strictMonoOn_mul_one_add_div_sub_one y).monotoneOn hℓ hℓ' h
  · exact (ite_eq_right hℓ).trans_le (edge_le_spikeLimit y ℓ')

private lemma spikeLimit_eq_iff {ℓ ℓ' : ℝ} (hℓ' : 1 + √(y : ℝ) < ℓ') :
    spikeLimit y ℓ = spikeLimit y ℓ' ↔ ℓ = ℓ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hℓ : 1 + √(y : ℝ) < ℓ := edge_lt_spikeLimit_iff.1 (h ▸ edge_lt_spikeLimit_iff.2 hℓ')
  simp only [spikeLimit, hℓ, hℓ', ↓reduceIte] at h
  exact (strictMonoOn_mul_one_add_div_sub_one y).injOn hℓ hℓ' h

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

private lemma ofReal_inv_sqrt_mul_self (n : ℕ) :
    (((√n)⁻¹ : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = ((1 / n : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg, one_div]

/-- The companion of the spiked data matrix is a finite-rank perturbation of the companion of the
rows without a spike. -/
private lemma companion_spikedCorner (hτ : ∀ i, r ≤ i → τ i = 1) (a : ℕ × ℕ → ℂ) {p s : ℕ}
    (hp : s + r = p) (n : ℕ) :
    (1 / (Fintype.card (Fin n) : ℝ)) • ((spikedCorner τ a p n)ᴴ * spikedCorner τ a p n) =
      spikedCompanion τ a r s n := by
  subst hp
  ext j k
  have hentry (i : ℕ) : star (((√(τ i) : ℝ) : ℂ) * a (i, j)) * (((√(τ i) : ℝ) : ℂ) * a (i, k)) =
      ((max (τ i) 0 : ℝ) : ℂ) * (star (a (i, j)) * a (i, k)) := by
    rw [← Real.mul_self_sqrt (le_max_right (τ i) 0), star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul]
    have h : √(max (τ i) 0) = √(τ i) := by
      rcases le_total (τ i) 0 with h | h
      · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
      · rw [max_eq_left h]
    rw [h]
    ring
  have hsum := Finset.sum_range_add
    (fun i ↦ ((max (τ i) 0 : ℝ) : ℂ) * (star (a (i, j)) * a (i, k))) r s
  have hbulk (i : ℕ) : ((max (τ (r + i)) 0 : ℝ) : ℂ) * (star (a (r + i, j)) * a (r + i, k)) =
      star (a (i + r, j)) * a (i + r, k) := by
    rw [hτ _ (Nat.le_add_right r i), max_eq_left zero_le_one, Complex.ofReal_one, one_mul,
      Nat.add_comm r i]
  simp only [hbulk] at hsum
  rw [Finset.sum_range, Finset.sum_range, Finset.sum_range, Nat.add_comm r s] at hsum
  have hL : ((spikedCorner τ a (s + r) n)ᴴ * spikedCorner τ a (s + r) n) j k =
      ∑ i : Fin (s + r), ((max (τ i) 0 : ℝ) : ℂ) * (star (a (i, j)) * a (i, k)) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [conjTranspose_apply, spikedCorner_apply, spikedCorner_apply,
        RCLike.ofReal_eq_complex_ofReal, hentry]
  rw [Matrix.smul_apply, hL, hsum, spikedCompanion, bulkCompanion, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, add_comm, smul_add]
  congr 1
  rw [Fintype.card_fin, Complex.real_smul, ← ofReal_inv_sqrt_mul_self, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_diagonal, conjTranspose_apply, of_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- The entries of a spectral projector of the spiked sample covariance at the first coordinates in
terms of the functional calculus of its companion. -/
private lemma cfc_indicator_sampleCovariance_spikedCorner_apply (hτ : ∀ i, r ≤ i → τ i = 1)
    (a : ℕ × ℕ → ℂ) {p s : ℕ} (hp : s + r = p) (n : ℕ) {O : Set ℝ} (hO : 0 ∉ O) {i j : Fin r}
    {i' j' : Fin p} (hi : (i' : ℕ) = i) (hj : (j' : ℕ) = j) :
    cfc (O.indicator 1) (sampleCovariance (spikedCorner τ a p n)) i' j' =
      ((√(τ i) * √(τ j) : ℝ) : ℂ) * ((spikeRows a r n)ᴴ *
        cfc (O.indicator (·⁻¹)) (spikedCompanion τ a r s n) * spikeRows a r n) i j := by
  rw [cfc_indicator_sampleCovariance _ hO, companion_spikedCorner hτ a hp]
  have hentry : ((√(τ i) * √(τ j) : ℝ) : ℂ) * ((spikeRows a r n)ᴴ *
        cfc (O.indicator (·⁻¹)) (spikedCompanion τ a r s n) * spikeRows a r n) i j =
      ∑ k, ∑ l, ((√(τ i) * √(τ j) : ℝ) : ℂ) * (star (spikeRows a r n l i) *
        cfc (O.indicator (·⁻¹)) (spikedCompanion τ a r s n) l k * spikeRows a r n k j) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  have hentry' (M : Matrix (Fin n) (Fin n) ℂ) :
      (spikedCorner τ a p n * M * (spikedCorner τ a p n)ᴴ) i' j' =
        ∑ k, ∑ l, spikedCorner τ a p n i' l * M l k * star (spikedCorner τ a p n j' k) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [hentry, Matrix.smul_apply, hentry', Fintype.card_fin, Complex.real_smul,
    ← ofReal_inv_sqrt_mul_self]
  simp only [spikedCorner_apply, of_apply, RCLike.ofReal_eq_complex_ofReal, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum, hi, hj,
    Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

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

/-- The eigenvalues of the companions with sizes `n + 1` converge. -/
private lemma IsGoodArray.tendsto_eigenvalues₀_spikedCompanion (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) (j : ℕ)
    {k : ∀ n, Fin (Fintype.card (Fin (n + 1)))} (hk : ∀ᶠ n in atTop, (k n : ℕ) = j) :
    Tendsto (fun n ↦ (isHermitian_spikedCompanion τ a r (max (p (n + 1) - r) 1)
      (n + 1)).eigenvalues₀ (k n)) atTop (𝓝 (spikeLimit y (τ j))) := by
  have hshift := tendsto_add_atTop_nat 1
  have hH (n : ℕ) := isHermitian_bulkCompanion a r (max (p (n + 1) - r) 1) (n + 1)
  have hB (n : ℕ) := isHermitian_spikedCompanion τ a r (max (p (n + 1) - r) 1) (n + 1)
  have hedge (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) := hshift.eventually (ha.edge r t ht)
  have hbulk (t : ℝ) (ht : t < (1 + √(y : ℝ)) ^ 2) := (ha.bulk r t ht).comp hshift
  have hiso (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) := (ha.iso r t ht).comp hshift
  have hneg (i : Fin r) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : t < spikeLimit y (τ i)) :=
    secular_neg_of_lt_spikeLimit ht h
  have hpos (i : Fin r) (t : ℝ) (ht : (1 + √(y : ℝ)) ^ 2 < t) (h : spikeLimit y (τ i) < t) :=
    secular_pos_of_spikeLimit_lt ht h
  rcases lt_or_ge j r with hj | hj
  · rw [← max_eq_left (edge_le_spikeLimit y (τ j))]
    exact tendsto_eigenvalues₀_max_of_tendsto_resolvent hH hB hedge hiso hneg hpos hbulk
      (fun i i' h ↦ monotone_spikeLimit y (hanti i.isLt i'.isLt h)) ⟨j, hj⟩ hk
  · have h1 : spikeLimit y (τ j) = (1 + √(y : ℝ)) ^ 2 := by
      rw [hτ j hj]
      exact ite_eq_right (by linarith [Real.sqrt_nonneg (y : ℝ)])
    rw [h1]
    exact tendsto_eigenvalues₀_edge_of_tendsto_resolvent hH hB hedge hiso hneg hpos hbulk
      ((Finset.card_le_univ _).trans ((Fintype.card_fin r).trans_le hj)) hk

/-- The eigenvalues of the spiked sample covariances converge. -/
private lemma IsGoodArray.tendsto_eigenvalues₀ (ha : IsGoodArray y p a)
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) (j : ℕ)
    {i : ∀ n, Fin (Fintype.card (Fin (p n)))} (hi : ∀ᶠ n in atTop, (i n : ℕ) = j) :
    Tendsto (fun n ↦ (isHermitian_sampleCovariance (spikedCorner τ a (p n) n)).eigenvalues₀ (i n))
      atTop (𝓝 (spikeLimit y (τ j))) := by
  have hshift := tendsto_add_atTop_nat 1
  let k (n : ℕ) : Fin (Fintype.card (Fin (n + 1))) :=
    Fin.cast (Fintype.card_fin _).symm (Fin.ofNat (n + 1) j)
  have hk : ∀ᶠ n in atTop, (k n : ℕ) = j :=
    (eventually_ge_atTop j).mono fun n hn ↦ Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (ha.tendsto_eigenvalues₀_spikedCompanion hτ hanti j hk).congr' ?_
  filter_upwards [hk, hshift.eventually hi, hshift.eventually (ha.size r)] with n hkn hin hpn
  have hC : ((1 / (Fintype.card (Fin (n + 1)) : ℝ)) • ((spikedCorner τ a (p (n + 1)) (n + 1))ᴴ *
      spikedCorner τ a (p (n + 1)) (n + 1))).IsHermitian := by
    rw [companion_spikedCorner hτ a hpn]
    exact isHermitian_spikedCompanion τ a r _ _
  have hlt : (i (n + 1) : ℕ) < Fintype.card (Fin (n + 1)) := by
    rw [hin, ← hkn]
    exact (k n).isLt
  rw [eigenvalues₀_sampleCovariance_eq_dite _ hC, dite_eq_left hlt,
    IsHermitian.eigenvalues₀_congr (companion_spikedCorner hτ a hpn (n + 1)) hC
      (isHermitian_spikedCompanion τ a r _ _)]
  exact congrArg _ (Fin.ext (hkn.trans hin.symm))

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
    (hOτ : ∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ O → τ i = ℓ) {i j : ℕ}
    {i' j' : ∀ n, Fin (p n)} (hi : ∀ᶠ n in atTop, (i' n : ℕ) = i)
    (hj : ∀ᶠ n in atTop, (j' n : ℕ) = j) :
    Tendsto (fun n ↦ cfc (O.indicator 1) (sampleCovariance (spikedCorner τ a (p n) n))
      (i' n) (j' n)) atTop (𝓝 (if i = j ∧ τ i = ℓ then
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
  · filter_upwards [ha.size R, hi, hj] with n hpn hin hjn
    exact (cfc_indicator_sampleCovariance_spikedCorner_apply hτR a hpn n hO0 (i := ⟨i, hiR⟩)
      (j := ⟨j, hjR⟩) hin hjn).symm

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
  have hmean : ∫ z, z ∂ν = 0 := (hx (0, 0)).integral_eq.symm.trans (hsub (0, 0)).integral_eq_zero
  have h4 : MemLp id 4 ν := by
    rw [← (hx (0, 0)).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hx (0, 0)).aemeasurable]
    exact (hsub (0, 0)).memLp 4
  have hinj (r : ℕ) : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  have hq (r : ℕ) := eventually_max_sub_add_eq_and_tendsto_div (y := y) (by exact_mod_cast hy) hp r
  have (r n : ℕ) : NeZero (max (p n - r) 1) := ⟨by omega⟩
  filter_upwards [ae_all_iff.2 fun r ↦ ae_tendsto_iSup_eigenvalues_companion
      (x := fun ij ↦ x (ij.1 + r, ij.2)) (fun ij ↦ hx _) (hindep.precomp (hinj r)) hmean hvar h4 hy
        (hq r).2,
    ae_all_iff.2 fun r ↦ marchenkoPastur_ae (x := fun ij ↦ x (ij.1 + r, ij.2)) (fun ij ↦ hx _)
      (hindep.precomp (hinj r)) hmean hvar hy (hq r).2,
    ae_all_iff.2 fun r ↦ ae_forall_tendsto_conjTranspose_mul_inv_companion_sub_smul_one_mul
      (r := r) hx hindep hvar hsub hy (hq r).2,
    ae_forall_tendsto_sum_norm_sq_row hx hindep hvar] with ω hedge hbulk hiso hnorm
  have hptop (r : ℕ) : Tendsto (fun n ↦ Fintype.card (Fin (max (p n - r) 1))) atTop atTop := by
    simp only [Fintype.card_fin]
    refine tendsto_natCast_atTop_iff.1 (((hq r).2.pos_mul_atTop (by exact_mod_cast hy)
      tendsto_natCast_atTop_atTop).congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  refine ⟨fun r ↦ (hq r).1, fun r t ht ↦ ?_, fun r t ht ↦ ?_, fun r t ht ↦ hiso r t ht,
    fun r ↦ eventually_all.2 fun i ↦ (hnorm i).eventually (ge_mem_nhds one_lt_two)⟩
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

/-! ### Isolating a simple spike -/

section SimpleSpike

variable {𝕜 : Type*} [RCLike 𝕜] {S : ∀ n, Matrix (Fin (p n)) (Fin (p n)) 𝕜} {j : ℕ}

/-- The limit of a simple supercritical spike has a compact neighbourhood above the edge which does
not contain the limits of the other spikes. -/
private lemma exists_compact_nhds_spikeLimit (hτ : ∀ i, r ≤ i → τ i = 1)
    (hj : 1 + √(y : ℝ) < τ j) (hsimple : ∀ i, τ i = τ j → i = j) :
    ∃ O ∈ 𝓝 (spikeLimit y (τ j)), IsCompact O ∧ O.OrdConnected ∧
      (∀ t ∈ O, (1 + √(y : ℝ)) ^ 2 < t) ∧ ∀ i, spikeLimit y (τ i) ∈ O → i = j := by
  set F : Set ℝ :=
    (fun i ↦ spikeLimit y (τ i)) '' {i | i < r ∧ i ≠ j} ∪ Set.Iic ((1 + √(y : ℝ)) ^ 2)
  have hF : IsClosed F :=
    (((Set.finite_Iio r).inter_of_left {i | i ≠ j}).image _).isClosed.union isClosed_Iic
  have hjF : spikeLimit y (τ j) ∉ F := by
    rintro (⟨i, ⟨_, hij⟩, hi⟩ | h)
    · exact hij (hsimple i ((spikeLimit_eq_iff hj).1 hi))
    · exact (edge_lt_spikeLimit_iff.2 hj).not_ge h
  obtain ⟨δ, hδ, hδF⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hF.isOpen_compl.mem_nhds hjF)
  refine ⟨_, Metric.closedBall_mem_nhds _ hδ, isCompact_closedBall _ _, ?_, fun t ht ↦ ?_,
    fun i hi ↦ ?_⟩
  · rw [Real.closedBall_eq_Icc]
    exact Set.ordConnected_Icc
  · exact not_le.1 fun h ↦ hδF ht (Or.inr h)
  · by_contra hij
    rcases lt_or_ge i r with hir | hir
    · exact hδF hi (Or.inl ⟨i, ⟨hir, hij⟩, rfl⟩)
    · refine hδF hi (Or.inr ?_)
      rw [hτ i hir, Set.mem_Iic, spikeLimit, ite_eq_right
        (by linarith [Real.sqrt_nonneg (y : ℝ)])]

/-- If the ordered eigenvalues converge to the limits of the spikes, then a neighbourhood which
isolates the limit of the `j`-th spike eventually contains no eigenvalue of index other than
`j`. -/
private lemma eventually_forall_eigenvalues₀_mem_imp [∀ n, NeZero (p n)]
    (hS : ∀ n, (S n).IsHermitian) (hptop : Tendsto p atTop atTop) (hτ : ∀ i, r ≤ i → τ i = 1)
    (hanti : AntitoneOn τ (Set.Iio r))
    (hlam : ∀ (j : ℕ) (i : ∀ n, Fin (Fintype.card (Fin (p n)))), (∀ᶠ n in atTop, (i n : ℕ) = j) →
      Tendsto (fun n ↦ (hS n).eigenvalues₀ (i n)) atTop (𝓝 (spikeLimit y (τ j))))
    (hj : 1 + √(y : ℝ) < τ j) {O : Set ℝ} (hOc : IsClosed O) (hO : O.OrdConnected)
    (hOj : O ∈ 𝓝 (spikeLimit y (τ j))) (hOτ : ∀ i, spikeLimit y (τ i) ∈ O → i = j) :
    ∀ᶠ n in atTop, ∀ m, (hS n).eigenvalues₀ m ∈ O → (m : ℕ) = j := by
  let k (i n : ℕ) : Fin (Fintype.card (Fin (p n))) :=
    Fin.cast (Fintype.card_fin _).symm (Fin.ofNat (p n) i)
  have hk (i : ℕ) : ∀ᶠ n in atTop, (k i n : ℕ) = i :=
    (hptop.eventually_gt_atTop i).mono fun n hn ↦ Nat.mod_eq_of_lt hn
  have hout (i : ℕ) (hi : i ≠ j) : ∀ᶠ n in atTop, (hS n).eigenvalues₀ (k i n) ∉ O :=
    (hlam i _ (hk i)).eventually (hOc.isOpen_compl.mem_nhds fun h ↦ hi (hOτ i h))
  -- The next eigenvalue is eventually below that of index `j`.
  have hjr : j < r := by
    by_contra! h
    rw [hτ j h] at hj
    linarith [Real.sqrt_nonneg (y : ℝ)]
  have hnext : τ (j + 1) ≤ τ j := by
    rcases lt_or_ge (j + 1) r with h | h
    · exact hanti hjr h j.le_succ
    · rw [hτ _ h]
      linarith [Real.sqrt_nonneg (y : ℝ)]
  have hlt : spikeLimit y (τ (j + 1)) < spikeLimit y (τ j) :=
    (monotone_spikeLimit y hnext).lt_of_ne fun h ↦
      j.succ_ne_self (hOτ (j + 1) (h ▸ mem_of_mem_nhds hOj))
  filter_upwards [(eventually_all_finite (Set.finite_Iio j)).2 fun i hi ↦ (hout i hi.ne).and (hk i),
    hout (j + 1) j.succ_ne_self, hk (j + 1),
    (hlam j _ (hk j)).eventually hOj,
    (hlam (j + 1) _ (hk _)).eventually_lt (hlam j _ (hk j)) hlt] with n hbelow hnextO hkj1 hjO hltn
      m hm
  rcases lt_trichotomy (m : ℕ) j with h | h | h
  · obtain ⟨hmO, hkm⟩ := hbelow m h
    exact absurd (Fin.ext hkm.symm ▸ hm) hmO
  · exact h
  · -- The interval `O` would contain the next eigenvalue.
    have h1 : (hS n).eigenvalues₀ m ≤ (hS n).eigenvalues₀ (k (j + 1) n) :=
      (hS n).eigenvalues₀_antitone (Fin.le_def.2 (hkj1.trans_le h))
    exact absurd (hO.out hm hjO ⟨h1, hltn.le⟩) hnextO

/-- If the ordered eigenvalues and the spectral projectors at the coordinates converge, then so do
the squared coordinates of the unit eigenvectors of a simple supercritical spike. -/
private lemma tendsto_norm_sq_apply_of_tendsto_cfc_indicator (hS : ∀ n, (S n).IsHermitian)
    (hptop : Tendsto p atTop atTop) (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r))
    (hlam : ∀ (j : ℕ) (i : ∀ n, Fin (Fintype.card (Fin (p n)))), (∀ᶠ n in atTop, (i n : ℕ) = j) →
      Tendsto (fun n ↦ (hS n).eigenvalues₀ (i n)) atTop (𝓝 (spikeLimit y (τ j))))
    (hj : 1 + √(y : ℝ) < τ j) (hsimple : ∀ i, τ i = τ j → i = j) {k : ℕ} {k' : ∀ n, Fin (p n)}
    {c : ℝ} (hproj : ∀ O ∈ 𝓝 (τ j * (1 + y / (τ j - 1))), IsCompact O →
      (∀ t ∈ O, (1 + √(y : ℝ)) ^ 2 < t) →
      (∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ O → τ i = τ j) →
      Tendsto (fun n ↦ cfc (O.indicator 1) (S n) (k' n) (k' n)) atTop
        (𝓝 (if τ k = τ j then (c : 𝕜) else 0)))
    {i : ∀ n, Fin (Fintype.card (Fin (p n)))} (hi : ∀ᶠ n in atTop, (i n : ℕ) = j)
    {e : ∀ n, Fin (p n) → 𝕜}
    (he : ∀ᶠ n in atTop, S n *ᵥ e n = ((hS n).eigenvalues₀ (i n) : 𝕜) • e n)
    (he₁ : ∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) :
    Tendsto (fun n ↦ ‖e n (k' n)‖ ^ 2) atTop (𝓝 (if k = j then c else 0)) := by
  classical
  have (n : ℕ) : NeZero (p n) := ⟨(k' n).pos.ne'⟩
  obtain ⟨O, hO, hOc, hOo, hOb, hOτ⟩ := exists_compact_nhds_spikeLimit hτ hj hsimple
  have hψ : spikeLimit y (τ j) = τ j * (1 + y / (τ j - 1)) := ite_eq_left hj
  have h := hproj O (hψ ▸ hO) hOc hOb fun i hi hiO ↦
    congrArg τ (hOτ i (by rwa [spikeLimit, ite_eq_left hi]))
  have hkj : (if τ k = τ j then (c : 𝕜) else 0) = ((if k = j then c else 0 : ℝ) : 𝕜) := by
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj, mt (hsimple k) hkj]
  rw [hkj] at h
  refine (((RCLike.continuous_re.tendsto _).comp h).congr' ?_).trans_eq (by rw [RCLike.ofReal_re])
  filter_upwards [eventually_forall_eigenvalues₀_mem_imp hS hptop hτ hanti hlam hj hOc.isClosed hOo
    hO hOτ, (hlam j i hi).eventually hO, he, he₁] with n hn hin hen hen₁
  have hcard : #{m | (hS n).eigenvalues m ∈ O} ≤ 1 := by
    rw [← Fintype.card_subtype, (hS n).card_eigenvalues_eq_card_eigenvalues₀ (· ∈ O)]
    refine Finset.card_le_one.2 fun a ha b hb ↦ Fin.ext ?_
    rw [mem_filter_univ] at ha hb
    rw [hn a ha, hn b hb]
  have hnorm : ‖WithLp.toLp 2 (e n)‖ = 1 := by
    have h1 := EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 (e n))
    rw [hen₁, eq_comm, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have heig : (S n).toEuclideanLin (WithLp.toLp 2 (e n)) =
      ((hS n).eigenvalues₀ (i n) : 𝕜) • WithLp.toLp 2 (e n) := by
    rw [toLpLin_apply, hen, WithLp.toLp_smul]
  rw [Function.comp_apply, (hS n).cfc_indicator_eq_vecMulVec hnorm heig hin hcard, vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

end SimpleSpike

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
  set f := toComplexStarAlgHom 𝕜
  have hiso : Isometry f := isometry_toComplexStarAlgHom 𝕜
  have hf : Measurable f := hiso.continuous.measurable
  have hfn (z : 𝕜) : ‖f z‖ = ‖z‖ := hiso.norm_map_of_map_zero (map_zero f) z
  have hsub' (ij : ℕ × ℕ) : IsSubgaussianVector (x ij) K P :=
    isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦
      HasSubgaussianMGF.of_map (X := fun z ↦ RCLike.re (star u * z)) (hx ij).aemeasurable
        ((hx ij).map_eq.symm ▸ hsub u)
  exact ae_isGoodArray (x := fun ij ω ↦ f (x ij ω))
    (fun ij ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx ij)) (hindep.comp (fun _ ↦ f) fun _ ↦ hf)
    ((integral_comp_norm_map_toComplexStarAlgHom ν (· ^ 2)).trans hvar)
    (fun ij ↦ (hsub' ij).linearIsometry_comp ⟨f.toAlgHom.toLinearMap, hfn⟩) hy hp

/-- **The largest eigenvalues of a sample covariance with finitely many spikes** (Baik–Silverstein;
Benaych-Georges–Nadakuditi). Let the entries of an array indexed by `ℕ × ℕ` be independent real or
complex variables with a common law `ν` of unit second absolute moment that is sub-Gaussian in every
direction, for instance real or proper complex Gaussian. Let `p(n) / n → y > 0`, let `Xₙ` be the
top-left `p(n) × n` corner and `Tₙ = diag(τ₀, …, τ_{p(n) - 1})`, where `τ₀ ≥ ⋯ ≥ τ_{r - 1}` are the
spikes and `τᵢ = 1` for `i ≥ r`. Then almost surely, for every `j`, the `j`-th largest eigenvalue of
`Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` tends to `τⱼ (1 + y / (τⱼ - 1))` if `τⱼ > 1 + √y` and to the
Marchenko–Pastur edge `(1 + √y)²` if `τⱼ ≤ 1 + √y`. Eigenvalues are counted from `j = 0` and with
multiplicity, and spikes may be repeated. A negative `τᵢ` acts as the variance `0`. -/
theorem ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) :
    ∀ᵐ ω ∂P, ∀ (j : ℕ) (i : ∀ n, Fin (Fintype.card (Fin (p n)))),
      (∀ᶠ n in atTop, (i n : ℕ) = j) → Tendsto (fun n ↦ (isHermitian_sampleCovariance
        (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
          Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues₀ (i n)) atTop
        (𝓝 (if 1 + √(y : ℝ) < τ j then τ j * (1 + y / (τ j - 1)) else (1 + √(y : ℝ)) ^ 2)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with ω hω j i hi
  refine (hω.tendsto_eigenvalues₀ hτ hanti j hi).congr fun n ↦ ?_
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
on the coordinates `i` with `τᵢ = ℓ`. -/
theorem ae_tendsto_cfc_indicator_sampleCovariance_diagonal_mul_apply
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) :
    ∀ᵐ ω ∂P, ∀ ℓ : ℝ, 1 + √(y : ℝ) < ℓ → ∀ O ∈ 𝓝 (ℓ * (1 + y / (ℓ - 1))), IsCompact O →
      (∀ t ∈ O, (1 + √(y : ℝ)) ^ 2 < t) →
      (∀ i, 1 + √(y : ℝ) < τ i → τ i * (1 + y / (τ i - 1)) ∈ O → τ i = ℓ) →
      ∀ (i j : ℕ) (i' j' : ∀ n, Fin (p n)), (∀ᶠ n in atTop, (i' n : ℕ) = i) →
        (∀ᶠ n in atTop, (j' n : ℕ) = j) → Tendsto (fun n ↦ cfc (O.indicator 1) (sampleCovariance
          (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
            Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) (i' n) (j' n)) atTop
          (𝓝 (if i = j ∧ τ i = ℓ then
            (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0)) := by
  filter_upwards [ae_isGoodArray_toComplexStarAlgHom hx hindep hvar hsub hy hp] with
    ω hω ℓ hℓ O hO hOc hOb hOτ i j i' j' hi hj
  have hiso : Isometry (toComplexStarAlgHom 𝕜) := isometry_toComplexStarAlgHom 𝕜
  refine hiso.isEmbedding.tendsto_nhds_iff.2 ?_
  have h := hω.tendsto_cfc_indicator_apply hτ hℓ hO hOc hOb hOτ hi hj
  have hlim : toComplexStarAlgHom 𝕜 (if i = j ∧ τ i = ℓ then
      (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : 𝕜) else 0) = if i = j ∧ τ i = ℓ then
        (((1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) : ℝ) : ℂ) else 0 := by
    rw [apply_ite (toComplexStarAlgHom 𝕜), map_zero]
    exact congrArg (ite _ · _) ((toComplexStarAlgHom 𝕜).toAlgHom.commutes _)
  rw [hlim]
  refine h.congr fun n ↦ ?_
  rw [sampleCovariance_spikedCorner_toComplexStarAlgHom τ (fun ij ↦ x ij ω),
    (isHermitian_sampleCovariance _).cfc_map_starAlgHom, map_apply, Function.comp_apply]

/-- **The eigenvectors of a sample covariance with finitely many spikes** (Paul;
Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul`, the following holds
almost surely. Let `τⱼ > 1 + √y` be a spike different from all the others. For every choice of unit
eigenvectors `e n` of `Tₙ^{1/2} Xₙ Xₙᴴ Tₙ^{1/2} / n` for its `j`-th largest eigenvalue, the squared
overlap `‖e n k‖ ^ 2` with the `k`-th population eigenvector tends to
`(1 - y / (τⱼ - 1)²) / (1 + y / (τⱼ - 1))` if `k = j` and to `0` if `k ≠ j`. -/
theorem ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_mul
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hτ : ∀ i, r ≤ i → τ i = 1) (hanti : AntitoneOn τ (Set.Iio r)) :
    ∀ᵐ ω ∂P, ∀ j, 1 + √(y : ℝ) < τ j → (∀ i, τ i = τ j → i = j) →
      ∀ (i : ∀ n, Fin (Fintype.card (Fin (p n)))) (e : ∀ n, Fin (p n) → 𝕜),
        (∀ᶠ n in atTop, (i n : ℕ) = j) →
        (∀ᶠ n in atTop, sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
            Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω) *ᵥ e n =
          ((isHermitian_sampleCovariance (diagonal (fun i : Fin (p n) ↦ ((√(τ i) : ℝ) : 𝕜)) *
            Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues₀ (i n) : 𝕜) •
              e n) →
        (∀ᶠ n in atTop, star (e n) ⬝ᵥ e n = 1) →
        ∀ (k : ℕ) (k' : ∀ n, Fin (p n)), (∀ᶠ n in atTop, (k' n : ℕ) = k) →
          Tendsto (fun n ↦ ‖e n (k' n)‖ ^ 2) atTop (𝓝 (if k = j then
            (1 - y / (τ j - 1) ^ 2) / (1 + y / (τ j - 1)) else 0)) := by
  have hptop : Tendsto p atTop atTop :=
    tendsto_natCast_atTop_iff.1 ((hp.pos_mul_atTop (by exact_mod_cast hy)
      tendsto_natCast_atTop_atTop).congr' ((eventually_ne_atTop 0).mono fun n hn ↦
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)))
  filter_upwards [ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_mul hx hindep hvar hsub hy hp
      hτ hanti,
    ae_tendsto_cfc_indicator_sampleCovariance_diagonal_mul_apply hx hindep hvar hsub hy hp hτ]
    with ω hlam hproj j hj hsimple i e hi he he₁ k k' hk
  exact tendsto_norm_sq_apply_of_tendsto_cfc_indicator (fun n ↦ isHermitian_sampleCovariance _)
    hptop hτ hanti hlam hj hsimple
    (fun O hO hOc hOb hOτ ↦ by
      simpa only [true_and] using hproj _ hj O hO hOc hOb hOτ k k k' k' hk hk) hi he he₁

end RCLike

end TauCeti.Probability
