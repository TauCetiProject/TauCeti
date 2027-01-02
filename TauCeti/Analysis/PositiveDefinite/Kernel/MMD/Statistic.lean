/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Statistics.Samples.UStatistic
import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Bounds

/-!
# The MMD statistics

For a kernel `k : X → X → ℝ` and a sample `z : Fin n → X × X` of pairs `zᵢ = (xᵢ, yᵢ)`, the
two-sample statistics of Gretton et al. are built from the kernel on pairs

`h(z, z') = k(x, x') + k(y, y') - k(x, y') - k(x', y)`

(`TauCeti.mmdKernel`): the unbiased statistic `mmdU k n` is the U-statistic of `h` and the
biased statistic `mmdV k n z = n⁻² ∑ᵢⱼ h(zᵢ, zⱼ)` is its V-statistic.

For a positive-definite kernel with feature map `Φ`, `h(z, z') = ⟪Φ x - Φ y, Φ x' - Φ y'⟫`, and
the biased statistic is the squared maximum mean discrepancy of the empirical laws of the `xᵢ`
and of the `yᵢ` when singletons are measurable (`Matrix.PosSemidef.mmdV_eq_mmd_sq`); in any case
it is nonnegative (`Matrix.PosSemidef.mmdV_nonneg`). The two statistics differ by the diagonal
terms: `n · mmdV = (n - 1) · mmdU + n⁻¹ ∑ᵢ h(zᵢ, zᵢ)` (`TauCeti.natCast_mul_mmdV`). For `n ≤ 1`
there are no pairs of distinct indices, and `mmdU = 0`.

## Main definitions

* `TauCeti.mmdKernel k`: the kernel `h` on pairs.
* `TauCeti.mmdU k n`: the unbiased MMD statistic, the U-statistic of `h`.
* `TauCeti.mmdV k n`: the biased MMD statistic, the V-statistic of `h`.

## Main results

* `Matrix.PosSemidef.mmdKernel_eq_inner`: `h(z, z') = ⟪Φ x - Φ y, Φ x' - Φ y'⟫`.
* `Matrix.PosSemidef.mmdU_eq_uStatistic_inner`: the U-statistic of the feature differences.
* `Matrix.PosSemidef.integral_mmdU`: for integrable features and `n ≥ 2` independent pairs
  from any coupling, the mean of `mmdU` is the squared MMD.
* `Matrix.PosSemidef.kernelMeanEmbedding_empiricalFiniteMeasure`: the mean embedding of an
  empirical law is the average of the feature vectors.
* `Matrix.PosSemidef.mmdV_eq_norm_sq`, `Matrix.PosSemidef.mmdV_nonneg`: the biased statistic is
  `‖n⁻¹ ∑ᵢ (Φ xᵢ - Φ yᵢ)‖ ^ 2`, hence nonnegative.
* `Matrix.PosSemidef.mmdV_eq_mmd_sq`: on a space with measurable singletons, the biased statistic
  is the squared MMD of the two empirical laws.
* `TauCeti.mmdU_eq_sum_offDiag`, `TauCeti.natCast_mul_mmdV`: the U-statistic as an average over
  ordered pairs of distinct indices, and the relation between the two statistics.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, *A kernel two-sample test*,
  J. Mach. Learn. Res. 13 (2012), 723–773, Lemma 6 and equations (3)–(5).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*}

/-- The kernel on pairs of the MMD statistics:
`h(z, z') = k(x, x') + k(y, y') - k(x, y') - k(x', y)` for `z = (x, y)` and `z' = (x', y')`. -/
def mmdKernel (k : X → X → ℝ) (z z' : X × X) : ℝ :=
  k z.1 z'.1 + k z.2 z'.2 - k z.1 z'.2 - k z'.1 z.2

/-- The defining formula of `mmdKernel`. -/
theorem mmdKernel_def (k : X → X → ℝ) (z z' : X × X) :
    mmdKernel k z z' = k z.1 z'.1 + k z.2 z'.2 - k z.1 z'.2 - k z'.1 z.2 :=
  (rfl)

/-- The kernel on pairs is symmetric when the original kernel is symmetric. -/
theorem mmdKernel_comm {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x) (z z' : X × X) :
    mmdKernel k z z' = mmdKernel k z' z := by
  rw [mmdKernel_def, mmdKernel_def, hk z.1 z'.1, hk z.2 z'.2]
  ring

/-- The unbiased MMD statistic of `n` pairs: the U-statistic of order `2` of `mmdKernel k`. It is
`0` for `n ≤ 1`. -/
def mmdU (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) : ℝ :=
  uStatistic 2 n (fun w ↦ mmdKernel k (w 0) (w 1)) z

/-- The defining formula of `mmdU`. -/
theorem mmdU_def (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdU k n z = uStatistic 2 n (fun w ↦ mmdKernel k (w 0) (w 1)) z :=
  (rfl)

/-- The biased MMD statistic of `n` pairs: the V-statistic `n⁻² ∑ᵢⱼ h(zᵢ, zⱼ)` of
`mmdKernel k`. It is `0` for `n = 0`. -/
def mmdV (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, mmdKernel k (z i) (z j)

/-- The defining formula of `mmdV`. -/
theorem mmdV_def (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdV k n z = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, mmdKernel k (z i) (z j) :=
  (rfl)

/-- With fewer than two pairs there are no pairs of distinct indices, and the unbiased statistic
is `0`. -/
@[simp]
theorem mmdU_of_le_one (k : X → X → ℝ) {n : ℕ} (hn : n ≤ 1) (z : Fin n → X × X) :
    mmdU k n z = 0 :=
  uStatistic_of_lt _ _ (by omega)

/-- The biased statistic of the empty sample is `0`. -/
@[simp]
theorem mmdV_zero (k : X → X → ℝ) (z : Fin 0 → X × X) : mmdV k 0 z = 0 := by
  simp [mmdV_def]

/-- The unbiased statistic is the average of `h(zᵢ, zⱼ)` over the `n (n - 1)` ordered pairs
`(i, j)` of distinct indices. -/
theorem mmdU_eq_sum_offDiag (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdU k n z = ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, mmdKernel k (z p.1) (z p.2) :=
  uStatistic_two_eq_sum_offDiag (mmdKernel k) z

/-- **The two MMD statistics.** For every `n`, `n · mmdV = (n - 1) · mmdU + n⁻¹ ∑ᵢ h(zᵢ, zᵢ)`: the
V-statistic is the U-statistic plus the diagonal terms. -/
theorem natCast_mul_mmdV (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    n * mmdV k n z = (n - 1) * mmdU k n z + (n : ℝ)⁻¹ * ∑ i, mmdKernel k (z i) (z i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mmdU_of_le_one]
  rcases (Nat.one_le_iff_ne_zero.2 hn.ne').eq_or_lt with rfl | hn1
  · simp [mmdV_def, mmdU_of_le_one]
  have hsplit : ∑ i, ∑ j, mmdKernel k (z i) (z j) =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, mmdKernel k (z p.1) (z p.2) +
        ∑ i, mmdKernel k (z i) (z i) := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, add_comm]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn10 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn1.ne')
  rw [mmdV_def, mmdU_eq_sum_offDiag, hsplit, Nat.cast_mul, Nat.cast_pred hn]
  field_simp

end TauCeti

namespace Matrix.PosSemidef

open TauCeti TauCeti.Probability

variable {X : Type*} {k : X → X → ℝ}

/-- For a positive-definite kernel with canonical feature map `Φ`, the kernel on pairs is the
inner product `h(z, z') = ⟪Φ x - Φ y, Φ x' - Φ y'⟫`. -/
theorem mmdKernel_eq_inner (hk : Matrix.PosSemidef k) (z z' : X × X) :
    mmdKernel k z z' = ⟪hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2,
      hk.kolmogorovFeature z'.1 - hk.kolmogorovFeature z'.2⟫_ℝ := by
  have hs := hk.isHermitian.apply z'.1 z.2
  simp only [star_trivial] at hs
  simp only [inner_sub_left, inner_sub_right, inner_kolmogorovFeature, mmdKernel_def, hs]
  ring

/-- For a positive-definite kernel with canonical feature map `Φ`, the biased MMD statistic is
the squared norm `‖n⁻¹ ∑ᵢ (Φ xᵢ - Φ yᵢ)‖ ^ 2` of the averaged feature differences. -/
theorem mmdV_eq_norm_sq (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    mmdV k n z =
      ‖(n : ℝ)⁻¹ • ∑ i, (hk.kolmogorovFeature (z i).1 - hk.kolmogorovFeature (z i).2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner,
    mmdV_def]
  simp only [inner_sum, ← hk.mmdKernel_eq_inner]
  rw [← mul_assoc, ← mul_inv, sq]

/-- For a positive-definite kernel the biased MMD statistic is nonnegative. -/
theorem mmdV_nonneg (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    0 ≤ mmdV k n z := by
  rw [hk.mmdV_eq_norm_sq]
  positivity

/-- For a positive-definite kernel with canonical feature map `Φ`, the unbiased MMD statistic is
the U-statistic of the inner products of the feature differences `Φ x - Φ y`. -/
theorem mmdU_eq_uStatistic_inner (hk : Matrix.PosSemidef k) (n : ℕ) (z : Fin n → X × X) :
    mmdU k n z = uStatistic 2 n (fun w ↦
      ⟪hk.kolmogorovFeature (w 0).1 - hk.kolmogorovFeature (w 0).2,
        hk.kolmogorovFeature (w 1).1 - hk.kolmogorovFeature (w 1).2⟫_ℝ) z := by
  simp only [mmdU_def, hk.mmdKernel_eq_inner]

variable [MeasurableSpace X] {P Q : Measure X}

/-- **The unbiased MMD statistic is unbiased.** For `n ≥ 2` independent pairs sampled from any
probability coupling of `P` and `Q`, the mean is `MMD(P, Q) ^ 2` if the feature map is integrable
under both marginals. -/
theorem integral_mmdU (hk : Matrix.PosSemidef k) {π : Measure (X × X)} [IsProbabilityMeasure π]
    (hπ : IsCoupling π P Q) (hP : Integrable hk.kolmogorovFeature P)
    (hQ : Integrable hk.kolmogorovFeature Q) {n : ℕ} (hn : 2 ≤ n) :
    ∫ z, mmdU k n z ∂(Measure.pi fun _ : Fin n ↦ π) = hk.mmd P Q ^ 2 := by
  have hψ : Integrable (fun z : X × X ↦ hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2)
      π := (hπ.integrable_comp_fst hP).sub (hπ.integrable_comp_snd hQ)
  simp only [hk.mmdU_eq_uStatistic_inner, hψ.integral_uStatistic_inner hn,
    (hk.kernelMeanEmbedding_sub_eq_integral hπ hP hQ).symm, mmd_def]

variable [MeasurableSingletonClass X]

/-- The mean embedding of the empirical law of a finite family is the average of the feature
vectors of its members (the zero vector for an empty family). -/
theorem kernelMeanEmbedding_empiricalFiniteMeasure (hk : Matrix.PosSemidef k) {κ : Type*}
    [Fintype κ] (x : κ → X) :
    hk.kernelMeanEmbedding (empiricalFiniteMeasure x : Measure X) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (x i) := by
  rw [kernelMeanEmbedding_def, integral_empiricalFiniteMeasure_of_measurableSingletonClass]

/-- **The biased MMD statistic is the squared MMD of the empirical laws.** For a
positive-definite kernel on a space with measurable singletons, `mmdV k n z` is the squared
maximum mean discrepancy of the empirical laws of the first and of the second coordinates of the
sample. -/
theorem mmdV_eq_mmd_sq (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    mmdV k n z = hk.mmd (empiricalFiniteMeasure (fun i ↦ (z i).1))
      (empiricalFiniteMeasure (fun i ↦ (z i).2)) ^ 2 := by
  rw [mmd_def, hk.kernelMeanEmbedding_empiricalFiniteMeasure,
    hk.kernelMeanEmbedding_empiricalFiniteMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    Fintype.card_fin, hk.mmdV_eq_norm_sq]

end Matrix.PosSemidef
