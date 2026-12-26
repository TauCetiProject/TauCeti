/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.Analysis.PositiveDefinite.Kernel.MMDStatistic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.StrongLaw

/-!
# Empirical mean embeddings

Let `P` be a probability measure and `m P = ∫ Φ dP` its mean embedding for a real positive-definite
kernel `k` with canonical feature map `Φ`. The empirical law `Pₙ` of a sample `x₁, …, xₙ` has the
mean embedding `n⁻¹ ∑ᵢ Φ xᵢ`, a sample mean in the Hilbert space of the kernel. This file bounds the
error `MMD(Pₙ, P) = ‖m Pₙ - m P‖` for an independent sample of size `n ≥ 1` from `P`.

* The mean square error is `(∫ k(x, x) dP - ‖m P‖²) / n`, if the feature map is square integrable
  (`Matrix.PosSemidef.integral_mmd_empiricalFiniteMeasure_sq`). It is at most `C / n` if
  `k(x, x) ≤ C` (`Matrix.PosSemidef.integral_mmd_empiricalFiniteMeasure_sq_le`).
* If `k(x, x) ≤ C`, the error exceeds `√(C / n) + t` with probability at most
  `exp (-n t² / (2 C))`
  (`Matrix.PosSemidef.measureReal_sqrt_add_le_mmd_empiricalFiniteMeasure_le`).
* For an infinite sample the error tends to `0` almost surely, if the feature map is integrable
  (`Matrix.PosSemidef.ae_tendsto_mmd_empiricalFiniteMeasure`), and for two samples the discrepancy
  `MMD(Pₙ, Qₘ)` of the empirical laws tends to `MMD(P, Q)` as `n, m → ∞`
  (`Matrix.PosSemidef.ae_tendsto_mmd_empiricalFiniteMeasure_empiricalFiniteMeasure`).

None of the bounds depends on the dimension of the sample space. For a continuous kernel on a
second-countable space with bounded diagonal the feature map is continuous and bounded, which gives
all the hypotheses.

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Kluwer (2004), §4.9.1.
* A. Smola, A. Gretton, L. Song and B. Schölkopf, *A Hilbert space embedding for distributions*,
  ALT 2007.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Matrix.PosSemidef

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {k : X → X → ℝ}

section Sample

variable {ι : Type*} [Fintype ι] {P : Measure X} [IsProbabilityMeasure P]

private theorem kernelMeanEmbedding_empiricalFiniteMeasure_eq_finiteMean
    (hk : Matrix.PosSemidef k) (x : ι → X) :
    hk.kernelMeanEmbedding (empiricalFiniteMeasure x : Measure X) =
      finiteMean ℝ fun i ↦ hk.kolmogorovFeature (x i) := by
  rw [kernelMeanEmbedding_empiricalFiniteMeasure, finiteMean_eq_inv_smul_sum]

omit [MeasurableSingletonClass X] in
private theorem memLp_kolmogorovFeature_of_le (hk : Matrix.PosSemidef k)
    (hΦ : AEStronglyMeasurable hk.kolmogorovFeature P) {C : ℝ} (hC : ∀ x, k x x ≤ C) :
    MemLp hk.kolmogorovFeature 2 P :=
  .of_bound hΦ √C <| .of_forall fun x ↦
    (hk.norm_kolmogorovFeature x).trans_le (Real.sqrt_le_sqrt (hC x))

omit [MeasurableSingletonClass X] in
/-- **The variance of the feature map.** If the canonical feature map `Φ` is square integrable for
the probability measure `P`, its mean square distance from the mean embedding is
`∫ k(x, x) dP - ‖m P‖²`. -/
theorem integral_norm_kolmogorovFeature_sub_sq (hk : Matrix.PosSemidef k)
    (hΦ : MemLp hk.kolmogorovFeature 2 P) :
    ∫ x, ‖hk.kolmogorovFeature x - hk.kernelMeanEmbedding P‖ ^ 2 ∂P =
      ∫ x, k x x ∂P - ‖hk.kernelMeanEmbedding P‖ ^ 2 := by
  rw [kernelMeanEmbedding_def, MemLp.integral_norm_sub_integral_sq hΦ]
  simp

variable [Nonempty ι]

/-- **The mean square error of an empirical mean embedding.** For an independent sample from the
probability measure `P`, indexed by a nonempty finite type with `n` elements, and a square
integrable feature map, the squared MMD of the empirical law and `P` has the expectation
`(∫ k(x, x) dP - ‖m P‖²) / n`. -/
theorem integral_mmd_empiricalFiniteMeasure_sq (hk : Matrix.PosSemidef k)
    (hΦ : MemLp hk.kolmogorovFeature 2 P) :
    ∫ x : ι → X, hk.mmd (empiricalFiniteMeasure x : Measure X) P ^ 2 ∂Measure.pi (fun _ ↦ P) =
      (∫ x, k x x ∂P - ‖hk.kernelMeanEmbedding P‖ ^ 2) / Fintype.card ι := by
  borelize hk.KolmogorovSpace
  simp_rw [mmd_def, kernelMeanEmbedding_empiricalFiniteMeasure_eq_finiteMean]
  refine integral_norm_finiteMean_sub_sq_of_forall_eq
    (X := fun i (x : ι → X) ↦ hk.kolmogorovFeature (x i))
    (fun i ↦ hΦ.comp_measurePreserving (measurePreserving_eval _ i)) (fun i ↦ ?_)
    (fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ hΦ.aestronglyMeasurable.aemeasurable).indepFun hij)
    fun i ↦ ?_
  · rw [kernelMeanEmbedding_def]
    exact integral_comp_eval (μ := fun _ : ι ↦ P) hΦ.aestronglyMeasurable
  · rw [← hk.integral_norm_kolmogorovFeature_sub_sq hΦ]
    exact integral_comp_eval (μ := fun _ : ι ↦ P)
      (f := fun x ↦ ‖hk.kolmogorovFeature x - hk.kernelMeanEmbedding P‖ ^ 2)
      ((hΦ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)

/-- If `k(x, x) ≤ C` for all `x` and the feature map is almost everywhere strongly measurable, then
the squared MMD of `P` and the empirical law of an independent sample of size `n ≥ 1` has
expectation at most `C / n`. -/
theorem integral_mmd_empiricalFiniteMeasure_sq_le (hk : Matrix.PosSemidef k)
    (hΦ : AEStronglyMeasurable hk.kolmogorovFeature P) {C : ℝ} (hC : ∀ x, k x x ≤ C) :
    ∫ x : ι → X, hk.mmd (empiricalFiniteMeasure x : Measure X) P ^ 2 ∂Measure.pi (fun _ ↦ P) ≤
      C / Fintype.card ι := by
  rw [hk.integral_mmd_empiricalFiniteMeasure_sq (hk.memLp_kolmogorovFeature_of_le hΦ hC)]
  gcongr
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ hk.diag_nonneg) (integrable_const C)
    (.of_forall hC)).trans_eq ?_
  simp

/-- **The tail of an empirical mean embedding.** Let the feature map be strongly measurable and
`k(x, x) ≤ C` for all `x`. For an independent sample of size `n ≥ 1` from the probability measure
`P` and `t ≥ 0`, the MMD of the empirical law and `P` is at least `√(C / n) + t` with probability at
most `exp (-n t² / (2 C))`. -/
theorem measureReal_sqrt_add_le_mmd_empiricalFiniteMeasure_le (hk : Matrix.PosSemidef k)
    (hΦ : StronglyMeasurable hk.kolmogorovFeature) {C : ℝ} (hC : ∀ x, k x x ≤ C) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ P).real
        {x | √(C / Fintype.card ι) + t ≤ hk.mmd (empiricalFiniteMeasure x : Measure X) P} ≤
      Real.exp (-(Fintype.card ι * t ^ 2) / (2 * C)) := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := hk.diag_nonneg.trans (hC x₀)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set f : (ι → X) → ℝ := fun x ↦ hk.mmd (empiricalFiniteMeasure x : Measure X) P with hf
  have hfeq : f = fun x ↦ ‖n⁻¹ • ∑ i, hk.kolmogorovFeature (x i) - hk.kernelMeanEmbedding P‖ := by
    funext x
    simp only [hf, mmd_def, kernelMeanEmbedding_empiricalFiniteMeasure, hndef]
  have hfm : StronglyMeasurable f := by
    rw [hfeq]
    have hsum : StronglyMeasurable fun x : ι → X ↦ ∑ i, hk.kolmogorovFeature (x i) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ hΦ.comp_measurable (measurable_pi_apply i)
    exact ((hsum.const_smul n⁻¹).sub stronglyMeasurable_const).norm
  have hΦle (x : X) : ‖hk.kolmogorovFeature x‖ ≤ √C :=
    (hk.norm_kolmogorovFeature x).trans_le (Real.sqrt_le_sqrt (hC x))
  -- Changing one point of the sample changes the discrepancy by at most `2 √C / n`.
  have hbd (i : ι) (x x' : ι → X) (h : ∀ l, l ≠ i → x l = x' l) : |f x - f x'| ≤ 2 * √C / n := by
    rw [hfeq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun l _ hl ↦ by rw [h l hl, sub_self]) (by simp), norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hΦle (x i), hΦle (x' i)])
  have hsub := hasSubgaussianMGF_of_bounded_differences (fun _ : ι ↦ P) f hfm.measurable
    (fun _ ↦ 2 * √C / n) hbd
  have hproxy : ((∑ _i : ι, (2 * √C / n).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = C / n := by
    rw [coe_sum_toNNReal_sq_div_four fun _ ↦ by positivity, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, div_pow, div_pow, mul_pow, Real.sq_sqrt hC0]
    simp only [n]
    field
  -- The mean of the discrepancy is at most the root of its mean square.
  have hmean : ∫ x, f x ∂Measure.pi (fun _ : ι ↦ P) ≤ √(C / n) := by
    have hint : Integrable (fun x ↦ f x ^ 2) (Measure.pi fun _ : ι ↦ P) := by
      refine .of_bound (hfm.aestronglyMeasurable.pow 2) ((√C + √C) ^ 2) (.of_forall fun x ↦ ?_)
      rw [norm_pow]
      gcongr
      rw [hfeq, norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_le_iff₀ hn]
        exact (norm_sum_le_of_le _ fun i _ ↦ hΦle (x i)).trans_eq (by simp [n])
      · rw [kernelMeanEmbedding_def]
        simpa using norm_integral_le_of_norm_le_const (μ := P) (.of_forall hΦle)
    exact (le_abs_self _).trans <| (hint.abs_integral_le_sqrt_integral_sq prob_le_one).trans <|
      Real.sqrt_le_sqrt (hk.integral_mmd_empiricalFiniteMeasure_sq_le hΦ.aestronglyMeasurable hC)
  calc _ ≤ (Measure.pi fun _ : ι ↦ P).real
        {x | t ≤ f x - ∫ y, f y ∂Measure.pi (fun _ : ι ↦ P)} :=
        measureReal_mono (Set.ofPred_subset_ofPred.2 fun x (hx : √(C / n) + t ≤ f x) ↦ by linarith)
    _ ≤ Real.exp (-t ^ 2 / (2 * (C / n))) := hproxy ▸ hsub.measure_ge_le ht
    _ = _ := by
        congr 1
        field

end Sample

section Sequence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Measure X} {x y : ℕ → Ω → X}

/-- **Consistency of the empirical mean embedding.** For an independent sequence with the law `P`
and an integrable feature map, the mean embeddings of the empirical laws of the first `n` terms
converge almost surely to the mean embedding of `P`. -/
theorem ae_tendsto_kernelMeanEmbedding_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (hx : IsIndependentIdenticallyDistributed μ x P) (hΦ : Integrable hk.kolmogorovFeature P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ hk.kernelMeanEmbedding
      (empiricalFiniteMeasure fun i : Fin n ↦ x i ω : Measure X)) atTop
        (𝓝 (hk.kernelMeanEmbedding P)) := by
  filter_upwards [ae_tendsto_sampleMean_of_iid hx hΦ] with ω hω
  simpa only [kernelMeanEmbedding_empiricalFiniteMeasure, kernelMeanEmbedding_def hk P,
    Fintype.card_fin,
    Fin.sum_univ_eq_sum_range fun i ↦ hk.kolmogorovFeature (x i ω)] using hω

/-- **Consistency of the empirical MMD.** For an independent sequence with the law `P` and an
integrable feature map, the MMD of `P` and the empirical law of the first `n` terms tends almost
surely to `0`. -/
theorem ae_tendsto_mmd_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (hx : IsIndependentIdenticallyDistributed μ x P) (hΦ : Integrable hk.kolmogorovFeature P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      hk.mmd (empiricalFiniteMeasure fun i : Fin n ↦ x i ω : Measure X) P) atTop (𝓝 0) := by
  filter_upwards [hk.ae_tendsto_kernelMeanEmbedding_empiricalFiniteMeasure hx hΦ] with ω hω
  simpa only [mmd_def] using tendsto_iff_norm_sub_tendsto_zero.1 hω

/-- **Consistency of the two-sample MMD.** For two sequences, each independent and with the laws `P`
and `Q`, and a feature map integrable for both, the MMD of the empirical laws of the first `n` terms
of the one and the first `m` terms of the other tends almost surely to `MMD(P, Q)` as `n` and `m`
tend to infinity. The two sequences may depend on each other. -/
theorem ae_tendsto_mmd_empiricalFiniteMeasure_empiricalFiniteMeasure (hk : Matrix.PosSemidef k)
    (hx : IsIndependentIdenticallyDistributed μ x P)
    (hy : IsIndependentIdenticallyDistributed μ y Q) (hP : Integrable hk.kolmogorovFeature P)
    (hQ : Integrable hk.kolmogorovFeature Q) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ × ℕ ↦
      hk.mmd (empiricalFiniteMeasure fun i : Fin n.1 ↦ x i ω : Measure X)
        (empiricalFiniteMeasure fun i : Fin n.2 ↦ y i ω : Measure X)) atTop
        (𝓝 (hk.mmd P Q)) := by
  filter_upwards [hk.ae_tendsto_kernelMeanEmbedding_empiricalFiniteMeasure hx hP,
    hk.ae_tendsto_kernelMeanEmbedding_empiricalFiniteMeasure hy hQ] with ω h₁ h₂
  simp only [mmd_def]
  rw [← prod_atTop_atTop_eq]
  exact ((h₁.comp tendsto_fst).sub (h₂.comp tendsto_snd)).norm

end Sequence

end Matrix.PosSemidef
