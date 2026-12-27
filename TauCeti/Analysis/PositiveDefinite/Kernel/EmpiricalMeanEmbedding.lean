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
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.McDiarmid.HilbertSpace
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
  `k(x, x) ≤ C` almost surely (`Matrix.PosSemidef.integral_mmd_empiricalFiniteMeasure_sq_le`).
* If `k(x, x) ≤ C` almost surely, the error is at least `√(C / n) + t`, `t ≥ 0`, with probability at
  most `exp (-n t² / (2 C))`
  (`Matrix.PosSemidef.measureReal_sqrt_add_le_mmd_empiricalFiniteMeasure_le`).
* For an infinite sample the error tends to `0` almost surely, if the feature map is integrable
  (`Matrix.PosSemidef.ae_tendsto_mmd_empiricalFiniteMeasure`), and for two samples the discrepancy
  `MMD(Pₙ, Qₘ)` of the empirical laws tends to `MMD(P, Q)` as `n, m → ∞`
  (`Matrix.PosSemidef.ae_tendsto_mmd_empiricalFiniteMeasure_empiricalFiniteMeasure`).

The feature map is assumed to be almost everywhere strongly measurable for the two bounds, and none
of them depends on the dimension of the sample space. Singletons need not be measurable: almost
every sample avoids the points at which the integral of the feature map for the Dirac measure is not
its value. For a continuous kernel on a
second-countable space the feature map is continuous, hence strongly measurable, so a bounded
diagonal gives all the hypotheses. This is carried out for the Gaussian kernel in
`TauCeti.Examples.Analysis.PositiveDefinite.Kernel.EmpiricalMeanEmbedding`.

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

variable {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}

section Sample

variable {ι : Type*} [Fintype ι] {P : Measure X} [IsProbabilityMeasure P]

/-- Almost every sample has the mean embedding `n⁻¹ ∑ᵢ Φ xᵢ`. Points at which the feature map is not
almost everywhere strongly measurable for the Dirac measure are avoided, so that no assumption on
singletons is needed. -/
private theorem ae_kernelMeanEmbedding_empiricalFiniteMeasure_eq_finiteMean
    (hk : Matrix.PosSemidef k) (hΦ : AEStronglyMeasurable hk.kolmogorovFeature P) :
    ∀ᵐ x : ι → X ∂Measure.pi fun _ ↦ P,
      hk.kernelMeanEmbedding (empiricalFiniteMeasure x : Measure X) =
        finiteMean ℝ fun i ↦ hk.kolmogorovFeature (x i) := by
  have h (i : ι) : ∀ᵐ x : ι → X ∂Measure.pi fun _ ↦ P,
      AEStronglyMeasurable hk.kolmogorovFeature (Measure.dirac (x i)) :=
    (measurePreserving_eval (fun _ : ι ↦ P) i).quasiMeasurePreserving.ae hΦ.ae_dirac
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [kernelMeanEmbedding_def, integral_empiricalFiniteMeasure_of_aestronglyMeasurable hx,
    finiteMean_eq_inv_smul_sum]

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
  rw [integral_congr_ae (g := fun x : ι → X ↦
    ‖finiteMean ℝ (fun i ↦ hk.kolmogorovFeature (x i)) - hk.kernelMeanEmbedding P‖ ^ 2)
    ((hk.ae_kernelMeanEmbedding_empiricalFiniteMeasure_eq_finiteMean
      hΦ.aestronglyMeasurable).mono fun x hx ↦ by simp only [mmd_def, hx])]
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

/-- If `k(x, x) ≤ C` for `P`-almost every `x` and the feature map is almost everywhere strongly
measurable, then the squared MMD of `P` and the empirical law of an independent sample of size
`n ≥ 1` has expectation at most `C / n`. -/
theorem integral_mmd_empiricalFiniteMeasure_sq_le (hk : Matrix.PosSemidef k)
    (hΦ : AEStronglyMeasurable hk.kolmogorovFeature P) {C : ℝ} (hC : ∀ᵐ x ∂P, k x x ≤ C) :
    ∫ x : ι → X, hk.mmd (empiricalFiniteMeasure x : Measure X) P ^ 2 ∂Measure.pi (fun _ ↦ P) ≤
      C / Fintype.card ι := by
  rw [hk.integral_mmd_empiricalFiniteMeasure_sq (hk.memLp_kolmogorovFeature_of_ae_le hΦ hC 2)]
  gcongr
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ hk.diag_nonneg) (integrable_const C)
    hC).trans_eq ?_
  simp

omit [Nonempty ι] in
/-- **The tail of an empirical mean embedding.** Let the feature map be almost everywhere strongly
measurable for the probability measure `P`, and let `k(x, x) ≤ C` for `P`-almost every `x`. For an
independent sample of size `n` from `P` and `t ≥ 0`, the MMD of the empirical law and `P` is at
least `√(C / n) + t` with probability at most `exp (-n t² / (2 C))`. -/
theorem measureReal_sqrt_add_le_mmd_empiricalFiniteMeasure_le (hk : Matrix.PosSemidef k)
    (hΦ : AEStronglyMeasurable hk.kolmogorovFeature P) {C : ℝ} (hC : ∀ᵐ x ∂P, k x x ≤ C) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ P).real
        {x | √(C / Fintype.card ι) + t ≤ hk.mmd (empiricalFiniteMeasure x : Measure X) P} ≤
      Real.exp (-(Fintype.card ι * t ^ 2) / (2 * C)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  obtain ⟨x₀, hx₀⟩ := hC.exists
  have hC0 : 0 ≤ C := hk.diag_nonneg.trans hx₀
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ)
  rw [measureReal_congr (t := {x : ι → X | √(C / n) + t ≤
    ‖finiteMean ℝ (fun i ↦ hk.kolmogorovFeature (x i)) - hk.kernelMeanEmbedding P‖})
    (Filter.eventuallyEqSet_iff.2 ((hk.ae_kernelMeanEmbedding_empiricalFiniteMeasure_eq_finiteMean
      hΦ).mono fun x hx ↦ by simp only [Set.mem_ofPred_eq, mmd_def, hx]))]
  -- For almost every sample the MMD is `n⁻¹` times the norm of a sum of independent
  -- centered vectors.
  have hmmd (x : ι → X) : ‖∑ i, (hk.kolmogorovFeature (x i) - ∫ y, hk.kolmogorovFeature y ∂P)‖ =
      n * ‖finiteMean ℝ (fun i ↦ hk.kolmogorovFeature (x i)) - hk.kernelMeanEmbedding P‖ := by
    rw [kernelMeanEmbedding_def, ← finiteMean_sub_const, finiteMean_eq_inv_smul_sum, norm_smul,
      norm_inv, Real.norm_of_nonneg hn.le, mul_inv_cancel_left₀ hn.ne']
  have hsum : ∑ _i : ι, √C ^ 2 = n * C := by
    simp [Real.sq_sqrt hC0, n]
  have hsqrt : √(n * C) = n * √(C / n) := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
    congr 1
    field
  have h := measureReal_sqrt_sum_sq_add_le_norm_sum_sub_integral_le (ν := fun _ : ι ↦ P)
    (fun _ ↦ hΦ) (R := fun _ ↦ √C) (fun _ ↦ hC.mono fun x hx ↦
      (hk.norm_kolmogorovFeature x).trans_le (Real.sqrt_le_sqrt hx))
    (mul_nonneg hn.le ht)
  simp only [hsum, hsqrt, hmmd, ← mul_add, mul_le_mul_iff_right₀ hn] at h
  refine h.trans_eq ?_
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
  have hd (i : ℕ) : ∀ᵐ ω ∂μ, AEStronglyMeasurable hk.kolmogorovFeature (Measure.dirac (x i ω)) :=
    ae_of_ae_map (hx.measurable i).aemeasurable (by
      rw [hx.map_eq]
      exact hΦ.aestronglyMeasurable.ae_dirac)
  filter_upwards [ae_tendsto_sampleMean_of_iid hx hΦ, ae_all_iff.2 hd] with ω hω hdω
  have h (n : ℕ) : hk.kernelMeanEmbedding (empiricalFiniteMeasure fun i : Fin n ↦ x i ω :
      Measure X) = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, hk.kolmogorovFeature (x i ω) := by
    rw [kernelMeanEmbedding_def, integral_empiricalFiniteMeasure_of_aestronglyMeasurable
      (x := fun i : Fin n ↦ x i ω) fun i ↦ hdω i, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range fun i ↦ hk.kolmogorovFeature (x i ω)]
  simpa only [h, kernelMeanEmbedding_def hk P] using hω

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
