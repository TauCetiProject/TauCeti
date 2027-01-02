/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.Pfaffian
public import TauCeti.Probability.PointProcess.ConsistentDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Correlation functions of finite Pfaffian ensembles

Let `K` be a real Pfaffian projection kernel of rank `n` with respect to `μ` whose Pfaffian
`pf [K (xᵢ, xⱼ)]` at `n` points is nonnegative and whose Pfaffians at more than `n` points vanish.
Suppose that its Pfaffians at `k ≤ n` points are almost everywhere measurable functions of the
points, for instance because `K` is measurable.
Gaudin's lemma for Pfaffians makes all Pfaffians of `K` nonnegative, and shows that
`pf [K (xᵢ, xⱼ)] / n!` is a density on `n` labelled particles whose `k`-point correlation functions
are the Pfaffians `pf [K (yᵢ, yⱼ)]` at `k` points. The probability that no particle lies in a window
`B` is therefore the Fredholm Pfaffian of `K` on `B`, the series
`∑ₖ ((-1)ᵏ / k!) ∫_{Bᵏ} pf [K (yᵢ, yⱼ)] dμ^⊗k(y)`.

## Main definitions

* `TauCeti.fredholmPfaffian K μ`: the Fredholm Pfaffian of a matrix kernel, as a series.

## Main results

* `TauCeti.fredholmPfaffian_restrict`, `TauCeti.fredholmPfaffian_eq_sum_range`: the Fredholm
  Pfaffian on a set, and as a finite sum when the Pfaffians vanish at more than `n` points.
* `TauCeti.fredholmPfaffian_map`, `TauCeti.fredholmPfaffian_smul_measure`: change of variables, and
  scalings of the reference measure as gauge changes of the kernel.
* `TauCeti.IsPfaffianProjectionKernel.isConsistentDensity`: the Pfaffians of `K` are the
  correlation functions of the ensemble.
* `TauCeti.IsPfaffianProjectionKernel.isConsistentDensity_withDensity`: the same for the law with
  a given density `p`, if the Pfaffian of `K` at `n` points is `n! p`.
* `TauCeti.IsConsistentDensity.measureReal_particleCount_eq_zero_eq_fredholmPfaffian`: gap
  probabilities are Fredholm Pfaffians.

## References

* E. M. Rains, *Correlation functions for symmetrized increasing subsequences*,
  arXiv:math/0006097 (2000), §8 (Fredholm Pfaffians).
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal Nat

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {K : E → E → Matrix (Fin 2) (Fin 2) ℝ} {n : ℕ}

/-- The **Fredholm Pfaffian** of a matrix kernel `K` with respect to `μ`, defined as the series
`∑ₖ ((-1)ᵏ / k!) ∫ pf [K (xᵢ, xⱼ)] dμ^⊗k`. The Fredholm Pfaffian on a set `B` is that of the
restriction of `μ` to `B`. -/
def fredholmPfaffian {𝕜 : Type*} [RCLike 𝕜] (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜)
    (μ : Measure E) : 𝕜 :=
  ∑' k : ℕ, (-1) ^ k / k ! * ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ)

/-- The defining series of `TauCeti.fredholmPfaffian`. -/
theorem fredholmPfaffian_def {𝕜 : Type*} [RCLike 𝕜] (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜)
    (μ : Measure E) : fredholmPfaffian K μ =
      ∑' k : ℕ, (-1) ^ k / k ! * ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ) :=
  (rfl)

/-- **The Fredholm Pfaffian on a set.** With respect to `μ` restricted to `B`, the series is
`∑ₖ ((-1)ᵏ / k!) ∫_{Bᵏ} pf [K (xᵢ, xⱼ)] dμ^⊗k`. -/
theorem fredholmPfaffian_restrict {𝕜 : Type*} [RCLike 𝕜] (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜)
    (μ : Measure E) [SigmaFinite μ] (B : Set E) : fredholmPfaffian K (μ.restrict B) =
      ∑' k : ℕ, (-1) ^ k / k ! *
        ∫ x in Set.univ.pi fun _ : Fin k ↦ B, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ) := by
  simp only [fredholmPfaffian_def, Measure.restrict_pi_pi]

/-- If the Pfaffians of `K` at more than `n` points vanish almost everywhere, the series of the
Fredholm Pfaffian of `K` ends at `k = n`. -/
theorem fredholmPfaffian_eq_sum_range {𝕜 : Type*} [RCLike 𝕜]
    {K : E → E → Matrix (Fin 2) (Fin 2) 𝕜}
    (h : ∀ k > n, ∀ᵐ x : Fin k → E ∂Measure.pi fun _ ↦ μ, kernelPfaffian K x = 0) :
    fredholmPfaffian K μ = ∑ k ∈ range (n + 1), (-1) ^ k / k ! *
      ∫ x : Fin k → E, kernelPfaffian K x ∂(Measure.pi fun _ ↦ μ) := by
  rw [fredholmPfaffian_def, tsum_eq_sum fun k hk ↦ ?_]
  rw [integral_eq_zero_of_ae (h k (by simpa [Nat.lt_succ_iff] using hk)), mul_zero]

/-- The Fredholm Pfaffian with respect to the zero measure is `1`. -/
@[simp]
theorem fredholmPfaffian_zero_measure {𝕜 : Type*} [RCLike 𝕜]
    (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜) : fredholmPfaffian K (0 : Measure E) = 1 := by
  rw [fredholmPfaffian_eq_sum_range (n := 0) fun k hk ↦ ?_]
  · simp [measureReal_def, Measure.pi_empty_univ]
  · have : (Measure.pi fun _ : Fin k ↦ (0 : Measure E)) = 0 :=
      Measure.pi_eq_zero_of_eq_zero (k := ⟨0, hk⟩) rfl
    simp [this]

/-- **Change of variables in the Fredholm Pfaffian.** The Fredholm Pfaffian of `K` with respect to
the image of `μ` under a measurable embedding `e` is that of `K (e x) (e y)` with respect to `μ`. In
particular `e` can be a measurable equivalence, or the inclusion of a measurable set. -/
theorem fredholmPfaffian_map {𝕜 F : Type*} [RCLike 𝕜] [MeasurableSpace F]
    (K : F → F → Matrix (Fin 2) (Fin 2) 𝕜) (μ : Measure E) [SigmaFinite μ] {e : E → F}
    (he : MeasurableEmbedding e) :
    fredholmPfaffian K (μ.map e) = fredholmPfaffian (fun x y ↦ K (e x) (e y)) μ := by
  rw [fredholmPfaffian_def, fredholmPfaffian_def]
  refine tsum_congr fun k ↦ congrArg _ ?_
  have := he.sigmaFinite_map (μ := μ)
  have hk : MeasurableEmbedding fun (x : Fin k → E) i ↦ e (x i) :=
    .piMap (fun _ ↦ he) (Set.to_countable _)
  rw [← Measure.pi_map_pi fun _ ↦ he.measurable.aemeasurable, hk.integral_map]
  simp only [kernelPfaffian_comp K e, Function.comp_def]

/-- **Scalings of the reference measure.** The Fredholm Pfaffian of `K` with respect to `c μ` is
that of the gauge change `D * K x y * D`, `D = diagonal ![c, 1]`, with respect to `μ`. -/
theorem fredholmPfaffian_smul_measure {𝕜 : Type*} [RCLike 𝕜]
    (K : E → E → Matrix (Fin 2) (Fin 2) 𝕜) (μ : Measure E) [SigmaFinite μ] (c : ℝ≥0) :
    fredholmPfaffian K (c • μ) = fredholmPfaffian (fun x y ↦
      Matrix.diagonal ![((c : ℝ) : 𝕜), 1] * K x y * Matrix.diagonal ![((c : ℝ) : 𝕜), 1]) μ := by
  rw [fredholmPfaffian_def, fredholmPfaffian_def]
  refine tsum_congr fun k ↦ congrArg _ ?_
  simp only [kernelPfaffian_diagonal_mul_mul_diagonal fun _ ↦ ![((c : ℝ) : 𝕜), 1]]
  rw [Measure.pi_smul, integral_smul_nnreal_measure, integral_const_mul]
  simp [NNReal.smul_def, RCLike.real_smul_eq_coe_mul]

namespace IsPfaffianProjectionKernel

/-- **The correlation functions of a finite Pfaffian ensemble.** Let `K` be a Pfaffian projection
kernel of rank `n` whose Pfaffians are almost everywhere measurable functions of `k ≤ n` points,
nonnegative at `n` points and zero at more points. The law of `n` labelled particles with density
`pf [K (xᵢ, xⱼ)] / n!` has the consistent densities `pf [K (yᵢ, yⱼ)]` at `k` points, for every
`k`. -/
theorem isConsistentDensity {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hK : IsPfaffianProjectionKernel K μ (Fintype.card ι))
    (hm : ∀ k ≤ Fintype.card ι, AEMeasurable (fun x : Fin k → E ↦ kernelPfaffian K x)
      (Measure.pi fun _ ↦ μ))
    (hn : ∀ x : ι → E, 0 ≤ kernelPfaffian K x)
    (h0 : ∀ k > Fintype.card ι, ∀ x : Fin k → E, kernelPfaffian K x = 0) :
    IsConsistentDensity (((Fintype.card ι)! : ℝ≥0∞)⁻¹ • (Measure.pi fun _ : ι ↦ μ).withDensity
      fun x ↦ ENNReal.ofReal (kernelPfaffian K x)) μ
      fun _ y ↦ ENNReal.ofReal (kernelPfaffian K y) where
  aemeasurable k := (le_or_gt k (Fintype.card ι)).elim (fun hk ↦ (hm k hk).ennreal_ofReal)
    fun hk ↦ by simp only [h0 k hk, ENNReal.ofReal_zero, aemeasurable_const]
  lintegral_snoc k := .of_forall <| hK.lintegral_ofReal_kernelPfaffian_snoc
    (fun x ↦ by
      have h := hn (x ∘ (Fintype.equivFin ι))
      rwa [kernelPfaffian_comp_equiv hK.transpose] at h) h0
  eq_withDensity e := by simp only [kernelPfaffian_comp_equiv hK.transpose]

/-- **The correlation functions of an ensemble with a given density.** Let `K` be a Pfaffian
projection kernel of rank `n` whose Pfaffians at more than `n` points vanish. If `n` labelled
particles have the nonnegative density `p` and the Pfaffian of `K` at `n` points is `n! p`, the law
of the particles has the consistent densities `pf [K (yᵢ, yⱼ)]` at `k` points, for every `k`. No
measurability of `K` is assumed: the density is almost everywhere measurable, and Gaudin's lemma
passes this on to the Pfaffians at fewer points. -/
theorem isConsistentDensity_withDensity [SigmaFinite μ] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hK : IsPfaffianProjectionKernel K μ (Fintype.card ι))
    (h0 : ∀ k > Fintype.card ι, ∀ x : Fin k → E, kernelPfaffian K x = 0)
    {p : (ι → E) → ℝ} (hp : AEMeasurable p (Measure.pi fun _ ↦ μ)) (hp0 : ∀ x, 0 ≤ p x)
    (hpdf : ∀ x : ι → E, kernelPfaffian K x = (Fintype.card ι)! * p x) :
    IsConsistentDensity ((Measure.pi fun _ : ι ↦ μ).withDensity fun x ↦ ENNReal.ofReal (p x)) μ
      fun _ y ↦ ENNReal.ofReal (kernelPfaffian K y) := by
  have hm : AEMeasurable (fun x : Fin (Fintype.card ι) → E ↦ kernelPfaffian K x)
      (Measure.pi fun _ ↦ μ) := by
    have hx (x : Fin (Fintype.card ι) → E) :
        kernelPfaffian K x = (Fintype.card ι)! * p (x ∘ Fintype.equivFin ι) := by
      rw [← hpdf, kernelPfaffian_comp_equiv hK.transpose]
    simpa only [hx, Function.comp_def] using (hp.comp_quasiMeasurePreserving
      (measurePreserving_pi_comp_equiv (fun _ ↦ μ)
        (Fintype.equivFin ι)).quasiMeasurePreserving).const_mul _
  have h := hK.isConsistentDensity
    (fun k hk ↦ (hK.aestronglyMeasurable_kernelPfaffian hm.aestronglyMeasurable hk).aemeasurable)
    (fun x ↦ hpdf x ▸ mul_nonneg (Nat.cast_nonneg _) (hp0 x)) h0
  have hf : ((Fintype.card ι)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card ι).factorial_ne_zero
  convert h using 1
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hf)]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, hpdf, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel_left hf (ENNReal.natCast_ne_top _)]

end IsPfaffianProjectionKernel

/-- **Gap probabilities are Fredholm Pfaffians.** If the correlation functions of a finite law of
labelled particles are the nonnegative Pfaffians `pf [K (yᵢ, yⱼ)]`, then no particle lies in the
measurable window `B` with probability the Fredholm Pfaffian of `K` on `B`. -/
theorem IsConsistentDensity.measureReal_particleCount_eq_zero_eq_fredholmPfaffian [SigmaFinite μ]
    {ι : Type*} [Fintype ι] {ν : Measure (ι → E)} [IsFiniteMeasure ν]
    (h : IsConsistentDensity ν μ fun _ y ↦ ENNReal.ofReal (kernelPfaffian K y))
    (h0 : ∀ (k : ℕ) (y : Fin k → E), 0 ≤ kernelPfaffian K y)
    {B : Set E} (hB : MeasurableSet B) :
    ν.real {x | particleCount x B = 0} = fredholmPfaffian K (μ.restrict B) := by
  have hterm (k : ℕ) : ((Measure.pi fun _ : Fin k ↦ μ).withDensity
      fun y ↦ ENNReal.ofReal (kernelPfaffian K y)).real (Set.univ.pi fun _ ↦ B) =
        ∫ y : Fin k → E, kernelPfaffian K y ∂(Measure.pi fun _ ↦ μ.restrict B) := by
    have hm := (h.aemeasurable k).ennreal_toReal
    simp only [ENNReal.toReal_ofReal (h0 k _)] at hm
    rw [MeasureTheory.measureReal_withDensity_ofReal (.of_forall (h0 k))
      (MeasurableSet.univ_pi fun _ ↦ hB).nullMeasurableSet hm.restrict,
      Measure.restrict_pi_pi]
  rw [h.measureReal_particleCount_eq_zero hB,
    fredholmPfaffian_eq_sum_range (n := Fintype.card ι) fun k hk ↦ ?_]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm]
  · -- There are no injective choices of more labels than there are particles.
    have : IsEmpty (Fin k ↪ ι) := Function.Embedding.isEmpty_of_card_lt (by simpa using hk)
    have hk0 := h.sum_map_comp k
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm,
      withDensity_eq_zero_iff (h.aemeasurable k)] at hk0
    rw [← Measure.restrict_pi_pi]
    filter_upwards [ae_restrict_of_ae hk0] with y hy
    exact (ENNReal.ofReal_eq_zero.1 hy).antisymm (h0 k y)

end TauCeti
