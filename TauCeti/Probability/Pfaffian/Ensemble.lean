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

/-!
# Correlation functions of finite Pfaffian ensembles

Let `K` be a real Pfaffian projection kernel of rank `n` with respect to `μ` whose Pfaffian
`pf [K (xᵢ, xⱼ)]` at `n` points is nonnegative and whose Pfaffians at more than `n` points vanish.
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
* `TauCeti.IsPfaffianProjectionKernel.kernelPfaffian_nonneg`: nonnegativity of the Pfaffians at
  fewer points.
* `TauCeti.IsPfaffianProjectionKernel.isConsistentDensity`: the Pfaffians of `K` are the
  correlation functions of the ensemble.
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
open scoped ENNReal Nat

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
  · have : (Measure.pi fun _ : Fin k ↦ (0 : Measure E)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [hk.ne']
    simp [this]

namespace IsPfaffianProjectionKernel

/-- If the Pfaffians of a Pfaffian projection kernel of rank `n` are nonnegative at `n` points,
they are nonnegative at `k ≤ n` points. -/
theorem kernelPfaffian_nonneg (hK : IsPfaffianProjectionKernel K μ n)
    (hn : ∀ x : Fin n → E, 0 ≤ kernelPfaffian K x) {k : ℕ} (hk : k ≤ n) (x : Fin k → E) :
    0 ≤ kernelPfaffian K x := by
  induction hk using Nat.decreasingInduction with
  | self => exact hn x
  | of_succ k hk ih =>
    have h : 0 ≤ ∫ z, kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E) ∂μ :=
      integral_nonneg fun z ↦ ih _
    rw [hK.integral_kernelPfaffian_snoc x] at h
    exact nonneg_of_mul_nonneg_right h (sub_pos.2 (Nat.cast_lt.2 hk))

/-- Gaudin's lemma for the nonnegative Pfaffians of a Pfaffian projection kernel, as an identity
of `ℝ≥0∞`-valued integrals. -/
theorem lintegral_ofReal_kernelPfaffian_snoc (hK : IsPfaffianProjectionKernel K μ n)
    (hn : ∀ x : Fin n → E, 0 ≤ kernelPfaffian K x)
    (h0 : ∀ k > n, ∀ x : Fin k → E, kernelPfaffian K x = 0) {k : ℕ} (x : Fin k → E) :
    ∫⁻ z, ENNReal.ofReal (kernelPfaffian K (Fin.snoc x z : Fin (k + 1) → E)) ∂μ =
      (n - k : ℕ) * ENNReal.ofReal (kernelPfaffian K x) := by
  rcases lt_or_ge k n with hk | hk
  · rw [← ofReal_integral_eq_lintegral_ofReal (hK.integrable_kernelPfaffian_snoc x)
      (.of_forall fun z ↦ hK.kernelPfaffian_nonneg hn hk _), hK.integral_kernelPfaffian_snoc x,
      ← Nat.cast_sub hk.le, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · simp [Nat.sub_eq_zero_of_le hk, h0 (k + 1) (by omega)]

/-- **The correlation functions of a finite Pfaffian ensemble.** Let `K` be a measurable Pfaffian
projection kernel of rank `n` whose Pfaffians at `n` points are nonnegative and whose Pfaffians at
more points vanish. The law of `n` labelled particles with density `pf [K (xᵢ, xⱼ)] / n!` has the
consistent densities `pf [K (yᵢ, yⱼ)]` at `k` points, for every `k`. -/
theorem isConsistentDensity {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hK : IsPfaffianProjectionKernel K μ (Fintype.card ι))
    (hKm : ∀ σ τ, Measurable fun p : E × E ↦ K p.1 p.2 σ τ)
    (hn : ∀ x : ι → E, 0 ≤ kernelPfaffian K x)
    (h0 : ∀ k > Fintype.card ι, ∀ x : Fin k → E, kernelPfaffian K x = 0) :
    IsConsistentDensity (((Fintype.card ι)! : ℝ≥0∞)⁻¹ • (Measure.pi fun _ : ι ↦ μ).withDensity
      fun x ↦ ENNReal.ofReal (kernelPfaffian K x)) μ
      fun _ y ↦ ENNReal.ofReal (kernelPfaffian K y) where
  aemeasurable k := (measurable_kernelPfaffian hKm).ennreal_ofReal.aemeasurable
  lintegral_snoc k := .of_forall <| hK.lintegral_ofReal_kernelPfaffian_snoc
    (fun x ↦ by
      have h := hn (x ∘ (Fintype.equivFin ι))
      rwa [kernelPfaffian_comp_equiv hK.transpose] at h) h0
  eq_withDensity e := by simp only [kernelPfaffian_comp_equiv hK.transpose]

end IsPfaffianProjectionKernel

/-- **Gap probabilities are Fredholm Pfaffians.** If the correlation functions of a finite law of
labelled particles are the nonnegative Pfaffians `pf [K (yᵢ, yⱼ)]`, then no particle lies in the
measurable window `B` with probability the Fredholm Pfaffian of `K` on `B`. -/
theorem IsConsistentDensity.measureReal_particleCount_eq_zero_eq_fredholmPfaffian [SigmaFinite μ]
    {ι : Type*} [Fintype ι] {ν : Measure (ι → E)} [IsFiniteMeasure ν]
    (h : IsConsistentDensity ν μ fun _ y ↦ ENNReal.ofReal (kernelPfaffian K y))
    (hKm : ∀ σ τ, Measurable fun p : E × E ↦ K p.1 p.2 σ τ)
    (h0 : ∀ (k : ℕ) (y : Fin k → E), 0 ≤ kernelPfaffian K y)
    {B : Set E} (hB : MeasurableSet B) :
    ν.real {x | particleCount x B = 0} = fredholmPfaffian K (μ.restrict B) := by
  have hterm (k : ℕ) : ((Measure.pi fun _ : Fin k ↦ μ).withDensity
      fun y ↦ ENNReal.ofReal (kernelPfaffian K y)).real (Set.univ.pi fun _ ↦ B) =
        ∫ y : Fin k → E, kernelPfaffian K y ∂(Measure.pi fun _ ↦ μ.restrict B) := by
    rw [MeasureTheory.measureReal_withDensity_ofReal (.of_forall (h0 k))
      (MeasurableSet.univ_pi fun _ ↦ hB).nullMeasurableSet
      (measurable_kernelPfaffian hKm).aemeasurable, Measure.restrict_pi_pi]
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
