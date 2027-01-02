/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Pfaffian.AiryKernel
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Pfaffian
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Edge.Pfaffian
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.LocalScaling
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# The soft-edge scaling limit of the Gaussian orthogonal ensemble

The eigenvalues `λᵢ` of the Gaussian orthogonal ensemble (GOE) of even size `N = 2m` fill the
interval `[-2, 2]` and are a Pfaffian point process with the matrix kernel
`TauCeti.Probability.goeKernel m`. Near the edge `2` of the spectrum they are at distance of order
`h = N^{-2/3}`, and the rescaled eigenvalues `N^{2/3} (λᵢ - 2)` have the matrix kernel
`TauCeti.Probability.goeRescaledKernel m 2 h`. This file proves that these kernels converge, locally
uniformly as `m → ∞`, to the matrix Airy kernel `TauCeti.goeAiryKernel`. Consequently the
correlation functions of the rescaled eigenvalues converge to the Pfaffians `pf [K(xᵢ, xⱼ)]` of this
kernel, and the probability that no rescaled eigenvalue lies in a bounded measurable set converges
to the Fredholm Pfaffian of `K` on this set.

In the edge variables the kernel of size `N = 2m > 0` has a closed form in terms of the two
edge-rescaled Hermite functions `φ` and `χ` of indices `N` and `N - 1`: it is the kernel
`TauCeti.tailSkewKernel φ χ γ` with `γ = ½ ∫ φ`
(`TauCeti.Probability.goeRescaledKernel_edge_eq_tailSkewKernel`). The matrix Airy kernel is
`TauCeti.tailSkewKernel Ai Ai 1`. Since `φ`, `χ` and their derivatives converge to `Ai` and `Ai'`
with exponential bounds at `+∞`, and `½ ∫ φ → 1`, the limit follows from the continuity of
`TauCeti.tailSkewKernel` in its parameters.

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_goeRescaledKernel_edge`: the limit of the matrix
  kernels.
* `TauCeti.Probability.tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_edge`: the limit of
  the correlation functions, uniformly on compact sets.
* `TauCeti.Probability.tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure_edge`,
  `TauCeti.Probability.tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure_edge`: the
  limits of the expected sums of a measurable function `f ≥ 0` with finite integral and bounded
  support over the `k`-tuples of distinct rescaled eigenvalues, and of the expected number of
  rescaled eigenvalues in a bounded measurable set.
* `TauCeti.Probability.tendsto_measureReal_goeMeasure_particleCount_edge_eq_zero`,
  `tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_edge_notMem_of_goeMatrix`: the limit
  of the gap probabilities of bounded measurable sets, under the GOE measure and for GOE matrices.
* `TauCeti.Probability.kernelPfaffian_goeAiryKernel_nonneg`: the Pfaffians of the matrix Airy kernel
  are nonnegative.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy, H. Widom, *Matrix kernels for the Gaussian orthogonal and symplectic ensembles*,
  Ann. Inst. Fourier 55 (2005), 2197–2207.
* P. J. Forrester, T. Nagao, G. Honner, *Correlations for the orthogonal–unitary and
  symplectic–unitary transitions at the hard and soft edges*, Nuclear Phys. B 553 (1999), 601–643.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Matrix selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {k : ℕ}

/-- **The soft-edge scaling limit of the matrix kernel of the GOE** (Anderson–Guionnet–Zeitouni,
§3.9; Tracy–Widom). The matrix kernels of the GOE of even size `N = 2m`, rescaled about the edge `2`
of the spectrum with step `h = N^{-2/3}`, converge to the matrix Airy kernel
`TauCeti.goeAiryKernel`: every entry converges uniformly on compact subsets of `ℝ²`. -/
theorem tendstoLocallyUniformly_goeRescaledKernel_edge (σ τ : Fin 2) :
    TendstoLocallyUniformly (fun (m : ℕ) (p : ℝ × ℝ) ↦
      goeRescaledKernel m 2 (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) p.1 p.2 σ τ)
      (fun p ↦ goeAiryKernel p.1 p.2 σ τ) atTop := by
  have hN : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have h := tendstoLocallyUniformly_tailSkewKernel one_half_pos one_half_pos
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    (tendstoExpTail_edgeHermiteFunction_self.comp_tendsto hN)
    (tendstoExpTail_edgeHermiteFunction_pred.comp_tendsto hN)
    (tendstoExpTail_deriv_edgeHermiteFunction_self.comp_tendsto hN)
    (tendstoExpTail_deriv_edgeHermiteFunction_pred.comp_tendsto hN)
    tendsto_integral_edgeHermiteFunction_two_mul_div_two σ τ
  rw [goeAiryKernel_eq_tailSkewKernel]
  rw [← tendstoLocallyUniformlyOn_univ] at h ⊢
  refine h.congr_eventually_eqOn fun x _ ↦ ⟨univ, univ_mem, ?_⟩
  filter_upwards [eventually_ne_atTop 0] with m hm p _
  rw [goeRescaledKernel_edge_eq_tailSkewKernel hm]

/-- The steps `N^{-2/3}` of the edge variable are positive for `N = 2m > 0`, hence for all large
`m`. -/
private theorem eventually_edgeStep_pos :
    ∀ᶠ m : ℕ in atTop, 0 < ((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
  filter_upwards [eventually_ne_atTop 0] with m hm
  positivity

/-- **The soft-edge scaling limit of the correlation functions of the GOE**
(Anderson–Guionnet–Zeitouni, §3.9). The `k`-point correlation functions `pf [L(xᵢ, xⱼ)]` of the
eigenvalues of the GOE of size `N = 2m`, rescaled about `2` with step `h = N^{-2/3}`, converge to
the Pfaffians `pf [K(xᵢ, xⱼ)]` of the matrix Airy kernel, uniformly on compact subsets of `ℝᵏ`. That
these Pfaffians are the correlation functions is
`TauCeti.Probability.lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure`. -/
theorem tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_edge (k : ℕ) :
    TendstoLocallyUniformly (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m 2 (((2 * m : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)))) x)
      (kernelPfaffian goeAiryKernel) atTop :=
  tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel
    tendstoLocallyUniformly_goeRescaledKernel_edge k

/-- The Pfaffians of the matrix Airy kernel are nonnegative, being limits of correlation functions
of the GOE. -/
theorem kernelPfaffian_goeAiryKernel_nonneg (x : Fin k → ℝ) :
    0 ≤ kernelPfaffian goeAiryKernel x :=
  kernelPfaffian_nonneg_of_tendsto_goeRescaledKernel (eventually_edgeStep_pos.mono fun _ ↦ le_of_lt)
    fun i j σ τ ↦ (tendstoLocallyUniformly_goeRescaledKernel_edge σ τ).tendsto_at (x i, x j)

/-- **The soft-edge limit of the correlation functions of the GOE, tested against functions.** For a
measurable `f ≥ 0` on `ℝᵏ` with finite integral and bounded support, the expected sum of `f` over
the `k`-tuples of distinct rescaled eigenvalues `N^{2/3} (λᵢ - 2)` of the GOE of size `N = 2m` tends
to `∫ f(y) pf [K(yᵢ, yⱼ)] dy` for the matrix Airy kernel `K`. -/
theorem tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure_edge
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (hfi : ∫⁻ y, f y ≠ ∞)
    (hfs : Bornology.IsBounded (support f)) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, ∑ a : Fin k ↪ Fin (2 * m),
      f (fun i ↦ ((2 * m : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (orderedEigenvalues H (a i) - 2))
        ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian goeAiryKernel y))) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using
    tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure eventually_edgeStep_pos
      (tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_edge k) hf hfi hfs

/-- **The density of the GOE eigenvalues at the soft edge.** The expected number of rescaled
eigenvalues `N^{2/3} (λᵢ - 2)` of the GOE of size `N = 2m` in a bounded measurable set `B` tends to
the integral over `B` of `K_Ai(x, x) + ½ Ai(x) (1 - ∫ₓ^∞ Ai)`. The first term is the limit density
of the Gaussian unitary ensemble. -/
theorem tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure_edge
    {B : Set ℝ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, particleCount
      (fun i ↦ ((2 * m : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)) B
        ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ x in B, ENNReal.ofReal
        (airyKernel x x + Real.airyAi x * (1 - ∫ t in Ioi x, Real.airyAi t) / 2))) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_inv, Function.comp_apply,
    goeAiryKernel_apply_zero_one] using
    tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure eventually_edgeStep_pos
      ((tendstoLocallyUniformly_goeRescaledKernel_edge 0 1).comp (fun y ↦ (y, y)) (by fun_prop))
      hB hBb

/-- **The soft-edge gap probability of the GOE** (Anderson–Guionnet–Zeitouni, §3.9). For a bounded
measurable `A`, the probability that no rescaled eigenvalue `N^{2/3} (λᵢ - 2)` of the GOE of size
`N = 2m` lies in `A` tends to the Fredholm Pfaffian of the matrix Airy kernel on `A`, the series
`∑ₖ (-1)ᵏ / k! ∫_{Aᵏ} pf [K(xᵢ, xⱼ)] dx`. -/
theorem tendsto_measureReal_goeMeasure_particleCount_edge_eq_zero {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (goeMeasure (2 * m)).real {H | particleCount
      (fun i ↦ ((2 * m : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (orderedEigenvalues H i - 2)) A = 0})
      atTop (𝓝 (fredholmPfaffian goeAiryKernel (volume.restrict A))) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using
    tendsto_measureReal_goeMeasure_particleCount_eq_zero eventually_edgeStep_pos
      tendstoLocallyUniformly_goeRescaledKernel_edge hA hAb

/-- **The soft-edge gap probability of the GOE, for matrices** (Anderson–Guionnet–Zeitouni, §3.9).
Let `G m`, on a probability space `Ω m` that may depend on `m`, be random arrays for which the
matrices `goeMatrix (2 * m) (G m)` have the GOE law. Only the entries of `G m` on and above the
diagonal enter these matrices, and the others are arbitrary. For bounded measurable `A`, the
probability that no eigenvalue of `gaussianEnsemble 1 (2 * m) (G m)`, rescaled as `N^{2/3} (λᵢ - 2)`
with `N = 2m`, lies in `A` tends to the Fredholm Pfaffian of the matrix Airy kernel on `A`. If all
coordinates of `G m` are independent standard Gaussians, the hypothesis on `G m` is
`ProbabilityTheory.HasLaw.goeMatrix_goeMeasure`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_edge_notMem_of_goeMatrix
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    {G : ∀ m : ℕ, Ω m → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : ∀ m, HasLaw (fun ω ↦ goeMatrix (2 * m) (G m ω)) (goeMeasure (2 * m)) (P m))
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω | ∀ i, ((2 * m : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
        ((isHermitian_gaussianEnsemble 1 (2 * m) (G m ω)).eigenvalues i - 2) ∉ A})
      atTop (𝓝 (fredholmPfaffian goeAiryKernel (volume.restrict A))) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using
    tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_notMem_of_goeMatrix
      eventually_edgeStep_pos tendstoLocallyUniformly_goeRescaledKernel_edge hG hA hAb

end TauCeti.Probability
