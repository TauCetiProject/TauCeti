/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.FreeProbability.Law.MultiplicativeConvolution
import TauCeti.Probability.RandomMatrices.HaarConjugation.AsymptoticFreeness
import TauCeti.Probability.RandomMatrix.SpectralMeasure.Moments

/-!
# Free convolutions as spectral limits of Haar conjugated matrices

Let `A N` and `B N` be deterministic Hermitian matrices of uniformly bounded operator norm whose
empirical spectral measures converge weakly to `α` and `β`, and let `U N` be Haar distributed
unitary matrices. The matrix `U N * B N * star (U N)` has the spectrum of `B N` and eigenvectors in
generic position with respect to those of `A N`. The empirical spectral measure of the sum
`A N + U N * B N * star (U N)` then converges weakly, almost surely, to the free additive
convolution `α ⊞ β`. Similarly, if the matrices `(C N)ᴴ * C N` have uniformly bounded operator norm
and limiting spectral measure `α`, then the product `C N * (U N * B N * star (U N)) * (C N)ᴴ` has
the free multiplicative convolution `α ⊠ β` as almost sure limiting spectral measure.

The sizes `card (n N)` are arbitrary as long as `∑ (card (n N))⁻²` is finite; this includes
`n N = Fin (N + 1)`.

## Main results

* `TauCeti.ae_tendsto_spectralMeasure_add_haar_conj`: the limit `α ⊞ β` of sums.
* `TauCeti.ae_tendsto_spectralMeasure_mul_haar_conj_mul_conjTranspose`: the limit `α ⊠ β` of
  products.

## References

* D. V. Voiculescu, *Limit laws for random matrices and free products*, Invent. Math. 104 (1991),
  201–220.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Corollary 5.4.11.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {n : ℕ → Type*}
  [∀ N, Fintype (n N)] [∀ N, DecidableEq (n N)] [∀ N, Nonempty (n N)]
  {μ : ∀ N, Measure (unitaryGroup (n N) ℂ)} [∀ N, IsProbabilityMeasure (μ N)]
  [∀ N, (μ N).IsMulLeftInvariant] {U : ∀ N, Ω → unitaryGroup (n N) ℂ}
  {A B C : ∀ N, Matrix (n N) (n N) ℂ} {D : ℝ} {α β : ProbabilityMeasure ℝ}

/-- Let the spectral measures of Hermitian matrices `A N` and `B N` of uniformly bounded norm
converge weakly to `α` and `β`. Then `(A N, U N * B N * star (U N))` converges in moments, almost
surely, to a free pair of self-adjoint elements of laws `α` and `β`. -/
private theorem exists_ae_tendstoInMoments_haar_conj
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹) (hU : ∀ N, HasLaw (U N) (μ N) P)
    (hA : ∀ N, (A N).IsHermitian) (hB : ∀ N, (B N).IsHermitian)
    (hAD : ∀ N, ‖A N‖ ≤ D) (hBD : ∀ N, ‖B N‖ ≤ D)
    (hα : Tendsto (fun N ↦ (A N).spectralMeasure (hA N)) atTop (𝓝 α))
    (hβ : Tendsto (fun N ↦ (B N).spectralMeasure (hB N)) atTop (𝓝 β)) :
    ∃ (C : Type) (_ : CStarAlgebra C) (_ : PartialOrder C) (_ : StarOrderedRing C)
      (φ : C →ₚ[ℂ] ℂ) (s : Fin 2 → C), φ 1 = 1 ∧ (∀ i, IsSelfAdjoint (s i)) ∧
        IsFreelyIndependentElements φ.toLinearMap s ∧ φ.law (s 0) = α ∧ φ.law (s 1) = β ∧
        spectrum ℝ (s 0) ⊆ (α : Measure ℝ).support ∧
        ∀ᵐ ω ∂P, TendstoInMoments (A := fun N ↦ Matrix (n N) (n N) ℂ)
          (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ • traceLinearMap (n N) ℂ ℂ) (fun N ↦
            ![A N, (U N ω : Matrix (n N) (n N) ℂ) * B N * star (U N ω : Matrix (n N) (n N) ℂ)])
          atTop φ.toLinearMap s := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (![(α : Measure ℝ), β] i) :=
    Fin.forall_fin_two.2 ⟨α.property, β.property⟩
  obtain ⟨C, _, _, _, φ, s, hφ, hs, hfree, hlaw, hspec⟩ :=
    exists_isFreelyIndependentElements_law_eq (I := Fin 2) ![(α : Measure ℝ), β]
      (Fin.forall_fin_two.2 ⟨isCompact_support_of_tendsto_spectralMeasure (.of_forall hAD) hα,
        isCompact_support_of_tendsto_spectralMeasure (.of_forall hBD) hβ⟩)
  have h0 : φ.law (s 0) = α := hlaw 0
  have h1 : φ.law (s 1) = β := hlaw 1
  refine ⟨C, _, _, _, φ, s, hφ, hs, hfree, h0, h1, hspec 0, ?_⟩
  have hmom0 (k : ℕ) :=
    tendsto_normalized_trace_pow_of_tendsto_spectralMeasure (.of_forall hAD) hα k
  have hmom1 (k : ℕ) :=
    tendsto_normalized_trace_pow_of_tendsto_spectralMeasure (.of_forall hBD) hβ k
  rw [← h0] at hmom0
  rw [← h1] at hmom1
  simp only [RCLike.ofReal_eq_complex_ofReal, φ.ofReal_integral_pow_law (hs _)] at hmom0 hmom1
  exact ae_tendstoInMoments_haar_conj hdim hU hAD hBD hfree hmom0 hmom1

/-- **The free additive convolution as a spectral limit** (Anderson–Guionnet–Zeitouni,
Corollary 5.4.11 (ii)). Let `A N`, `B N` be deterministic Hermitian matrices of uniformly bounded
operator norm whose empirical spectral measures converge weakly to `α` and `β`, and let `U N` be
Haar distributed unitary matrices of the same sizes `card (n N)`, where `∑ (card (n N))⁻²` is
finite. Then almost surely the empirical spectral measure of `A N + U N * B N * star (U N)`
converges weakly to the free additive convolution `α ⊞ β`. -/
theorem ae_tendsto_spectralMeasure_add_haar_conj
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹) (hU : ∀ N, HasLaw (U N) (μ N) P)
    (hA : ∀ N, (A N).IsHermitian) (hB : ∀ N, (B N).IsHermitian)
    (hAD : ∀ N, ‖A N‖ ≤ D) (hBD : ∀ N, ‖B N‖ ≤ D)
    (hα : Tendsto (fun N ↦ (A N).spectralMeasure (hA N)) atTop (𝓝 α))
    (hβ : Tendsto (fun N ↦ (B N).spectralMeasure (hB N)) atTop (𝓝 β)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦
      (A N + (U N ω : Matrix (n N) (n N) ℂ) * B N * star (U N ω : Matrix (n N) (n N) ℂ)
        ).spectralMeasure ((hA N).add (isHermitian_mul_mul_conjTranspose _ (hB N)))) atTop
      (𝓝 ⟨(α : Measure ℝ).freeConv β, Measure.isProbabilityMeasure_freeConv
        (isCompact_support_of_tendsto_spectralMeasure (.of_forall hAD) hα)
        (isCompact_support_of_tendsto_spectralMeasure (.of_forall hBD) hβ)⟩) := by
  obtain ⟨C, _, _, _, φ, s, hφ, hs, hfree, h0, h1, -, h⟩ :=
    exists_ae_tendstoInMoments_haar_conj hdim hU hA hB hAD hBD hα hβ
  filter_upwards [h] with ω hω
  refine ((hs 0).add (hs 1)).tendsto_spectralMeasure_of_law_eq (φ := φ) ?_ fun k ↦ ?_
  · rw [hfree.law_add hφ (by decide) (hs 0) (hs 1), h0, h1, ProbabilityMeasure.coe_mk]
  · have hk := hω.tendsto_jointDistribution ((FreeAlgebra.ι ℂ 0 + FreeAlgebra.ι ℂ 1) ^ k)
    simp only [jointDistribution_apply, map_pow, map_add, FreeAlgebra.lift_ι_apply] at hk
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
      traceLinearMap_apply, smul_eq_mul, PositiveLinearMap.coe_toLinearMap] using hk

/-- **The free multiplicative convolution as a spectral limit** (Anderson–Guionnet–Zeitouni,
Corollary 5.4.11 (iii)). Let `B N` be deterministic Hermitian matrices and `C N` deterministic
matrices, with `B N` and `(C N)ᴴ * C N` of uniformly bounded operator norm. Suppose that the
empirical spectral measures of `(C N)ᴴ * C N` and `B N` converge weakly to `α` and `β`, and let
`U N` be Haar distributed unitary matrices of the same sizes `card (n N)`, where
`∑ (card (n N))⁻²` is finite. Then almost surely the empirical spectral measure of
`C N * (U N * B N * star (U N)) * (C N)ᴴ` converges weakly to the free multiplicative convolution
`α ⊠ β`. When `C N` is the square root of a positive semidefinite matrix `A N`, the measure `α` is
the limiting spectral measure of `A N`. -/
theorem ae_tendsto_spectralMeasure_mul_haar_conj_mul_conjTranspose
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹) (hU : ∀ N, HasLaw (U N) (μ N) P)
    (hB : ∀ N, (B N).IsHermitian) (hCD : ∀ N, ‖(C N)ᴴ * C N‖ ≤ D) (hBD : ∀ N, ‖B N‖ ≤ D)
    (hα : Tendsto (fun N ↦ ((C N)ᴴ * C N).spectralMeasure (isHermitian_conjTranspose_mul_self _))
      atTop (𝓝 α))
    (hβ : Tendsto (fun N ↦ (B N).spectralMeasure (hB N)) atTop (𝓝 β)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦
      (C N * ((U N ω : Matrix (n N) (n N) ℂ) * B N * star (U N ω : Matrix (n N) (n N) ℂ)) *
        (C N)ᴴ).spectralMeasure (isHermitian_mul_mul_conjTranspose _
          (isHermitian_mul_mul_conjTranspose _ (hB N)))) atTop
      (𝓝 ⟨(α : Measure ℝ).freeMulConv β, Measure.isProbabilityMeasure_freeMulConv
        (isCompact_support_of_tendsto_spectralMeasure (.of_forall hCD) hα)
        (ae_nonneg_of_tendsto_spectralMeasure
          (.of_forall fun N ↦ posSemidef_conjTranspose_mul_self (C N)) hα)
        (isCompact_support_of_tendsto_spectralMeasure (.of_forall hBD) hβ)⟩) := by
  obtain ⟨E, _, _, _, φ, s, hφ, hs, hfree, h0, h1, hspec, h⟩ := exists_ae_tendstoInMoments_haar_conj
    hdim hU (fun N ↦ isHermitian_conjTranspose_mul_self (C N)) hB hCD hBD hα hβ
  have hpos : 0 ≤ s 0 := (hs 0).nonneg_of_spectrum_subset_support hspec
    (ae_nonneg_of_tendsto_spectralMeasure
      (.of_forall fun N ↦ posSemidef_conjTranspose_mul_self (C N)) hα)
  filter_upwards [h] with ω hω
  refine tendsto_spectralMeasure_of_tendsto_normalized_trace_pow (𝕜 := ℂ)
    (Measure.isCompact_support_freeMulConv α β) Measure.measure_compl_support fun k ↦ ?_
  rw [ProbabilityMeasure.coe_mk, ← h0, ← h1, RCLike.ofReal_eq_complex_ofReal,
    hfree.ofReal_integral_pow_freeMulConv_law hφ (by decide) hpos (hs 1)]
  simp only [Matrix.trace_mul_pow_comm _ (C _)ᴴ]
  have hk := hω.tendsto_jointDistribution ((FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1) ^ k)
  simp only [jointDistribution_apply, map_pow, map_mul, FreeAlgebra.lift_ι_apply] at hk
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
    traceLinearMap_apply, smul_eq_mul, PositiveLinearMap.coe_toLinearMap, Matrix.mul_assoc] using hk

end TauCeti
