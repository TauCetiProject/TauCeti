/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.Series
public import TauCeti.Analysis.Fourier.Multiplier.Complexification
public import TauCeti.Analysis.Normed.Module.UMD.Complexification
public import TauCeti.Probability.Distributions.Steinhaus.Series
import TauCeti.Analysis.Fourier.Multiplier.Whitney
import TauCeti.Analysis.Normed.Module.UMD.ScalarField

/-!
# Sharp dyadic shells on real UMD spaces

The half-open cubic shells are symmetric up to null sets. Their projections on the
Gaussian complexification therefore restrict to the original real space. The real
projections reconstruct every input unconditionally, and their independently signed
series converges in product `Lᵖ` with two-sided bounds in terms of the real UMD constant.

The Hilbert norm is written on the Gaussian complexification, as in
`fourierMultiplierNorm_hilbert_gaussianComplexification_eq_iInf`. Two comparisons
cost `π / 2` each, one for the randomized series and one for the UMD constant.
The shape count in `exists_unconditional_dyadicFrequencyShell_steinhausSeries`
absorbs both factors, giving the constant `9 · 8^d h^d β`.

The null-set argument follows the rectangle comparison in
`dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol`, now comparing
the two choices of half-open faces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1, 4.2 and 5.5, and *Analysis in Banach Spaces II*,
  Springer, 2017, Section 6.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

namespace TauCeti

open Probability
open GaussianComplexification renaming ofRealLI → gaussianReal

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- Reflection preserves a half-open central frequency cube almost everywhere. -/
theorem ae_neg_mem_dyadicFrequencyCube_iff (k : ℤ) :
    ∀ᵐ ξ : EuclideanSpace ℝ d, WithLp.ofLp (-ξ) ∈ dyadicFrequencyCube k ↔
      WithLp.ofLp ξ ∈ dyadicFrequencyCube k := by
  have h : (Set.pi univ fun _ : d ↦ Ioc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)) =ᵐ[volume]
      Set.pi univ (fun _ : d ↦ Ico (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Ioc.symm
  filter_upwards [(PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.preimage_ae_eq h]
    with ξ hξ
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_Ioc, mem_Ico] at hξ
  simp only [mem_dyadicFrequencyCube, ← hξ]
  apply forall_congr'
  intro i
  rw [PiLp.neg_apply, neg_le_neg_iff, neg_lt, and_comm]

/-- Reflection preserves the sharp shell despite the half-open faces. -/
theorem ae_neg_mem_dyadicFrequencyShell_iff (k : ℤ) :
    ∀ᵐ ξ : EuclideanSpace ℝ d, WithLp.ofLp (-ξ) ∈ dyadicFrequencyShell k ↔
      WithLp.ofLp ξ ∈ dyadicFrequencyShell k := by
  filter_upwards [ae_neg_mem_dyadicFrequencyCube_iff (d := d) k,
    ae_neg_mem_dyadicFrequencyCube_iff (d := d) (k + 1)] with ξ hi ho
  simp only [dyadicFrequencyShell_eq_sdiff, Set.mem_sdiff, hi, ho]

private theorem exists_real_shell_restriction (k : ℤ)
    (T : Lp (GaussianComplexification p X) p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure (EuclideanSpace ℝ d)))
    (hT : ∀ (a : EuclideanSpace ℝ d → GaussianComplexification p X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume), ⇑(T (hap.toLp (𝓕⁻ a))) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol _ k ξ (a ξ))) :
    ∃ A : Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℝ]
        Lp X p (volume : Measure (EuclideanSpace ℝ d)),
      (∀ f, (gaussianReal (p := p)).compLpₗᵢ p volume (A f) =
        T ((gaussianReal (p := p)).compLpₗᵢ p volume f)) ∧
      ∀ (φ : 𝓢(EuclideanSpace ℝ d, ℝ)) (u : X),
        ⇑(A ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp p volume))
          =ᵐ[volume] fun x ↦ (𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicFrequencyShell k).indicator
            (𝓕 (fun y ↦ (φ y : ℂ)))) x).re • u := by
  classical
  let m : EuclideanSpace ℝ d → ℂ :=
    (WithLp.ofLp ⁻¹' dyadicFrequencyShell k).indicator (fun _ ↦ 1)
  have hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ) := by
    filter_upwards [ae_neg_mem_dyadicFrequencyShell_iff (d := d) k] with ξ hξ
    simp only [m, indicator_apply, mem_preimage, hξ, apply_ite star, star_one, star_zero]
  have ht (a : EuclideanSpace ℝ d → GaussianComplexification p X) (ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume) :
      ⇑(T (hap.toLp (𝓕⁻ a))) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ) := by
    simpa [m, indicator_apply, ite_smul, DFunLike.ite_apply] using hT a ha hap
  obtain ⟨A, ⟨hA, -⟩, -⟩ := T.existsUnique_real_restriction_of_fourier ht hs
  refine ⟨A, hA, fun φ u ↦ ?_⟩
  simpa only [m, ← Set.indicator_mul_left, one_mul] using
    A.apply_real_schwartz_smul_of_fourier T ht (fun f ↦ (hA f).symm) φ u

/-- **Real homogeneous shell Littlewood–Paley theorem.** The projections specified
on real Schwartz tensors reconstruct every input unconditionally. For any independent
real signs, their signed series converges over finite sets of scales in product
`Lᵖ`. Both bounds use the real-sign UMD constant of the original space. -/
theorem exists_unconditional_dyadicFrequencyShell_rademacherSeries [Nonempty d]
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    (hX : UMD.beta ℝ X (.ofReal q) ≠ ∞) :
    let P := ENNReal.ofReal q
    letI : Fact (P ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
    let H := fourierMultiplierNorm P (fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
      ContinuousLinearMap.id ℂ (GaussianComplexification P X))
    let K := 9 * 8 ^ Fintype.card d * H ^ Fintype.card d * UMD.beta ℝ X P
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    ∃ D : ProjectionFamily ℤ ℝ (Lp X P μ),
      (∀ k (φ : 𝓢(EuclideanSpace ℝ d, ℝ)) (u : X),
        ⇑(D.component k ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp P μ))
          =ᵐ[μ] fun x ↦ (𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicFrequencyShell k).indicator
            (𝓕 (fun y ↦ (φ y : ℂ)))) x).re • u) ∧
      D.Unconditional ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
        {ε : ℤ → Ω → ℝ}, iIndepFun ε ν → (∀ k, HasLaw (ε k) rademacherMeasure ν) →
        ∀ f, ∃ F : Lp X P (ν.prod μ), Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun z ↦
          (∑ k ∈ s, ε k z.1 • D.component k f z.2) - F z) P (ν.prod μ)) atTop (𝓝 0) ∧
          ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  intro P H K μ
  have : Fact (P ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  let Y := GaussianComplexification P X
  have hY : UMD.beta ℝ (GaussianComplexification P X) P ≠ ∞ := by
    rwa [UMD.beta_gaussianComplexification]
  obtain ⟨D, hD, hd, hs⟩ :=
    exists_unconditional_dyadicFrequencyShell_steinhausSeries (d := d) hq hY
  choose A hA hφ using fun k ↦ exists_real_shell_restriction k (D.component k) (hD k)
  let J : Lp X P μ →ₗᵢ[ℝ] Lp Y P μ := (gaussianReal (p := P)).compLpₗᵢ P μ
  have hJ (k) (f) : J (A k f) = D.component k (J f) := hA k f
  have ho : OrthogonalIdempotents A := by
    apply OrthogonalIdempotents.iff_mul_eq.mpr
    intro i j
    apply ContinuousLinearMap.ext
    intro f
    apply J.injective
    split_ifs with hij <;> simp [mul_apply_eq_comp, hJ, hij]
  refine ⟨⟨A, ho⟩, hφ, ?_, ?_⟩
  · rw [ProjectionFamily.unconditional_iff]
    intro f
    apply (J.isometry.isEmbedding.isInducing.hasSum_iff (g := J) (fun k ↦ A k f) f).mp
    simpa only [Function.comp_def, hJ] using hd.hasSum (J f)
  intro Ω _ ν ε hi hε f
  obtain ⟨F, hF, hu, hl⟩ := hs (J f)
  simp only [AddCircle.fourier_one] at hF
  obtain ⟨G, hG, hu', hl'⟩ :=
    independentPhases_infinitePi_addCircle.exists_tendsto_eLpNorm_sum_smul_rademacher
      hi hε J (f := fun k ↦ A k f) (g := fun k ↦ D.component k (J f)) (fun k ↦ hJ k f) hF
  let n := Fintype.card d
  let L := (↑(2 ^ n * (2 ^ n - 1) : ℕ) : ℝ≥0∞) * (9 * H ^ n * UMD.beta ℂ Y P)
  have hc : ENNReal.ofReal (Real.pi / 2) * L ≤ K := by
    have hb : UMD.beta ℂ Y P ≤ ENNReal.ofReal (Real.pi / 2) * UMD.beta ℝ X P := by
      simpa only [Y, UMD.beta_gaussianComplexification] using
        UMD.beta_complex_le_pi_div_two_mul_real (E := Y) (p := P) Fact.out
    unfold L
    grw [hb]
    calc
      _ = 9 * (↑(2 ^ n * (2 ^ n - 1) : ℕ) * ENNReal.ofReal (Real.pi / 2) ^ 2) *
          H ^ n * UMD.beta ℝ X P := by ring
      _ ≤ 9 * 8 ^ n * H ^ n * UMD.beta ℝ X P := by
        gcongr
        exact n.dyadicWhitneyShapeCount_mul_pi_div_two_sq_le
  rw [J.eNorm_map] at hu hl
  refine ⟨G, hG, hu'.trans ?_, hl.trans ?_⟩
  · exact (mul_le_mul_right hu _).trans (by rw [← mul_assoc]; exact mul_le_mul_left hc _)
  · exact (mul_le_mul_right hl' L).trans (by
      rw [← mul_assoc, mul_comm L]; exact mul_le_mul_left hc _)

end TauCeti
