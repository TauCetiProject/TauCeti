/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Randomized
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Analysis.Fourier.FinsetSum

/-!
# Randomized rectangular frequency projections

A line Hilbert multiplier bound `C` controls finite sums of arbitrary rectangular frequency
projections, randomized by independent uniform phases, with constant `C^d`. The rectangles
may overlap, have unrelated side lengths, or be empty. The estimate holds on the full inverse
Fourier core, for arbitrary complex Banach fibres and `1 ≤ p ≤ ∞`.

The constant is independent of the number of rectangles. These family estimates allow
rectangular projections to localize randomized frequency decompositions and mixed derivatives
of multiplier symbols. They follow from the alternating-corner representation: independent
translations of the tensor Hilbert symbol retain its randomized bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

variable {d ι X : Type*} [Fintype d] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

omit [CompleteSpace X] in
private theorem rectangle_fourierInv_corner_sum [DecidableEq d]
    (a b : d → ℝ) (hab : ∀ i, a i ≤ b i)
    (g : EuclideanSpace ℝ d → X)
    (t : Finset d → EuclideanSpace ℝ d)
    (ht : ∀ s i, t s i = if i ∈ s then b i else a i)
    (hi : ∀ s, Integrable (fun ξ : EuclideanSpace ℝ d ↦
      (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s) i)) • g ξ)) :
    𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X a b ξ (g ξ)) =
      (Complex.I / 2) ^ Fintype.card d •
        ∑ s ∈ (Finset.univ : Finset d).powerset,
          (-1 : ℂ) ^ s.card •
            𝓕⁻ (fun ξ ↦ (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s) i)) • g ξ) := by
  have heq : (fun ξ ↦ rectangleProjectionSymbol X a b ξ (g ξ)) =ᵐ[volume]
      (Complex.I / 2) ^ Fintype.card d •
        ∑ s ∈ (Finset.univ : Finset d).powerset,
          (-1 : ℂ) ^ s.card •
            (fun ξ : EuclideanSpace ℝ d ↦
              (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s) i)) • g ξ) := by
    filter_upwards [rectangleProjectionSymbol_ae_eq_sum_rieszSymbol_prod (X := X) hab]
      with ξ hξ
    have hprod (s : Finset d) : (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s) i)) =
        (∏ i ∈ Finset.univ \ s, rieszSymbol (1 : ℝ) (ξ i - a i)) *
          ∏ i ∈ s, rieszSymbol (1 : ℝ) (ξ i - b i) := by
      simp only [PiLp.add_apply, PiLp.neg_apply]
      simp only [ht, ← sub_eq_add_neg,
        apply_ite, Finset.prod_ite, Finset.filter_mem_eq_inter,
        Finset.filter_notMem_eq_sdiff]
      rw [Finset.univ_inter, mul_comm]
    simpa only [map_smul, map_sum, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.id_apply, Pi.smul_apply, Finset.sum_apply, hprod,
      smul_smul, mul_assoc] using
      congrArg (ContinuousLinearMap.apply ℂ X (g ξ)) hξ
  rw [funext (Real.fourierInv_congr_ae heq), Real.fourierInv_const_smul]
  congr 1
  have hs := VectorFourier.fourierIntegral_finsetSum (μ := volume)
    (L := -innerₗ (EuclideanSpace ℝ d)) Real.continuous_fourierChar (by
      simpa only [LinearMap.neg_apply, innerₗ_apply_apply, Pi.neg_def] using
        (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ d)).neg)
    (Finset.univ : Finset d).powerset (fun s _ ↦ (hi s).smul ((-1 : ℂ) ^ s.card))
  ext x
  simpa only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply,
    neg_neg, Finset.sum_apply, Real.fourierInv_eq, Pi.smul_apply,
    smul_comm _ ((-1 : ℂ) ^ _), integral_smul] using congrFun hs x

omit [CompleteSpace X] in
private theorem rectangle_randomized_corner_sum [DecidableEq d]
    (a b : ι → d → ℝ) (hab : ∀ j i, a j i ≤ b j i)
    (g : ι → EuclideanSpace ℝ d → X)
    (t : Finset d → ι → EuclideanSpace ℝ d)
    (ht : ∀ s j i, t s j i = if i ∈ s then b j i else a j i)
    (hi : ∀ j s, Integrable
      (fun ξ ↦ (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s j) i)) • g j ξ)) :
    (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
      ∑ j, (z.2 j : ℂ) •
        𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (a j) (b j) ξ (g j ξ)) z.1) =
      (Complex.I / 2) ^ Fintype.card d •
        ∑ s ∈ (Finset.univ : Finset d).powerset, (-1 : ℂ) ^ s.card •
          (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
            ∑ j, (z.2 j : ℂ) •
              𝓕⁻ (fun ξ ↦ (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s j) i)) • g j ξ) z.1) := by
  ext z
  simp only [rectangle_fourierInv_corner_sum (a _) (b _) (hab _) (g _)
    (fun s ↦ t s _) (fun s i ↦ ht s _ i) (hi _), Pi.smul_apply, Finset.sum_apply,
    Finset.smul_sum, smul_comm _ ((Complex.I / 2) ^ Fintype.card d)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm (z.2 j : ℂ) ((-1 : ℂ) ^ s.card)]

private theorem randomized_rectangleProjection_le_of_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : ι → d → ℝ) (hab : ∀ j i, a j i ≤ b j i)
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ j, Integrable (g j))
    (hgp : ∀ j, MemLp (𝓕⁻ (g j)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
      ∑ j, (z.2 j : ℂ) •
        𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (a j) (b j) ξ (g j ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C ^ Fintype.card d * eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
        ∑ j, (z.2 j : ℂ) • 𝓕⁻ (g j) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  let t (s : Finset d) (j : ι) : EuclideanSpace ℝ d :=
    WithLp.toLp 2 (fun i ↦ if i ∈ s then b j i else a j i)
  let F (s : Finset d) (z : EuclideanSpace ℝ d × (ι → Circle)) :=
    ∑ j, (z.2 j : ℂ) •
      𝓕⁻ (fun ξ ↦ (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s j) i)) • g j ξ) z.1
  have hb := h.rieszSymbol_prod (d := d) ((zero_lt_one.trans_le hp).ne')
  have hF (s : Finset d) : eLpNorm (F s) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C ^ Fintype.card d * eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
        ∑ j, (z.2 j : ℂ) • 𝓕⁻ (g j) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
    simpa only [F, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ENNReal.coe_pow] using
      hb.randomized_fourierInv_comp_add_le (ν := ν) (fun j ↦ -t s j) g hg hgp
  have hi (j : ι) (s : Finset d) : Integrable
      (fun ξ ↦ (∏ i, rieszSymbol (1 : ℝ) ((ξ + -t s j) i)) • g j ξ) := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.refl_apply] using
      (hb.comp_affine (ContinuousLinearEquiv.refl ℝ _) (-t s j)).isFourierSymbol.integrable_apply
        (hg j)
  have heq : (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
      ∑ j, (z.2 j : ℂ) •
        𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (a j) (b j) ξ (g j ξ)) z.1) =
      (Complex.I / 2) ^ Fintype.card d •
        ∑ s ∈ (Finset.univ : Finset d).powerset, (-1 : ℂ) ^ s.card • F s :=
    rectangle_randomized_corner_sum a b hab g t (fun _ _ _ ↦ rfl) hi
  have hc : ‖(Complex.I / 2) ^ Fintype.card d‖ₑ =
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card d := by
    rw [eNorm_pow]
    congr 1
    rw [eNorm_eq_nnNorm, nnNorm_div]
    norm_num
  rw [heq, eLpNorm_const_smul, hc]
  calc
    _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card d *
        ∑ _s ∈ (Finset.univ : Finset d).powerset,
          (C ^ Fintype.card d * eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
            ∑ j, (z.2 j : ℂ) • 𝓕⁻ (g j) z.1) p
            (volume.prod (Measure.pi fun _ : ι ↦ ν))) := by
      exact mul_le_mul_right ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun s _ ↦ by
        simpa [eLpNorm_const_smul, eNorm_pow, eNorm_eq_nnNorm] using hF s)) _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powerset, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_pow]
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- A line Hilbert bound controls arbitrary finite families of rectangular frequency
projections after independent phase randomization, with the dimension-th power of the
bound. The rectangles need not be disjoint or nonempty, and the exponent may be infinity. -/
theorem FourierMultiplierBound.randomized_rectangleProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : ι → d → ℝ)
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ j, Integrable (g j))
    (hgp : ∀ j, MemLp (𝓕⁻ (g j)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
      ∑ j, (z.2 j : ℂ) •
        𝓕⁻ (fun ξ ↦ rectangleProjectionSymbol X (a j) (b j) ξ (g j ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C ^ Fintype.card d * eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦
        ∑ j, (z.2 j : ℂ) • 𝓕⁻ (g j) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  have heq (j : ι) : rectangleProjectionSymbol X (a j) (b j) =
      rectangleProjectionSymbol X (a j) (fun i ↦ max (a j i) (b j i)) := by
    ext ξ x
    have hmem : (∀ i, a j i < ξ i ∧ ξ i < b j i) ↔
        (∀ i, a j i < ξ i ∧ ξ i < max (a j i) (b j i)) := by
      simp only [lt_max_iff]
      constructor
      · exact fun h i ↦ ⟨(h i).1, Or.inr (h i).2⟩
      · intro h i
        exact ⟨(h i).1, (h i).2.resolve_left (not_lt_of_ge (h i).1.le)⟩
    rw [rectangleProjectionSymbol_apply, rectangleProjectionSymbol_apply, hmem]
  simp_rw [heq]
  exact randomized_rectangleProjection_le_of_le h hp a _
    (fun _ _ ↦ le_max_left _ _) g hg hgp

end TauCeti
