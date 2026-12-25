/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Matrix
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Probability.Martingale.TypeCotype.Matrix
import TauCeti.Probability.Martingale.TypeCotype.OnCover

/-!
# Complex interpolation of martingale type and cotype

For a compatible couple of complex Banach spaces `(X₀, X₁)`, martingale type and cotype
interpolate at the exponent `1 / p = (1 - θ) / p₀ + θ / p₁`, where `0 < θ < 1`:

* `martingaleTypeBound_complexMethodSpace` gives type `p` with constant
  `2 C₀ ^ (1 - θ) C₁ ^ θ` from diagonal type bounds at finite endpoint exponents;
* `martingaleCotypeBound_complexMethodSpace` gives cotype `p` with constant
  `C₀ ^ (1 - θ) C₁ ^ θ` from diagonal cotype bounds at finite endpoint exponents;
* `martingaleCotypeBound_complexMethodSpace_top_right` and
  `martingaleCotypeBound_complexMethodSpace_top_left` allow either cotype endpoint to be
  infinite, using the universal maximal-jump bound with constant `2` there.

The bounds are uniform over sample spaces, filtrations and horizons. They follow by testing
on finite probability spaces and interpolating the scalar matrices of conditional differences
and synthesis. The finite-matrix theorem allows arbitrary atom masses, including zero masses.
This is the complex-method counterpart of the second-mean argument in
`TauCeti.Probability.Martingale.TypeCotype.Interpolation`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 3.5, pp. 238–244, and Proposition 2.4.17, p. 113.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorems 4.1.2 and 5.1.2.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)]

section FiniteTests

variable {K : Type} [Finite K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}

private theorem eLpNorm_le_jumpNorm_of_complexMethodSpace (hθ : θ ∈ Set.Ioo 0 1)
    (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁)
    {f : ℕ → K → C.ComplexMethodSpace θ} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) p ν ≤
      ↑(2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) * eLpNorm (jumpNorm f n p.toReal) p ν := by
  let := Fintype.ofFinite K
  classical
  have hp_top : p ≠ ∞ := ne_top_of_inv_eq hθ hp₀' hp
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ) hp
  -- Interpolate synthesis, then apply it to the differences of the martingale.
  have key := CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le (C := C)
    (ρ := ν.prod Measure.count) (σ := ν) hθ hp
    (fun x (z : K × Fin (n + 1)) ↦ (diffCoeff ν F z.2 x z.1 : ℂ))
    (fun u ↦ by simpa only [Complex.coe_smul, ENNReal.ofReal_toReal hp₀'] using
      h₀.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₀).resolve_left hp₀') n u)
    (fun u ↦ by simpa only [Complex.coe_smul, ENNReal.ofReal_toReal hp₁'] using
      h₁.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₁).resolve_left hp₁') n u)
    (fun z ↦ jumpDiff f z.2 z.1)
  simp only [Complex.coe_smul] at key
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      hf.ae_condDiff_jumpDiff_eq] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  have hR := eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n
    (ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top)
  rw [ENNReal.ofReal_toReal hp_top] at hR
  rw [eLpNorm_congr_ae hL, ← hR] at key
  refine key.trans_eq ?_
  rw [mul_comm 2 C₀, mul_comm 2 C₁, mul_comm 2 (C₀ ^ (1 - θ) * C₁ ^ θ)]
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le]
  rw [ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1.le hθ.2.le]

omit [Finite K] in
private theorem eLpNorm_jumpNorm_le_of_complexMethodSpace [Fintype K] (hθ : θ ∈ Set.Ioo 0 1)
    (hp_top : p ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0} {n : ℕ}
    (h₀ : ∀ u : K → X₀, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₀
      (ν.prod Measure.count) ≤ C₀ * eLpNorm u p₀ ν)
    (h₁ : ∀ u : K → X₁, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₁
      (ν.prod Measure.count) ≤ C₁ * eLpNorm u p₁ ν)
    {f : ℕ → K → C.ComplexMethodSpace θ} (hf : Martingale f F ν) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ) hp
  -- Interpolate the difference matrix, then apply it to the terminal value.
  have key := CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le (C := C)
    (ρ := ν) (σ := ν.prod Measure.count) hθ hp
    (fun (z : K × Fin (n + 1)) y ↦ (diffCoeff ν F z.2 z.1 y : ℂ))
    (by simpa only [Complex.coe_smul] using h₀) (by simpa only [Complex.coe_smul] using h₁) (f n)
  simp only [Complex.coe_smul] at key
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (hf.ae_condDiff_eq_jumpDiff (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  have hR := eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n
    (ENNReal.toReal_pos (one_pos.trans_le hp1).ne' hp_top)
  rw [ENNReal.ofReal_toReal hp_top] at hR
  rw [eLpNorm_congr_ae hL, ← hR] at key
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le] using key

end FiniteTests

/-- **Martingale type interpolates under the complex method.** Diagonal type bounds at
finite endpoint exponents `p₀, p₁ ≥ 1` give type at the interpolated exponent `p` on
`[X₀, X₁]_θ`, with constant `2 C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_complexMethodSpace (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal
      (2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) :=
  martingaleTypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ hp₀' hp)] using
      eLpNorm_le_jumpNorm_of_complexMethodSpace (ν := ν) hθ hp₀' hp₁' hp h₀ h₁ hf n

/-- **Martingale cotype interpolates under the complex method.** Diagonal cotype bounds at
finite endpoint exponents `p₀, p₁ ≥ 1` give cotype at the interpolated exponent `p` on
`[X₀, X₁]_θ`, with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_complexMethodSpace (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ hp₀' hp)] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ (ne_top_of_inv_eq hθ hp₀' hp) hp
        (fun u ↦ by simpa only [ENNReal.ofReal_toReal hp₀'] using
          h₀.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₀).resolve_left hp₀') n u)
        (fun u ↦ by simpa only [ENNReal.ofReal_toReal hp₁'] using
          h₁.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₁).resolve_left hp₁') n u) hf

/-- **Complex interpolation of cotype with an infinite second endpoint.** If `X₀` has
diagonal cotype `p₀ < ∞`, then `[X₀, X₁]_θ` has cotype `p₀ / (1 - θ)` with constant
`C₀ ^ (1 - θ) 2 ^ θ`, for any complex Banach space `X₁`. -/
theorem martingaleCotypeBound_complexMethodSpace_top_right (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀' : p₀ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) {C₀ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (C₀ ^ (1 - θ) * 2 ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    simpa using hp
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ hp₀' hp')] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ (ne_top_of_inv_eq hθ hp₀' hp') hp'
        (fun u ↦ by simpa only [ENNReal.ofReal_toReal hp₀'] using
          h₀.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₀).resolve_left hp₀') n u)
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u) hf

/-- **Complex interpolation of cotype with an infinite first endpoint.** If `X₁` has
diagonal cotype `p₁ < ∞`, then `[X₀, X₁]_θ` has cotype `p₁ / θ` with constant
`2 ^ (1 - θ) C₁ ^ θ`, for any complex Banach space `X₀`. -/
theorem martingaleCotypeBound_complexMethodSpace_top_left (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (2 ^ (1 - θ) * C₁ ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    simpa using hp
  have hp_top : p ≠ ∞ := fun h ↦ hp₁' ((eq_top_iff_of_inv_eq hθ hp').1 h).2
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ hp_top hp'
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u)
        (fun u ↦ by simpa only [ENNReal.ofReal_toReal hp₁'] using
          h₁.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy p₁).resolve_left hp₁') n u) hf

end TauCeti
