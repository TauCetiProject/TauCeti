/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Biorthogonal
public import TauCeti.Analysis.Normed.Module.TypeCotype.Biorthogonal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation

/-!
# Cotype and mask constants of the second mean space

Let `S` be the Lions–Peetre second mean space at `θ` with representation exponents `p₀, p₁`
and let `1 / p = (1 - θ) / p₀ + θ / p₁`, with `p` finite. Suppose the projections onto sums
of independent copies of a scalar law have norms bounded by `K₀, K₁` on the endpoint Bochner
spaces. For real signs and uniform phases the coordinates themselves supply the common
biorthogonal tests by `MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`.

* The matched cotype constant of `S` is bounded by the geometric mean of `Kᵢ cᵢ`, where
  `cᵢ` is the matched cotype constant at `pᵢ`. The bound also holds at each fixed length.
* The full and triangular mask constants of `S` are bounded by the geometric means of
  `Kᵢ² Mᵢ`, where `Mᵢ` is the corresponding endpoint mask constant. The square comes from
  projecting in each of the two independent variables.

These are the real method counterparts of the bounds in
`TauCeti.Analysis.Normed.Module.TypeCotype.ComplexMethod`. They apply over both scalar fields.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 X₀ X₁ V : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {ν : Measure 𝕜}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

/-- **Real interpolation of cotype at fixed length.** Each endpoint incurs the norm of the
projection onto the sums of that length, with no uniform boundedness assumption. -/
theorem cotypeAt_meanSpace_le {n : ℕ} {β : Fin n → (Fin n → 𝕜) → 𝕜}
    (h₀ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β p₀ (Measure.pi fun _ ↦ ν))
    (h₁ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) β p₁ (Measure.pi fun _ ↦ ν))
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    cotypeAt (C.MeanSpace θ p₀ p₁) ν p p n ≤
      (‖h₀.truncation X₀ Finset.univ‖ₑ * cotypeAt X₀ ν p₀ p₀ n) ^ (1 - θ) *
        (‖h₁.truncation X₁ Finset.univ‖ₑ * cotypeAt X₁ ν p₁ p₁ n) ^ θ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ.out) hp⟩
  rw [cotypeAt_def]
  refine iSup_le fun y ↦ ENNReal.div_le_of_le_mul ?_
  -- Replacing coordinate functions by point indicators extracts the tuple in counting Lᵖ.
  have h := C.eLpNorm_sum_smul_meanSpace_le h₀ h₁ (t := Finset.univ)
    (ν := (Measure.count : Measure (Fin n))) (γ := fun i j : Fin n ↦ if j = i then (1 : 𝕜) else 0)
    (M₀ := cotypeAt X₀ ν p₀ p₀ n) (M₁ := cotypeAt X₁ ν p₁ p₁ n)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ .of_discrete) le_rfl le_rfl
    (fun x ↦ ?_) (fun x ↦ ?_) hp hp_top y
  · simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      eLpNorm_count_eq_enorm_toLp, ofReal_norm, ← lawNorm_def] using h
  all_goals
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      eLpNorm_count_eq_enorm_toLp, ← lawNorm_def]
    rw [← ofReal_norm]
  · exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₀ x
  · exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₁ x

variable {β : ∀ n, Fin n → (Fin n → 𝕜) → 𝕜}
  (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₀ (Measure.pi fun _ ↦ ν))
  (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → 𝕜) ↦ z i) (β n) p₁ (Measure.pi fun _ ↦ ν))
  {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
  (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

include hK₀ hK₁ hp hp_top

/-- **Real interpolation of cotype.** Uniform bounds for the endpoint projections give a
uniform bound for the matched cotype constant of the second mean space. -/
theorem cot_meanSpace_le :
    cot (C.MeanSpace θ p₀ p₁) ν p p ≤
      (K₀ * cot X₀ ν p₀ p₀) ^ (1 - θ) * (K₁ * cot X₁ ν p₁ p₁) ^ θ := by
  rw [cot_def]
  refine iSup_le fun n ↦ (cotypeAt_meanSpace_le C (h₀ n) (h₁ n) hp hp_top).trans ?_
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.out.2.le
  gcongr
  exacts [hK₀ n, cotypeAt_le_cot n, hθ.out.1.le, hK₁ n, cotypeAt_le_cot n]

/-- **Real interpolation of masks.** Both full and lower triangular masks interpolate at
the cost of the square of the geometric mean of the endpoint projection bounds. -/
theorem maskConst_meanSpace_le [SigmaFinite ν] (M : Mask) :
    maskConst (C.MeanSpace θ p₀ p₁) M ν p ≤
      (K₀ ^ 2 * maskConst X₀ M ν p₀) ^ (1 - θ) * (K₁ ^ 2 * maskConst X₁ M ν p₁) ^ θ := by
  refine maskConst_le_of_forall fun n y a ha ↦ ?_
  rw [doubleNorm_smul_eq_eLpNorm_sum, doubleNorm_eq_eLpNorm_sum]
  have b₀ := (h₀ n).prod (h₀ n)
  have b₁ := (h₁ n).prod (h₁ n)
  refine C.eLpNorm_sum_smul_meanSpace_le b₀ b₁ (t := Finset.univ)
    (γ := fun (k : Fin n × Fin n) (z : (Fin n → 𝕜) × (Fin n → 𝕜)) ↦ z.1 k.1 * z.2 k.2 * a k)
    (M₀ := maskConst X₀ M ν p₀) (M₁ := maskConst X₁ M ν p₁)
    (fun k _ ↦ (b₀.memLp_left k).mul_const (a k)) (fun k _ ↦ (b₁.memLp_left k).mul_const (a k))
    ((h₀ n).enorm_truncation_prod_univ_le (hK₀ n)) ((h₁ n).enorm_truncation_prod_univ_le (hK₁ n))
    (fun x ↦ ?_) (fun x ↦ ?_) hp hp_top y
  · rw [← doubleNorm_smul_eq_eLpNorm_sum, ← doubleNorm_eq_eLpNorm_sum]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (h₀ n) ha x
  · rw [← doubleNorm_smul_eq_eLpNorm_sum, ← doubleNorm_eq_eLpNorm_sum]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (h₁ n) ha x

end TauCeti.TypeCotype
