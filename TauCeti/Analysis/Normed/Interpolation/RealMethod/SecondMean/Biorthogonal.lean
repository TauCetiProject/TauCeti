/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Operator
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual

/-!
# Real interpolation of finite projections and coefficient estimates

For the Lions–Peetre second mean space with representation exponents `p₀, p₁`, finite
coordinate operators interpolate with constant one. In particular the norm of the projection
onto a finite biorthogonal system is bounded by the geometric mean of its endpoint norms.
An estimate on the coefficient sums alone incurs one projection factor at each endpoint.

This is the second mean counterpart of the complex interpolation argument in
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal`. The output
measure can differ from the input measure, but both use the representation exponents.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 Ω Ω' ι X₀ X₁ V : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {ν : Measure Ω'}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

/-- **Real interpolation of finite coordinate operators.** When the coordinates and the tests
agree almost everywhere across the three spaces, the operator taking moments against the tests
and synthesizing with the coordinates has norm at most the geometric mean of its endpoint norms. -/
theorem norm_finiteCoordinateOperator_meanSpace_le [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)]
    [Fintype ι] {q₀ q₁ q : ℝ≥0∞}
    [ENNReal.HolderConjugate q₀ p₀] [ENNReal.HolderConjugate q₁ p₁] [ENNReal.HolderConjugate q p]
    {a₀ : ι → Lp 𝕜 p₀ ν} {a₁ : ι → Lp 𝕜 p₁ ν} {a : ι → Lp 𝕜 p ν}
    {b₀ : ι → Lp 𝕜 q₀ μ} {b₁ : ι → Lp 𝕜 q₁ μ} {b : ι → Lp 𝕜 q μ}
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    ‖(finiteCoordinateOperator a b :
        Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (C.MeanSpace θ p₀ p₁) p ν)‖ ≤
      ‖(finiteCoordinateOperator a₀ b₀ : Lp X₀ p₀ μ →L[𝕜] Lp X₀ p₀ ν)‖ ^ (1 - θ) *
        ‖(finiteCoordinateOperator a₁ b₁ : Lp X₁ p₁ μ →L[𝕜] Lp X₁ p₁ ν)‖ ^ θ := by
  have ha (i : ι) := (ha₀ i).symm.trans (ha₁ i)
  have hb (i : ι) := (hb₀ i).symm.trans (hb₁ i)
  refine C.opNorm_bochner_meanSpace_le C hp hp_top _ _ _ (fun g _ ↦ ?_) (fun f g h ↦ ?_)
    fun f g h ↦ ae_map_finiteCoordinateOperator_eq ha₀ hb₀ MeanSpace.toSum C.fstToSum h
  · rw [finiteCoordinateOperator_apply]
    apply firstChaos_le_bochnerUpperEndpoint_of_ae_eq ha
      (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top)
    exact Submodule.sum_mem _ fun i _ ↦ compLp_toSpanSingleton_mem_firstChaos a₁ i _
  · simp only [← C.fstToSum_eq_sndToSum_iff] at h ⊢
    exact ae_map_finiteCoordinateOperator_eq ha hb C.fstToSum C.sndToSum h

variable {α β : ι → Ω → 𝕜} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)

/-- **Real interpolation of finite projections.** Common biorthogonal tests at the endpoints
give a projection at the interpolated exponent with the geometric mean bound. -/
theorem norm_truncation_meanSpace_le [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (t : Finset ι) :
    ‖(h₀.of_inv_eq h₁ Fact.out Fact.out (Ioo_subset_Icc_self hθ.out) hp).truncation
        (C.MeanSpace θ p₀ p₁) t‖ ≤
      ‖h₀.truncation X₀ t‖ ^ (1 - θ) * ‖h₁.truncation X₁ t‖ ^ θ := by
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out (Ioo_subset_Icc_self hθ.out) hp
  simp only [BiorthogonalAt.norm_truncation]
  exact C.norm_finiteCoordinateOperator_meanSpace_le
    (fun i ↦ h.coord_ae_eq_coord h₀ i) (fun i ↦ h.coord_ae_eq_coord h₁ i)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm) hp hp_top

omit [Fact (1 ≤ p)] in
/-- **Real interpolation of estimates between coefficient sums.** Replacing the coordinates
`α` by `γ` costs at most the geometric mean of `K₀ M₀` and `K₁ M₁`, where `Mᵢ` bounds this
replacement on endpoint sums and `Kᵢ` bounds the projection onto the input coordinates. -/
theorem eLpNorm_sum_smul_meanSpace_le {γ : ι → Ω' → 𝕜} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) p₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) p₁ ν)
    {K₀ K₁ M₀ M₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (y : ι → C.MeanSpace θ p₀ p₁) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • y i) p ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  classical
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have hθ' := Ioo_subset_Icc_self hθ.out
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out hθ' hp⟩
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out hθ' hp
  have hγ (i : t) := (hγ₀ i i.property).of_inv_eq (hγ₁ i i.property) hθ' hp
  have hT := C.norm_finiteCoordinateOperator_meanSpace_le
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₀ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₁ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm) hp hp_top
  -- Apply the interpolated operator to a coefficient sum, where it replaces α by γ exactly.
  have heq := finiteCoordinateOperator_sum_toSpanSingleton_compLp _ _
    (fun i : t ↦ (hγ i).toLp (γ i)) (fun i j : t ↦ by
      simpa only [Subtype.ext_iff] using h.integral_toLp_mul_conj (i : ι) j) fun i : t ↦ y i
  rw [← enorm_sum_toSpanSingleton_compLp_toLp hγ y,
    ← enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) y, ← heq]
  refine ContinuousLinearMap.le_of_opENorm_le _ ?_ _
  refine ((enorm_le_ofReal_mul_rpow_mul_rpow_iff zero_le_one hθ').2
    (hT.trans_eq (one_mul _).symm)).trans ?_
  rw [ENNReal.ofReal_one, one_mul]
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ'.2
  gcongr
  · exact (h₀.enorm_finiteCoordinateOperator_le_enorm_truncation_mul
      (fun i : t ↦ hγ₀ i i.property) hM₀).trans (mul_le_mul_left hK₀ _)
  · exact hθ'.1
  · exact (h₁.enorm_finiteCoordinateOperator_le_enorm_truncation_mul
      (fun i : t ↦ hγ₁ i i.property) hM₁).trans (mul_le_mul_left hK₁ _)

end TauCeti.CompatibleCouple
