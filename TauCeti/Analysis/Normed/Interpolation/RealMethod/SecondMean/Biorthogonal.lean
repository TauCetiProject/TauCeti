/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Operator
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Real interpolation of coordinate operators and coefficient estimates

Let `p₀, p₁` be the representation exponents of the Lions–Peetre second mean space and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Let `T₀ᵢ : X₀ → Y₀`
and `T₁ᵢ : X₁ → Y₁` be finitely many pairs of bounded operators between Banach spaces that agree on
`X₀ ∩ X₁`. They induce operators `Tᵢ` between the second mean spaces of the two couples. For scalar
coordinates `aᵢ` and tests `bᵢ`, the diagonal coordinate operators `F ↦ ∑ᵢ aᵢ Tᵢ (∫ conj(bᵢ) F)`
(`TauCeti.diagonalCoordinateOperator`) interpolate with constant one
(`TauCeti.CompatibleCouple.norm_diagonalCoordinateOperator_meanSpace_le`). In particular the norm of
the projection onto a finite biorthogonal system is bounded by the geometric mean of its endpoint
norms (`TauCeti.CompatibleCouple.norm_truncation_meanSpace_le`).

An estimate `‖∑ᵢ γᵢ Tᵢ xᵢ‖ ≤ M ‖∑ᵢ αᵢ xᵢ‖` on the coefficient sums alone incurs one projection
factor at each endpoint (`TauCeti.CompatibleCouple.eLpNorm_sum_smul_map_meanSpace_le`).

This is the second mean counterpart of the complex interpolation argument in
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal`. The output
measure can differ from the input measure, but both use the representation exponents.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17, 7.5.16–7.5.17 and 8.4.4, pp. 118–121, 141–142 and 213–214.
-/

public section

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 Ω Ω' ι X₀ X₁ V Y₀ Y₁ W : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedSpace ℝ Y₀] [IsScalarTower ℝ 𝕜 Y₀]
  [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁]
  [CompleteSpace Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ W)
  {μ : Measure Ω} {ν : Measure Ω'}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

section Operator

variable [Fintype ι] {q₀ q₁ q : ℝ≥0∞}
  [ENNReal.HolderConjugate q₀ p₀] [ENNReal.HolderConjugate q₁ p₁] [ENNReal.HolderConjugate q p]
  {a₀ : ι → Lp 𝕜 p₀ ν} {a₁ : ι → Lp 𝕜 p₁ ν} {a : ι → Lp 𝕜 p ν}
  {b₀ : ι → Lp 𝕜 q₀ μ} {b₁ : ι → Lp 𝕜 q₁ μ} {b : ι → Lp 𝕜 q μ}

/-- **Real interpolation of diagonal coordinate operators.** Let the coordinates and the tests agree
almost everywhere across the three spaces, and let `T₀ᵢ : X₀ → Y₀` and `T₁ᵢ : X₁ → Y₁` agree on
`X₀ ∩ X₁`. The operator that takes moments against the tests, applies to the `i`-th moment the map
of second mean spaces induced by `T₀ᵢ` and `T₁ᵢ`, and synthesizes with the coordinates has norm at
most the geometric mean of the norms of the corresponding operators at the endpoints. -/
theorem norm_diagonalCoordinateOperator_meanSpace_le [NormedSpace ℝ (D.MeanSpace θ p₀ p₁)]
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i)
    {T₀ : ι → X₀ →L[𝕜] Y₀} {T₁ : ι → X₁ →L[𝕜] Y₁}
    (hT : ∀ i, ∀ x : C.inter, D.fstToSum (T₀ i (C.interFst x)) = D.sndToSum (T₁ i (C.interSnd x)))
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    ‖(diagonalCoordinateOperator a b fun i ↦ MeanSpace.map θ p₀ p₁ (T₀ i) (T₁ i) (hT i) :
        Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (D.MeanSpace θ p₀ p₁) p ν)‖ ≤
      ‖(diagonalCoordinateOperator a₀ b₀ T₀ : Lp X₀ p₀ μ →L[𝕜] Lp Y₀ p₀ ν)‖ ^ (1 - θ) *
        ‖(diagonalCoordinateOperator a₁ b₁ T₁ : Lp X₁ p₁ μ →L[𝕜] Lp Y₁ p₁ ν)‖ ^ θ := by
  have ha (i : ι) := (ha₀ i).symm.trans (ha₁ i)
  have hb (i : ι) := (hb₀ i).symm.trans (hb₁ i)
  refine C.opNorm_bochner_meanSpace_le D hp hp_top _ _ _
    (fun g _ ↦ firstChaos_le_bochnerUpperEndpoint_of_ae_eq ha
      (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top) (diagonalCoordinateOperator_mem_firstChaos ..))
    (fun f g h ↦ ?_) fun f u h ↦ ?_
  · simp only [← D.fstToSum_eq_sndToSum_iff]
    exact ae_map_diagonalCoordinateOperator_eq ha hb D.fstToSum D.sndToSum fun i ↦
      h.mono fun ω hω ↦ by simpa using hT i ⟨(f ω, g ω), C.mem_inter_iff.2 hω⟩
  · refine ae_map_diagonalCoordinateOperator_eq (F := f)
      (F' := (C.bochnerCouple p₀ p₁ μ).interFst u) ha₀ hb₀
      (MeanSpace.toSum (C := D) (θ := θ) (p₀ := p₀) (p₁ := p₁)) D.fstToSum fun i ↦ ?_
    filter_upwards [h] with ω hω
    rw [MeanSpace.toSum_apply, MeanSpace.toSumₗ_map, ← MeanSpace.toSum_apply, hω]
    exact C.sumLift_fstToSum _ _ (hT i) _

/-- **Real interpolation of finite coordinate operators.** When the coordinates and the tests
agree almost everywhere across the three spaces, the operator taking moments against the tests
and synthesizing with the coordinates has norm at most the geometric mean of its endpoint norms. -/
theorem norm_finiteCoordinateOperator_meanSpace_le [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)]
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    ‖(finiteCoordinateOperator a b :
        Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (C.MeanSpace θ p₀ p₁) p ν)‖ ≤
      ‖(finiteCoordinateOperator a₀ b₀ : Lp X₀ p₀ μ →L[𝕜] Lp X₀ p₀ ν)‖ ^ (1 - θ) *
        ‖(finiteCoordinateOperator a₁ b₁ : Lp X₁ p₁ μ →L[𝕜] Lp X₁ p₁ ν)‖ ^ θ := by
  simpa only [MeanSpace.map_id, diagonalCoordinateOperator_id] using
    C.norm_diagonalCoordinateOperator_meanSpace_le C ha₀ ha₁ hb₀ hb₁
      (T₀ := fun _ ↦ .id 𝕜 X₀) (T₁ := fun _ ↦ .id 𝕜 X₁)
      (fun _ x ↦ by simpa only [id_apply] using C.fstToSum_interFst x) hp hp_top

end Operator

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
/-- **Real interpolation of estimates for diagonal actions on coefficient sums.** Let
`T₀ᵢ : X₀ → Y₀` and `T₁ᵢ : X₁ → Y₁` agree on `X₀ ∩ X₁`, and let `Tᵢ` be the map of second mean
spaces they induce. Replacing `∑ᵢ αᵢ yᵢ` by `∑ᵢ γᵢ Tᵢ yᵢ` costs at most the geometric mean of
`K₀ M₀` and `K₁ M₁`, where `M₀` and `M₁` bound the replacement of `αᵢ` by `γᵢ T₀ᵢ` and by `γᵢ T₁ᵢ`
on the endpoint sums, and `K₀` and `K₁` bound the projections onto the input coordinates, which have
common biorthogonal tests at both endpoint exponents. The constants may be infinite. -/
theorem eLpNorm_sum_smul_map_meanSpace_le {γ : ι → Ω' → 𝕜} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) p₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) p₁ ν)
    {T₀ : ι → X₀ →L[𝕜] Y₀} {T₁ : ι → X₁ →L[𝕜] Y₁}
    (hT : ∀ i, ∀ x : C.inter, D.fstToSum (T₀ i (C.interFst x)) = D.sndToSum (T₁ i (C.interSnd x)))
    {K₀ K₁ M₀ M₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₀ i (x i)) p₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₁ i (x i)) p₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (y : ι → C.MeanSpace θ p₀ p₁) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • MeanSpace.map θ p₀ p₁ (T₀ i) (T₁ i) (hT i) (y i)) p ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  let := NormedSpace.restrictScalars ℝ 𝕜 (D.MeanSpace θ p₀ p₁)
  have hθ' := Ioo_subset_Icc_self hθ.out
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out hθ' hp⟩
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out hθ' hp
  have hγ (i : t) := (hγ₀ i i.property).of_inv_eq (hγ₁ i i.property) hθ' hp
  refine h.eLpNorm_sum_smul_le_of_norm_diagonalCoordinateOperator_le h₀ h₁ hγ
    (fun i ↦ hγ₀ i i.property) (fun i ↦ hγ₁ i i.property) hK₀ hK₁ hM₀ hM₁ hθ' ?_ y
  exact C.norm_diagonalCoordinateOperator_meanSpace_le D
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₀ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₁ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
    (fun i : t ↦ hT i) hp hp_top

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
  simpa only [MeanSpace.map_id, id_apply] using
    C.eLpNorm_sum_smul_map_meanSpace_le C h₀ h₁ hγ₀ hγ₁ (T₀ := fun _ ↦ .id 𝕜 X₀)
      (T₁ := fun _ ↦ .id 𝕜 X₁) (fun _ x ↦ by simpa only [id_apply] using C.fstToSum_interFst x)
      hK₀ hK₁ hM₀ hM₁ hp hp_top y

end TauCeti.CompatibleCouple
