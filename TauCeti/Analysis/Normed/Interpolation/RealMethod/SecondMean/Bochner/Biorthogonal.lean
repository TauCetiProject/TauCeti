/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner.Map
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Real interpolation of finite coordinate operators

Let `(X₀, X₁)` be a compatible couple of real or complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Write `S(X₀, X₁)` for the second
mean space of Lions and Peetre with representation exponents `p₀, p₁`
(`TauCeti.CompatibleCouple.MeanSpace`). For finitely many scalar coordinates `aᵢ` and tests `bᵢ`,
the coordinate operator `F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) F` (`TauCeti.finiteCoordinateOperator`) acts on
Bochner functions with values in `X₀`, in `X₁` and in `S(X₀, X₁)`. This file bounds its norm on
`Lᵖ(μ; S(X₀, X₁))` by the geometric mean of its norms on the two endpoint spaces. The coordinates
may lie on another measure space, at the same exponents.

* `TauCeti.CompatibleCouple.norm_finiteCoordinateOperator_meanSpace_le`: the bound
  `‖T_θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` for coordinate operators.
* `TauCeti.CompatibleCouple.norm_truncation_meanSpace_le`: the case of biorthogonal projections.
  For independent coordinates of a normalized law this interpolates the norms of the finite
  projections onto random sums, and hence K-convexity constants.
* `TauCeti.CompatibleCouple.eLpNorm_sum_smul_meanSpace_le`: interpolation of an estimate
  `‖∑ᵢ γᵢ xᵢ‖ ≤ M ‖∑ᵢ αᵢ xᵢ‖` between coefficient sums whose coordinates `αᵢ` have biorthogonal
  tests. The norm of the projection onto the coefficient sums enters the constant.

The first bound is an instance of the interpolation of consistent operators between Bochner spaces
(`TauCeti.CompatibleCouple.opNorm_bochner_meanSpace_le`). The corresponding results for the complex
method are in `TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal`. There the
exponents of the coordinates and of the functions are independent of each other. Here they agree,
because the second mean space depends on its representation exponents.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 Ω Ω' ι X₀ X₁ V : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {ν : Measure Ω'} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ} [hθ : Fact (θ ∈ Ioo 0 1)]

/-- **Interpolating finite coordinate operators by the second mean.** Let the coordinates and the
tests agree almost everywhere at the three exponents. Then the norm of the operator
`F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) F` from `Lᵖ(μ; S(X₀, X₁))` to `Lᵖ(ν; S(X₀, X₁))` is at most the geometric mean
of its norms from `L^{p₀}(μ; X₀)` to `L^{p₀}(ν; X₀)` and from `L^{p₁}(μ; X₁)` to
`L^{p₁}(ν; X₁)`. -/
theorem norm_finiteCoordinateOperator_meanSpace_le [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)]
    [Fact (1 ≤ p)] [Fintype ι] {q₀ q₁ q : ℝ≥0∞} [ENNReal.HolderConjugate q₀ p₀]
    [ENNReal.HolderConjugate q₁ p₁] [ENNReal.HolderConjugate q p]
    {a₀ : ι → Lp 𝕜 p₀ ν} {a₁ : ι → Lp 𝕜 p₁ ν} {a : ι → Lp 𝕜 p ν}
    {b₀ : ι → Lp 𝕜 q₀ μ} {b₁ : ι → Lp 𝕜 q₁ μ} {b : ι → Lp 𝕜 q μ}
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    ‖(finiteCoordinateOperator a b :
        Lp (C.MeanSpace θ p₀ p₁) p μ →L[𝕜] Lp (C.MeanSpace θ p₀ p₁) p ν)‖ ≤
      ‖(finiteCoordinateOperator a₀ b₀ : Lp X₀ p₀ μ →L[𝕜] Lp X₀ p₀ ν)‖ ^ (1 - θ) *
        ‖(finiteCoordinateOperator a₁ b₁ : Lp X₁ p₁ μ →L[𝕜] Lp X₁ p₁ ν)‖ ^ θ := by
  have ha (i : ι) : a₀ i =ᵐ[ν] a₁ i := (ha₀ i).symm.trans (ha₁ i)
  have hb (i : ι) : b₀ i =ᵐ[μ] b₁ i := (hb₀ i).symm.trans (hb₁ i)
  refine C.opNorm_bochner_meanSpace_le C hp hp_top _ _ _
    (fun g _ ↦ finiteCoordinateOperator_mem_bochnerUpperEndpoint ha
      (mt (eq_top_iff_of_inv_eq hθ.out hp).2 hp_top) g) (fun f g h ↦ ?_)
    fun f g h ↦ ae_map_finiteCoordinateOperator_eq ha₀ hb₀ MeanSpace.toSum C.fstToSum h
  -- Two values agree in the ambient space exactly when they agree in the Banach space `X₀ + X₁`.
  simp only [← C.fstToSum_eq_sndToSum_iff] at h ⊢
  exact ae_map_finiteCoordinateOperator_eq ha hb C.fstToSum C.sndToSum h

variable {α β : ι → Ω → 𝕜} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)

/-- **Interpolating finite projections by the second mean.** For coordinates with common
biorthogonal tests at both endpoint exponents, the projection of `Lᵖ(μ; S(X₀, X₁))` onto finitely
many coordinates has norm at most the geometric mean of the norms of the projections of
`L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)` onto the same coordinates. -/
theorem norm_truncation_meanSpace_le [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [Fact (1 ≤ p)]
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

/-- **Interpolating estimates between coefficient sums by the second mean.** Let the coordinates
`αᵢ` have common biorthogonal tests at the exponents `p₀` and `p₁`. If
`‖∑ᵢ γᵢ xᵢ‖_{p₀} ≤ M₀ ‖∑ᵢ αᵢ xᵢ‖_{p₀}` for coefficients in `X₀` and
`‖∑ᵢ γᵢ xᵢ‖_{p₁} ≤ M₁ ‖∑ᵢ αᵢ xᵢ‖_{p₁}` for coefficients in `X₁`, then coefficients in `S(X₀, X₁)`
satisfy the estimate in `Lᵖ` with constant `(K₀ M₀) ^ (1 - θ) (K₁ M₁) ^ θ`, where `K₀` and `K₁`
bound the projections onto the coordinates `αᵢ`. The constants may be infinite. -/
theorem eLpNorm_sum_smul_meanSpace_le {γ : ι → Ω' → 𝕜} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) p₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) p₁ ν) {K₀ K₁ M₀ M₁ : ℝ≥0∞}
    (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (y : ι → C.MeanSpace θ p₀ p₁) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • y i) p ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  let : NormedSpace ℝ (C.MeanSpace θ p₀ p₁) := .restrictScalars ℝ 𝕜 _
  have hθ' := Ioo_subset_Icc_self hθ.out
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out hθ' hp⟩
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out hθ' hp
  have hγ₀' (i : t) : MemLp (γ i) p₀ ν := hγ₀ i i.property
  have hγ₁' (i : t) : MemLp (γ i) p₁ ν := hγ₁ i i.property
  have hγ (i : t) : MemLp (γ i) p ν := (hγ₀' i).of_inv_eq (hγ₁' i) hθ' hp
  exact h.eLpNorm_sum_smul_le_of_norm_finiteCoordinateOperator_le hθ' h₀ h₁ hγ₀' hγ₁' hγ
    (C.norm_finiteCoordinateOperator_meanSpace_le
      (fun i ↦ (hγ i).coeFn_toLp.trans (hγ₀' i).coeFn_toLp.symm)
      (fun i ↦ (hγ i).coeFn_toLp.trans (hγ₁' i).coeFn_toLp.symm)
      (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
      (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
      hp hp_top) hK₀ hK₁ hM₀ hM₁ y

end TauCeti.CompatibleCouple
