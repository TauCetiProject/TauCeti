/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation

/-!
# Complex interpolation of coordinate operators and coefficient estimates

Let `(X₀, X₁)` and `(Y₀, Y₁)` be compatible couples of complex Banach spaces, let `0 < θ < 1`, and
let `1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Let `T₀ᵢ : X₀ → Y₀` and
`T₁ᵢ : X₁ → Y₁` be finitely many pairs of bounded operators that agree on `X₀ ∩ X₁`, and let
`Tᵢ : [X₀, X₁]_θ → [Y₀, Y₁]_θ` be the operators they induce. For scalar coordinates `aᵢ` and tests
`bᵢ`, the diagonal coordinate operator `F ↦ ∑ᵢ aᵢ Tᵢ (∫ conj(bᵢ) F)`
(`TauCeti.diagonalCoordinateOperator`) acts on Bochner functions with values in `[X₀, X₁]_θ`, and
the operators `T₀ᵢ` and `T₁ᵢ` give such operators for `X₀` and `X₁`. This file bounds the norm of
the first by the geometric mean of the norms of the other two. The coordinates may lie on another
measure space and at other exponents, and need not be biorthogonal to the tests. The output
exponents satisfy `1 / r = (1 - θ) / r₀ + θ / r₁` with `1 ≤ r₀, r₁ ≤ ∞` and `r < ∞`.

* `TauCeti.CompatibleCouple.norm_diagonalCoordinateOperator_complexMethodSpace_le`: the bound
  `‖S_θ‖ ≤ ‖S₀‖ ^ (1 - θ) * ‖S₁‖ ^ θ` for diagonal coordinate operators.
  `TauCeti.CompatibleCouple.norm_finiteCoordinateOperator_complexMethodSpace_le` is the case in
  which all operators `T₀ᵢ` and `T₁ᵢ` are identities.
* `TauCeti.CompatibleCouple.norm_truncation_complexMethodSpace_le`: the case of biorthogonal
  projections. For independent coordinates of a normalized law this interpolates the norms of the
  finite projections onto random sums, and hence K-convexity constants.
* `TauCeti.CompatibleCouple.eLpNorm_sum_smul_map_complexMethodSpace_le`: interpolation of an
  estimate `‖∑ᵢ γᵢ Tᵢ xᵢ‖ ≤ M ‖∑ᵢ αᵢ xᵢ‖` between coefficient sums. Such estimates hold only on a
  subspace of the Bochner space, so they do not interpolate by themselves. If the coordinates `αᵢ`
  have biorthogonal tests, the projection onto the coefficient sums extends the estimate to the
  whole space, and its norm enters the interpolated constant.
  `TauCeti.CompatibleCouple.eLpNorm_sum_smul_complexMethodSpace_le` is the case of identities.

The coordinate operators on the three Bochner spaces act on a common function through the same
moments, so they agree on it, and the first bound is an instance of the interpolation of consistent
operators between Bochner spaces
(`TauCeti.CompatibleCouple.opNorm_bochner_complexMethodSpace_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17, 7.5.16–7.5.17 and 8.4.4, pp. 118–121, 141–142 and 213–214.
-/

public section

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {Ω Ω' ι X₀ X₁ V Y₀ Y₁ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple ℂ X₀ X₁ V) (D : CompatibleCouple ℂ Y₀ Y₁ W)
  {μ : Measure Ω} {ν : Measure Ω'}
  {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r)] {θ : ℝ}

section Operator

variable [Fintype ι] {q₀ q₁ q : ℝ≥0∞} [ENNReal.HolderConjugate q₀ p₀]
  [ENNReal.HolderConjugate q₁ p₁] [ENNReal.HolderConjugate q p]
  {a₀ : ι → Lp ℂ r₀ ν} {a₁ : ι → Lp ℂ r₁ ν} {a : ι → Lp ℂ r ν}
  {b₀ : ι → Lp ℂ q₀ μ} {b₁ : ι → Lp ℂ q₁ μ} {b : ι → Lp ℂ q μ}

/-- **Interpolating diagonal coordinate operators.** Let the coordinates and the tests agree almost
everywhere at the three exponents, and let `T₀ᵢ : X₀ → Y₀` and `T₁ᵢ : X₁ → Y₁` agree on `X₀ ∩ X₁`.
Suppose `1 / r = (1 - θ) / r₀ + θ / r₁` with `1 ≤ r₀, r₁ ≤ ∞` and `r < ∞`. Write `Tᵢ` for the
operator from `[X₀, X₁]_θ` to `[Y₀, Y₁]_θ` induced by `T₀ᵢ` and `T₁ᵢ`. Then the norm of
`F ↦ ∑ᵢ aᵢ Tᵢ (∫ conj(bᵢ) F)` from `Lᵖ(μ; [X₀, X₁]_θ)` to `Lʳ(ν; [Y₀, Y₁]_θ)` is at most the
geometric mean of the norms of the corresponding operators from `L^{p₀}(μ; X₀)` to `L^{r₀}(ν; Y₀)`
and from `L^{p₁}(μ; X₁)` to `L^{r₁}(ν; Y₁)`. -/
theorem norm_diagonalCoordinateOperator_complexMethodSpace_le
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i)
    {T₀ : ι → X₀ →L[ℂ] Y₀} {T₁ : ι → X₁ →L[ℂ] Y₁}
    (hT : ∀ i, ∀ x : C.inter, D.fstToSum (T₀ i (C.interFst x)) = D.sndToSum (T₁ i (C.interSnd x)))
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞) :
    ‖(diagonalCoordinateOperator a b fun i ↦ ComplexMethodSpace.map θ (T₀ i) (T₁ i) (hT i) :
        Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (D.ComplexMethodSpace θ) r ν)‖ ≤
      ‖(diagonalCoordinateOperator a₀ b₀ T₀ : Lp X₀ p₀ μ →L[ℂ] Lp Y₀ r₀ ν)‖ ^ (1 - θ) *
        ‖(diagonalCoordinateOperator a₁ b₁ T₁ : Lp X₁ p₁ μ →L[ℂ] Lp Y₁ r₁ ν)‖ ^ θ := by
  have ha (i : ι) : a₀ i =ᵐ[ν] a₁ i := (ha₀ i).symm.trans (ha₁ i)
  have hb (i : ι) : b₀ i =ᵐ[μ] b₁ i := (hb₀ i).symm.trans (hb₁ i)
  refine C.opNorm_bochner_complexMethodSpace_le D hθ hp hp_top hr hr_top _ _ _
    (fun g _ ↦ firstChaos_le_bochnerUpperEndpoint_of_ae_eq ha
      (mt (eq_top_iff_of_inv_eq hθ hr).2 hr_top) (diagonalCoordinateOperator_mem_firstChaos ..))
    (fun f g h ↦ ?_) fun f g h ↦ ?_
  · -- Two values agree in the ambient space exactly when they agree in the Banach space `Y₀ + Y₁`.
    simp only [← D.fstToSum_eq_sndToSum_iff]
    exact ae_map_diagonalCoordinateOperator_eq ha hb D.fstToSum D.sndToSum fun i ↦
      h.mono fun ω hω ↦ by simpa using hT i ⟨(f ω, g ω), C.mem_inter_iff.2 hω⟩
  · refine ae_map_diagonalCoordinateOperator_eq (F := f) (F' := g) ha₀ hb₀
      (ComplexMethodSpace.toSum (C := D) (θ := θ)) D.fstToSum fun i ↦ ?_
    filter_upwards [h] with ω hω
    rw [ComplexMethodSpace.toSum_map, hω]
    exact C.sumLift_fstToSum _ _ (hT i) _

/-- **Interpolating finite coordinate operators.** Let the coordinates and the tests agree almost
everywhere at the three exponents. Suppose `1 / r = (1 - θ) / r₀ + θ / r₁` with `1 ≤ r₀, r₁ ≤ ∞`
and `r < ∞`. Then the norm of the operator `F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) F` from
`Lᵖ(μ; [X₀, X₁]_θ)` to `Lʳ(ν; [X₀, X₁]_θ)` is at most the geometric mean of its norms from
`L^{p₀}(μ; X₀)` to `L^{r₀}(ν; X₀)` and from `L^{p₁}(μ; X₁)` to `L^{r₁}(ν; X₁)`. -/
theorem norm_finiteCoordinateOperator_complexMethodSpace_le
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞) :
    ‖(finiteCoordinateOperator a b :
        Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (C.ComplexMethodSpace θ) r ν)‖ ≤
      ‖(finiteCoordinateOperator a₀ b₀ : Lp X₀ p₀ μ →L[ℂ] Lp X₀ r₀ ν)‖ ^ (1 - θ) *
        ‖(finiteCoordinateOperator a₁ b₁ : Lp X₁ p₁ μ →L[ℂ] Lp X₁ r₁ ν)‖ ^ θ := by
  simpa only [ComplexMethodSpace.map_id, diagonalCoordinateOperator_id] using
    C.norm_diagonalCoordinateOperator_complexMethodSpace_le C ha₀ ha₁ hb₀ hb₁
      (T₀ := fun _ ↦ .id ℂ X₀) (T₁ := fun _ ↦ .id ℂ X₁)
      (fun _ x ↦ by simpa only [id_apply] using C.fstToSum_interFst x) hθ hp hp_top hr hr_top

end Operator

section Biorthogonal

variable {α β : ι → Ω → ℂ} (h₀ : BiorthogonalAt α β p₀ μ) (h₁ : BiorthogonalAt α β p₁ μ)

/-- **Interpolating finite projections.** For coordinates with common biorthogonal tests at both
endpoint exponents, the projection of `Lᵖ(μ; [X₀, X₁]_θ)` onto finitely many coordinates has norm at
most the geometric mean of the norms of the projections of `L^{p₀}(μ; X₀)` and `L^{p₁}(μ; X₁)` onto
the same coordinates. -/
theorem norm_truncation_complexMethodSpace_le (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (t : Finset ι) :
    ‖(h₀.of_inv_eq h₁ Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp).truncation
        (C.ComplexMethodSpace θ) t‖ ≤
      ‖h₀.truncation X₀ t‖ ^ (1 - θ) * ‖h₁.truncation X₁ t‖ ^ θ := by
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp
  simp only [BiorthogonalAt.norm_truncation]
  exact C.norm_finiteCoordinateOperator_complexMethodSpace_le
    (fun i ↦ h.coord_ae_eq_coord h₀ i) (fun i ↦ h.coord_ae_eq_coord h₁ i)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
    hθ hp hp_top hp hp_top

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] in
/-- **Interpolating estimates for diagonal actions on coefficient sums.** Let the coordinates `αᵢ`
have common biorthogonal tests at the exponents `p₀` and `p₁`, and let the projections onto the
coordinates in `t` have norms at most `K₀` on `L^{p₀}(μ; X₀)` and `K₁` on `L^{p₁}(μ; X₁)`. Suppose
`1 / r = (1 - θ) / r₀ + θ / r₁` with `1 ≤ r₀, r₁ ≤ ∞` and `r < ∞`. Let `T₀ᵢ : X₀ → Y₀` and
`T₁ᵢ : X₁ → Y₁` agree on `X₀ ∩ X₁`, and let `Tᵢ` be the operator they induce from `[X₀, X₁]_θ` to
`[Y₀, Y₁]_θ`. If `‖∑ᵢ γᵢ T₀ᵢ xᵢ‖_{r₀} ≤ M₀ ‖∑ᵢ αᵢ xᵢ‖_{p₀}` for coefficients in `X₀` and
`‖∑ᵢ γᵢ T₁ᵢ xᵢ‖_{r₁} ≤ M₁ ‖∑ᵢ αᵢ xᵢ‖_{p₁}` for coefficients in `X₁`, then
`‖∑ᵢ γᵢ Tᵢ yᵢ‖_r ≤ (K₀ M₀) ^ (1 - θ) (K₁ M₁) ^ θ ‖∑ᵢ αᵢ yᵢ‖_p` for coefficients in `[X₀, X₁]_θ`.
The constants may be infinite. -/
theorem eLpNorm_sum_smul_map_complexMethodSpace_le {γ : ι → Ω' → ℂ} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) r₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) r₁ ν)
    {T₀ : ι → X₀ →L[ℂ] Y₀} {T₁ : ι → X₁ →L[ℂ] Y₁}
    (hT : ∀ i, ∀ x : C.inter, D.fstToSum (T₀ i (C.interFst x)) = D.sndToSum (T₁ i (C.interSnd x)))
    {K₀ K₁ M₀ M₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₀ i (x i)) r₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • T₁ i (x i)) r₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • ComplexMethodSpace.map θ (T₀ i) (T₁ i) (hT i) (y i)) r ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ *
        eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  have hθ' := Ioo_subset_Icc_self hθ
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out hθ' hp⟩
  have : Fact (1 ≤ r) := ⟨one_le_of_inv_eq Fact.out Fact.out hθ' hr⟩
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out hθ' hp
  have hγ (i : t) := (hγ₀ i i.property).of_inv_eq (hγ₁ i i.property) hθ' hr
  refine h.eLpNorm_sum_smul_le_of_norm_diagonalCoordinateOperator_le h₀ h₁ hγ
    (fun i ↦ hγ₀ i i.property) (fun i ↦ hγ₁ i i.property) hK₀ hK₁ hM₀ hM₁ hθ' ?_ y
  exact C.norm_diagonalCoordinateOperator_complexMethodSpace_le D
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₀ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (hγ i).coeFn_toLp.trans (hγ₁ i i.property).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
    (fun i : t ↦ hT i) hθ hp hp_top hr hr_top

omit [Fact (1 ≤ p)] [Fact (1 ≤ r)] in
/-- **Interpolating estimates between coefficient sums.** Let the coordinates `αᵢ` have common
biorthogonal tests at the exponents `p₀` and `p₁`, and let the projections onto the coordinates in
`t` have norms at most `K₀` on `L^{p₀}(μ; X₀)` and `K₁` on `L^{p₁}(μ; X₁)`. Suppose
`1 / r = (1 - θ) / r₀ + θ / r₁` with `1 ≤ r₀, r₁ ≤ ∞` and `r < ∞`. If
`‖∑ᵢ γᵢ xᵢ‖_{r₀} ≤ M₀ ‖∑ᵢ αᵢ xᵢ‖_{p₀}` for coefficients in `X₀` and
`‖∑ᵢ γᵢ xᵢ‖_{r₁} ≤ M₁ ‖∑ᵢ αᵢ xᵢ‖_{p₁}` for coefficients in `X₁`, then coefficients in `[X₀, X₁]_θ`
satisfy the estimate from `Lᵖ` to `Lʳ` with constant `(K₀ M₀) ^ (1 - θ) (K₁ M₁) ^ θ`. The constants
may be infinite. -/
theorem eLpNorm_sum_smul_complexMethodSpace_le {γ : ι → Ω' → ℂ} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) r₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) r₁ ν)
    {K₀ K₁ M₀ M₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ t‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ t‖ₑ ≤ K₁)
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • y i) r ν ≤
      (K₀ * M₀) ^ (1 - θ) * (K₁ * M₁) ^ θ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  simpa only [ComplexMethodSpace.map_id, id_apply] using
    C.eLpNorm_sum_smul_map_complexMethodSpace_le C h₀ h₁ hγ₀ hγ₁ (T₀ := fun _ ↦ .id ℂ X₀)
      (T₁ := fun _ ↦ .id ℂ X₁) (fun _ x ↦ by simpa only [id_apply] using C.fstToSum_interFst x)
      hK₀ hK₁ hM₀ hM₁ hθ hp hp_top hr hr_top y

end Biorthogonal

omit [Fact (1 ≤ p)] in
/-- Interpolation of an estimate for double sums that multiplies the coefficients by a scalar array.
The projection for double sums enters with the square of the norm for single sums. -/
theorem eLpNorm_sum_mul_smul_complexMethodSpace_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [SFinite μ] [Fintype ι] {α β : ι → S → ℂ} (h₀ : BiorthogonalAt α β p₀ μ)
    (h₁ : BiorthogonalAt α β p₁ μ) {K₀ K₁ M₀ M₁ : ℝ≥0∞}
    (hK₀ : ‖h₀.truncation X₀ Finset.univ‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ Finset.univ‖ₑ ≤ K₁)
    {a : ι × ι → ℂ}
    (hM₀ : ∀ x : ι × ι → X₀,
      eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2 * a k) • x k) p₀ (μ.prod μ) ≤
        M₀ * eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • x k) p₀ (μ.prod μ))
    (hM₁ : ∀ x : ι × ι → X₁,
      eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2 * a k) • x k) p₁ (μ.prod μ) ≤
        M₁ * eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • x k) p₁ (μ.prod μ))
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (y : ι × ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2 * a k) • y k) p (μ.prod μ) ≤
      (K₀ ^ 2 * M₀) ^ (1 - θ) * (K₁ ^ 2 * M₁) ^ θ *
        eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • y k) p (μ.prod μ) := by
  exact C.eLpNorm_sum_smul_complexMethodSpace_le (h₀.prod h₀) (h₁.prod h₁) (t := Finset.univ)
    (γ := fun (k : ι × ι) (z : S × S) ↦ α k.1 z.1 * α k.2 z.2 * a k)
    (fun k _ ↦ ((h₀.prod h₀).memLp_left k).mul_const (a k))
    (fun k _ ↦ ((h₁.prod h₁).memLp_left k).mul_const (a k))
    (h₀.enorm_truncation_prod_univ_le hK₀) (h₁.enorm_truncation_prod_univ_le hK₁) hM₀ hM₁
    hθ hp hp_top hp hp_top y

end TauCeti.CompatibleCouple
