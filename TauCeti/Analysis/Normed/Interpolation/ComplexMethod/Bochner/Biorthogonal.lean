/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Map
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual

/-!
# Complex interpolation of finite coordinate operators

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. For finitely many scalar
coordinates `aᵢ` and tests `bᵢ`, the coordinate operator `F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) F`
(`TauCeti.finiteBiorthogonalProjection`) acts on Bochner functions with values in `X₀`, in `X₁` and
in `[X₀, X₁]_θ`. This file bounds its norm on `Lᵖ(μ; [X₀, X₁]_θ)` by the geometric mean of its
norms on the two endpoint spaces. The coordinates may lie on another measure space and at other
exponents, and need not be biorthogonal to the tests.

* `TauCeti.CompatibleCouple.norm_finiteBiorthogonalProjection_complexMethodSpace_le`: the bound
  `‖T_θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` for coordinate operators.
* `TauCeti.CompatibleCouple.norm_truncation_complexMethodSpace_le`: the case of biorthogonal
  projections. For independent coordinates of a normalized law this interpolates the norms of the
  finite projections onto random sums, and hence K-convexity constants.
* `TauCeti.CompatibleCouple.eLpNorm_sum_smul_complexMethodSpace_le`: interpolation of an estimate
  `‖∑ᵢ γᵢ xᵢ‖ ≤ M ‖∑ᵢ αᵢ xᵢ‖` between coefficient sums. Such estimates hold only on a subspace of
  the Bochner space, so they do not interpolate by themselves. If the coordinates `αᵢ` have
  biorthogonal tests, the projection onto the coefficient sums extends the estimate to the whole
  space, and its norm enters the interpolated constant.

The coordinate operators on the three Bochner spaces act on a common function through the same
moments, so they agree on it, and the first bound is an instance of the interpolation of consistent
operators between Bochner spaces
(`TauCeti.CompatibleCouple.opNorm_bochner_complexMethodSpace_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {Ω Ω' ι X₀ X₁ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) {μ : Measure Ω} {ν : Measure Ω'}
  {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r)] {θ : ℝ}

section Operator

variable [Fintype ι] {q₀ q₁ q : ℝ≥0∞} [ENNReal.HolderConjugate q₀ p₀]
  [ENNReal.HolderConjugate q₁ p₁] [ENNReal.HolderConjugate q p]
  {a₀ : ι → Lp ℂ r₀ ν} {a₁ : ι → Lp ℂ r₁ ν} {a : ι → Lp ℂ r ν}
  {b₀ : ι → Lp ℂ q₀ μ} {b₁ : ι → Lp ℂ q₁ μ} {b : ι → Lp ℂ q μ}

omit [Fact (1 ≤ r₀)] in
/-- The image of a coordinate operator lies in the upper endpoint of the Bochner couple if the
coordinates also lie in `L^{r₀}` for some exponent, not both exponents being infinite. -/
private theorem finiteBiorthogonalProjection_mem_bochnerUpperEndpoint
    (ha : ∀ i, a₀ i =ᵐ[ν] a₁ i) (hr : ¬(r₀ = ∞ ∧ r₁ = ∞)) (g : Lp X₁ p₁ μ) :
    finiteBiorthogonalProjection a₁ b₁ g ∈ bochnerUpperEndpoint ℂ X₁ r₁ ν := by
  rw [finiteBiorthogonalProjection_apply]
  exact Submodule.sum_mem _ fun i _ ↦ firstChaos_le_bochnerUpperEndpoint_of_ae_eq ha hr
    (compLp_toSpanSingleton_mem_firstChaos a₁ i _)

/-- **Interpolating finite coordinate operators.** Let the coordinates and the tests agree almost
everywhere at the three exponents. Then the norm of the operator `F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) F` from
`Lᵖ(μ; [X₀, X₁]_θ)` to `Lʳ(ν; [X₀, X₁]_θ)` is at most the geometric mean of its norms from
`L^{p₀}(μ; X₀)` to `L^{r₀}(ν; X₀)` and from `L^{p₁}(μ; X₁)` to `L^{r₁}(ν; X₁)`. -/
theorem norm_finiteBiorthogonalProjection_complexMethodSpace_le
    (ha₀ : ∀ i, a i =ᵐ[ν] a₀ i) (ha₁ : ∀ i, a i =ᵐ[ν] a₁ i)
    (hb₀ : ∀ i, b i =ᵐ[μ] b₀ i) (hb₁ : ∀ i, b i =ᵐ[μ] b₁ i) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞) :
    ‖(finiteBiorthogonalProjection a b :
        Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (C.ComplexMethodSpace θ) r ν)‖ ≤
      ‖(finiteBiorthogonalProjection a₀ b₀ : Lp X₀ p₀ μ →L[ℂ] Lp X₀ r₀ ν)‖ ^ (1 - θ) *
        ‖(finiteBiorthogonalProjection a₁ b₁ : Lp X₁ p₁ μ →L[ℂ] Lp X₁ r₁ ν)‖ ^ θ := by
  have ha (i : ι) : a₀ i =ᵐ[ν] a₁ i := (ha₀ i).symm.trans (ha₁ i)
  have hb (i : ι) : b₀ i =ᵐ[μ] b₁ i := (hb₀ i).symm.trans (hb₁ i)
  refine C.opNorm_bochner_complexMethodSpace_le C hθ hp hp_top hr hr_top _ _ _
    (fun g _ ↦ finiteBiorthogonalProjection_mem_bochnerUpperEndpoint ha
      (mt (eq_top_iff_of_inv_eq hθ hr).2 hr_top) g) (fun f g h ↦ ?_)
    fun f g h ↦ ae_map_finiteBiorthogonalProjection_eq ha₀ hb₀ ComplexMethodSpace.toSum
      C.fstToSum h
  -- Two values agree in the ambient space exactly when they agree in the Banach space `X₀ + X₁`.
  simp only [← C.fstToSum_eq_sndToSum_iff] at h ⊢
  exact ae_map_finiteBiorthogonalProjection_eq ha hb C.fstToSum C.sndToSum h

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
  exact C.norm_finiteBiorthogonalProjection_complexMethodSpace_le
    (fun i ↦ h.coord_ae_eq_coord h₀ i) (fun i ↦ h.coord_ae_eq_coord h₁ i)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
    (fun i ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
    hθ hp hp_top hp hp_top

/-- The norm of a finite coefficient sum, written with the `Lᵖ` classes of the coordinates. -/
private theorem enorm_sum_toSpanSingleton_compLp_toLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {γ : ι → Ω → ℂ} {t : Finset ι} (hγ : ∀ i : t, MemLp (γ i) p μ) (x : ι → E) :
    ‖∑ i : t, (toSpanSingleton ℂ (x i)).compLp ((hγ i).toLp (γ i))‖ₑ =
      eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) p μ := by
  rw [← synthesisLp_eq_sum_compLp hγ fun i : t ↦ x i, enorm_synthesisLp, jointSumNorm_def]
  exact congrArg (eLpNorm · p μ) (funext fun ω ↦ Finset.sum_coe_sort t fun i ↦ γ i ω • x i)

/-- An estimate between coefficient sums extends to the whole Bochner space through the projection
onto the coordinates. -/
private theorem enorm_finiteBiorthogonalProjection_le_enorm_truncation_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (h : BiorthogonalAt α β p μ)
    {γ : ι → Ω' → ℂ} {t : Finset ι} (hγ : ∀ i : t, MemLp (γ i) r ν) {M : ℝ≥0∞}
    (hM : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r ν ≤
      M * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p μ) :
    ‖(finiteBiorthogonalProjection (fun i : t ↦ (hγ i).toLp (γ i))
        (fun i : t ↦ (h.memLp_right i).toLp (β i)) : Lp E p μ →L[ℂ] Lp E r ν)‖ₑ ≤
      ‖h.truncation E t‖ₑ * M := by
  rw [mul_comm, ← ofReal_norm (h.truncation E t), h.norm_truncation, ofReal_norm]
  refine enorm_finiteBiorthogonalProjection_le_mul_of_forall_sum_le fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Subtype.val_injective.surjective_comp_right x
  simp only [BiorthogonalAt.coord_def, Function.comp_apply]
  rw [enorm_sum_toSpanSingleton_compLp_toLp hγ x,
    enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) x]
  exact hM x

/-- **Interpolating estimates between coefficient sums.** Let the coordinates `αᵢ` have common
biorthogonal tests at the exponents `p₀` and `p₁`. If `‖∑ᵢ γᵢ xᵢ‖_{r₀} ≤ M₀ ‖∑ᵢ αᵢ xᵢ‖_{p₀}` for
coefficients in `X₀` and `‖∑ᵢ γᵢ xᵢ‖_{r₁} ≤ M₁ ‖∑ᵢ αᵢ xᵢ‖_{p₁}` for coefficients in `X₁`, then
coefficients in `[X₀, X₁]_θ` satisfy the estimate from `Lᵖ` to `Lʳ` with constant
`(K₀ M₀) ^ (1 - θ) (K₁ M₁) ^ θ`, where `K₀` and `K₁` are the norms of the projections onto the
coordinates `αᵢ`. The constants `M₀` and `M₁` may be infinite. -/
theorem eLpNorm_sum_smul_complexMethodSpace_le {γ : ι → Ω' → ℂ} {t : Finset ι}
    (hγ₀ : ∀ i ∈ t, MemLp (γ i) r₀ ν) (hγ₁ : ∀ i ∈ t, MemLp (γ i) r₁ ν) {M₀ M₁ : ℝ≥0∞}
    (hM₀ : ∀ x : ι → X₀, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r₀ ν ≤
      M₀ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₀ μ)
    (hM₁ : ∀ x : ι → X₁, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r₁ ν ≤
      M₁ * eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • x i) p₁ μ)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • y i) r ν ≤
      (‖h₀.truncation X₀ t‖ₑ * M₀) ^ (1 - θ) * (‖h₁.truncation X₁ t‖ₑ * M₁) ^ θ *
        eLpNorm (fun ω ↦ ∑ i ∈ t, α i ω • y i) p μ := by
  classical
  have hθ' := Ioo_subset_Icc_self hθ
  have h := h₀.of_inv_eq h₁ Fact.out Fact.out hθ' hp
  have hγ₀' (i : t) : MemLp (γ i) r₀ ν := hγ₀ i i.property
  have hγ₁' (i : t) : MemLp (γ i) r₁ ν := hγ₁ i i.property
  have hγ (i : t) : MemLp (γ i) r ν := (hγ₀' i).of_inv_eq (hγ₁' i) hθ' hr
  -- The operator replacing the coordinates `α` by `γ` is bounded on the whole Bochner space.
  let T : Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (C.ComplexMethodSpace θ) r ν :=
    finiteBiorthogonalProjection (fun i : t ↦ (hγ i).toLp (γ i))
      fun i : t ↦ (h.memLp_right i).toLp (β i)
  have hT : ‖T‖ₑ ≤ (‖h₀.truncation X₀ t‖ₑ * M₀) ^ (1 - θ) * (‖h₁.truncation X₁ t‖ₑ * M₁) ^ θ := by
    have hle := C.norm_finiteBiorthogonalProjection_complexMethodSpace_le
      (fun i ↦ (hγ i).coeFn_toLp.trans (hγ₀' i).coeFn_toLp.symm)
      (fun i ↦ (hγ i).coeFn_toLp.trans (hγ₁' i).coeFn_toLp.symm)
      (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₀.memLp_right i).coeFn_toLp.symm)
      (fun i : t ↦ (h.memLp_right i).coeFn_toLp.trans (h₁.memLp_right i).coeFn_toLp.symm)
      hθ hp hp_top hr hr_top
    refine ((enorm_le_ofReal_mul_rpow_mul_rpow_iff zero_le_one hθ').2
      (hle.trans_eq (one_mul _).symm)).trans ?_
    rw [ENNReal.ofReal_one, one_mul]
    have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ'.2
    gcongr
    · exact enorm_finiteBiorthogonalProjection_le_enorm_truncation_mul h₀ hγ₀' hM₀
    · exact hθ'.1
    · exact enorm_finiteBiorthogonalProjection_le_enorm_truncation_mul h₁ hγ₁' hM₁
  have hTy := finiteBiorthogonalProjection_sum_toSpanSingleton_compLp _ _
    (fun i : t ↦ (hγ i).toLp (γ i)) (fun i j : t ↦ by
      simpa only [Subtype.ext_iff] using h.integral_toLp_mul_conj (i : ι) j) fun i : t ↦ y i
  rw [← enorm_sum_toSpanSingleton_compLp_toLp hγ y,
    ← enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) y, ← hTy]
  exact T.le_of_opENorm_le hT _

end Biorthogonal

end TauCeti.CompatibleCouple
