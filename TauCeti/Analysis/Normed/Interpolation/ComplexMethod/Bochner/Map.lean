/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map

/-!
# Complex interpolation of operators between Bochner spaces

Let `(X₀, X₁)` and `(Y₀, Y₁)` be compatible couples of complex Banach spaces and let `0 < θ < 1`.
Let `1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / r = (1 - θ) / r₀ + θ / r₁` with finite `p` and `r`.
Suppose that operators `T₀ : L^{p₀}(μ; X₀) → L^{r₀}(ν; Y₀)` and `T₁ : L^{p₁}(μ; X₁) → L^{r₁}(ν; Y₁)`
agree on common functions, and that an operator
`T : Lᵖ(μ; [X₀, X₁]_θ) → Lʳ(ν; [Y₀, Y₁]_θ)` agrees with `T₀` on common functions. Then
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`
(`TauCeti.CompatibleCouple.opNorm_bochner_complexMethodSpace_le`).

The endpoint operators form a map of the Bochner couples. Its interpolated map is `T` under the
isometry `[L^{p₀}(X₀), L^{p₁}(X₁)]_θ = Lᵖ([X₀, X₁]_θ)`
(`TauCeti.CompatibleCouple.bochnerComplexMethodEquiv`), since the two agree on the dense image of
the intersection of the Bochner couple. The infinite endpoint exponents are allowed. Then `T₁` has
to preserve the classes of σ-finite support, which form the upper endpoint of the Bochner couple
(`TauCeti.bochnerUpperEndpoint`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Theorem 4.1.2) and §5.1 (Theorem 5.1.2).
-/

public section

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {Ω Ω' X₀ X₁ V Y₀ Y₁ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple ℂ X₀ X₁ V) (D : CompatibleCouple ℂ Y₀ Y₁ W)
  {μ : Measure Ω} {ν : Measure Ω'} {p₀ p₁ p r₀ r₁ r : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r)] {θ : ℝ}

/-- An operator on `Lᵖ([X₀, X₁]_θ)` that agrees with `T₀` on common functions sends the function
represented by `u` in the intersection of the Bochner couple to the one represented by `w`, if the
first component of `w` is the image under `T₀` of the first component of `u`. -/
private theorem lpToBochnerComplexMethod_apply_eq_ofInter (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (T₀ : Lp X₀ p₀ μ →L[ℂ] Lp Y₀ r₀ ν)
    (T : Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (D.ComplexMethodSpace θ) r ν)
    (h₀ : ∀ (f : Lp (C.ComplexMethodSpace θ) p μ) (g : Lp X₀ p₀ μ),
      (∀ᵐ ω ∂μ, ComplexMethodSpace.toSum (f ω) = C.fstToSum (g ω)) →
        ∀ᵐ ω ∂ν, ComplexMethodSpace.toSum (T f ω) = D.fstToSum (T₀ g ω))
    (u : (C.bochnerCouple p₀ p₁ μ).inter) (w : (D.bochnerCouple r₀ r₁ ν).inter)
    (hw : (D.bochnerCouple r₀ r₁ ν).interFst w = T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u)) :
    D.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hr hr_top
        (T (C.bochnerComplexMethodEquiv hθ hp hp_top (ComplexMethodSpace.ofInter θ u))) =
      ComplexMethodSpace.ofInter θ w := by
  have hθ' := Ioo_subset_Icc_self hθ
  set f := C.bochnerComplexMethodEquiv hθ hp hp_top (ComplexMethodSpace.ofInter θ u)
  have hf : ∀ᵐ ω ∂μ, ComplexMethodSpace.toSum (f ω) =
      C.fstToSum ((C.bochnerCouple p₀ p₁ μ).interFst u ω) := by
    have h := C.ofLp_toSum_compLp_bochnerComplexMethodEquiv hθ hp hp_top
      (ComplexMethodSpace.ofInter θ u)
    rw [ComplexMethodSpace.toSum_ofInter hθ', sumSpaceEmbed_fstToSum,
      bochnerCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff] at h
    filter_upwards [h, ComplexMethodSpace.toSum.coeFn_compLp f,
      C.fstToSum.coeFn_compLp ((C.bochnerCouple p₀ p₁ μ).interFst u)] with ω h₁ h₂ h₃
    rw [← h₂, ← h₃, h₁]
  refine ComplexMethodSpace.toSum_injective
    ((D.bochnerCouple r₀ r₁ ν).sumSpaceEmbed_injective ?_)
  rw [sumSpaceEmbed_toSum_lpToBochnerComplexMethod, ComplexMethodSpace.toSum_ofInter hθ',
    sumSpaceEmbed_fstToSum, bochnerCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff, hw]
  filter_upwards [h₀ f _ hf, ComplexMethodSpace.toSum.coeFn_compLp (T f),
    D.fstToSum.coeFn_compLp (T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u))] with ω h₁ h₂ h₃
  rw [h₂, h₃, h₁]

/-- **Interpolating operators between Bochner spaces.** Let `T₀ : L^{p₀}(μ; X₀) → L^{r₀}(ν; Y₀)` and
`T₁ : L^{p₁}(μ; X₁) → L^{r₁}(ν; Y₁)` agree on functions that agree almost everywhere in the ambient
space, and let `T : Lᵖ(μ; [X₀, X₁]_θ) → Lʳ(ν; [Y₀, Y₁]_θ)` agree with `T₀` on functions that agree
almost everywhere in the sum space. Then `‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`. The hypothesis `hT₁` on
σ-finite supports is automatic for `r₁ < ∞` and for σ-finite `ν`. -/
theorem opNorm_bochner_complexMethodSpace_le (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (T₀ : Lp X₀ p₀ μ →L[ℂ] Lp Y₀ r₀ ν) (T₁ : Lp X₁ p₁ μ →L[ℂ] Lp Y₁ r₁ ν)
    (T : Lp (C.ComplexMethodSpace θ) p μ →L[ℂ] Lp (D.ComplexMethodSpace θ) r ν)
    (hT₁ : ∀ g ∈ bochnerUpperEndpoint ℂ X₁ p₁ μ, T₁ g ∈ bochnerUpperEndpoint ℂ Y₁ r₁ ν)
    (h₀₁ : ∀ (f : Lp X₀ p₀ μ) (g : Lp X₁ p₁ μ), (∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) →
      ∀ᵐ ω ∂ν, D.embed₀ (T₀ f ω) = D.embed₁ (T₁ g ω))
    (h₀ : ∀ (f : Lp (C.ComplexMethodSpace θ) p μ) (g : Lp X₀ p₀ μ),
      (∀ᵐ ω ∂μ, ComplexMethodSpace.toSum (f ω) = C.fstToSum (g ω)) →
        ∀ᵐ ω ∂ν, ComplexMethodSpace.toSum (T f ω) = D.fstToSum (T₀ g ω)) :
    ‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ := by
  -- The endpoint operators form a map of the Bochner couples.
  let S₁ : bochnerUpperEndpoint ℂ X₁ p₁ μ →L[ℂ] bochnerUpperEndpoint ℂ Y₁ r₁ ν :=
    T₁.restrict hT₁
  have hS₁ : ‖S₁‖ ≤ ‖T₁‖ := opNorm_le_bound _ (norm_nonneg _) fun g ↦ by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe g]
    exact T₁.le_opNorm g
  have hS (u : (C.bochnerCouple p₀ p₁ μ).inter) :
      (D.bochnerCouple r₀ r₁ ν).fstToSum (T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u)) =
        (D.bochnerCouple r₀ r₁ ν).sndToSum (S₁ ((C.bochnerCouple p₀ p₁ μ).interSnd u)) := by
    rw [fstToSum_eq_sndToSum_iff, bochnerCouple_embed₀_eq_embed₁_iff]
    exact h₀₁ _ _ (by simpa using C.mem_bochnerCouple_inter_iff.1 u.property)
  -- Its interpolated map is `T`, since they agree on the dense image of the intersection.
  have key (v : (C.bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
      D.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hr hr_top
        (T (C.bochnerComplexMethodEquiv hθ hp hp_top v)) = ComplexMethodSpace.map θ T₀ S₁ hS v := by
    refine (ComplexMethodSpace.denseRange_ofInter θ).induction_on
      (p := fun v ↦ D.lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hr hr_top
        (T (C.bochnerComplexMethodEquiv hθ hp hp_top v)) = ComplexMethodSpace.map θ T₀ S₁ hS v) v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    let w := (C.bochnerCouple p₀ p₁ μ).interMap T₀ S₁ hS u
    have hw : (D.bochnerCouple r₀ r₁ ν).interFst w =
        T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u) := by simp [w]
    rw [ComplexMethodSpace.map_ofInter _ _ hS hw]
    exact C.lpToBochnerComplexMethod_apply_eq_ofInter D hθ hp hp_top hr hr_top T₀ T h₀ u w hw
  refine opNorm_le_bound _ (by positivity) fun f ↦ ?_
  obtain ⟨v, rfl⟩ := (C.bochnerComplexMethodEquiv (p₀ := p₀) (p₁ := p₁) hθ hp hp_top).surjective f
  rw [← D.norm_lpToBochnerComplexMethod (p₀ := r₀) (p₁ := r₁) hθ hr hr_top, key,
    LinearIsometryEquiv.norm_map]
  refine (le_of_opNorm_le _ (ComplexMethodSpace.opNorm_map_le_opNorm _ _ hS) _).trans ?_
  gcongr
  exact hθ.1.le

end TauCeti.CompatibleCouple
