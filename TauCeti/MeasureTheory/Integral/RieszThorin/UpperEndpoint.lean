/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.MeasureTheory.Integral.RieszThorin.Bochner
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.MeasureTheory.Function.Lp.VanishingOn

/-!
# The Riesz–Thorin operator for functions of σ-finite support

On a measure space that is not σ-finite, an operator given by an integral or built from simple
functions is often defined on `L^∞(μ; X)` only for the classes that vanish off a set on which `μ`
is σ-finite, the closed subspace `TauCeti.linftySigma`. Such an operator need not come with an
extension to `L^∞(μ; X)`, so it is not an endpoint operator for
`ContinuousLinearMap.rieszThorin`, whose endpoints act on all of `L^{p₀}` and `L^{p₁}`.

This file interpolates such operators. Write `E_r` for `TauCeti.bochnerUpperEndpoint ℂ X r μ`,
which is `L^r(μ; X)` for `r < ∞` and `TauCeti.linftySigma` for `r = ∞`. Let
`T₀ : E_{p₀} → L^{q₀}(ν; Y)` and `T₁ : E_{p₁} → L^{q₁}(ν; Y)` be bounded operators,
`1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, that agree on common elements, and let `0 < θ < 1`,

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`.

Then `T (f₀ + f₁) = T₀ f₀ + T₁ f₁` is well defined on `E_{p₀} + E_{p₁}`
(`TauCeti.bochnerUpperEndpoint.coeFn_add_ae_eq_of_ae_eq_add`), this sum contains `E_p`
(`TauCeti.bochnerUpperEndpoint.exists_add_ae_eq_of_mem_uIcc`), and `T` restricts to a bounded
operator `ContinuousLinearMap.rieszThorinUpperEndpoint : E_p → L^q(ν; Y)` with

`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`

(`ContinuousLinearMap.opNorm_rieszThorinUpperEndpoint_le`). The measures `μ` and `ν` are arbitrary
and the fibres `X` and `Y` need not be complete. For `p < ∞` the operator is defined on all of
`Lᵖ(μ; X)`, also when `p₀ = ∞` or `p₁ = ∞`.

* `ContinuousLinearMap.coeFn_rieszThorinUpperEndpoint_of_ae_eq_add` computes the operator from any
  decomposition `f = f₀ + f₁`.
* `ContinuousLinearMap.eq_rieszThorinUpperEndpoint_of_fst` and
  `ContinuousLinearMap.eq_rieszThorinUpperEndpoint_of_snd` say that agreement with one endpoint
  operator determines it among the bounded operators, for all exponents.
* If the values of `T₀` or those of `T₁` have σ-finite support, so have the values of the
  interpolated operator (`ContinuousLinearMap.rieszThorinUpperEndpoint_mem_bochnerUpperEndpoint`).
* If `T₀` and `T₁` are restrictions of operators on all of `L^{p₀}` and `L^{p₁}` that agree on
  common elements, the operator is the restriction of `ContinuousLinearMap.rieszThorin`
  (`ContinuousLinearMap.rieszThorinUpperEndpoint_comp_subtypeL`).

## The proof

Let `t` be a set on which `μ` is σ-finite. Precomposing `T₀` and `T₁` with the multiplication by
`𝟙_t` gives compatible operators on all of `L^{p₀}` and `L^{p₁}`, to which
`ContinuousLinearMap.rieszThorin` applies. On a function `f = f₀ + f₁` that vanishes off `t` the
resulting operator is `T₀ f₀ + T₁ f₁`, so its value at `f` does not depend on `t`. The subspaces of
the functions that vanish off such sets are directed, because the union of two such sets is another
one, and every element of `E_p` lies in one of them. So the operators glue to a linear map on `E_p`
(`Submodule.iSupLift`) with the same bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2.a, 2.2.1–2.2.2 (the interpolation theorem), Definition 1.2.15 and
  Remark 1.2.16 (functions of σ-finite support).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

open TauCeti

variable {α β X Y : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]

variable (T₀ : bochnerUpperEndpoint ℂ X p₀ μ →L[ℂ] Lp Y q₀ ν)
  (T₁ : bochnerUpperEndpoint ℂ X p₁ μ →L[ℂ] Lp Y q₁ ν)
  (h : ∀ (f₀ : bochnerUpperEndpoint ℂ X p₀ μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
    ⇑(f₀ : Lp X p₀ μ) =ᵐ[μ] ⇑(f₁ : Lp X p₁ μ) → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
  {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)

section Localization

variable {t : Set α} (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)]

/-- The Riesz–Thorin operator of `T₀` and `T₁` precomposed with the multiplication by `𝟙_t`. -/
private noncomputable def localized : Lp X p μ →L[ℂ] Lp Y q ν :=
  (T₀.comp (bochnerUpperEndpoint.indicatorMultiplication ℂ p₀ ht)).rieszThorin
    (T₁.comp (bochnerUpperEndpoint.indicatorMultiplication ℂ p₁ ht)) (fun f₀ f₁ hf ↦ by
      rw [comp_apply, comp_apply]
      exact h _ _ ((bochnerUpperEndpoint.indicatorMultiplication_ae ht f₀).trans
        (hf.indicator.trans (bochnerUpperEndpoint.indicatorMultiplication_ae ht f₁).symm)))
    hθ hp hq

/-- On a function that vanishes off `t`, the localized operator is `T₀ + T₁`, whatever `t` is. -/
private theorem coeFn_localized {f : Lp X p μ} (hf : ∀ᵐ x ∂μ, x ∉ t → f x = 0)
    {f₀ : bochnerUpperEndpoint ℂ X p₀ μ} {f₁ : bochnerUpperEndpoint ℂ X p₁ μ}
    (hf' : ⇑f =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ)) :
    ⇑(localized T₀ T₁ h hθ hp hq ht f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  refine (coeFn_rieszThorin_of_ae_eq_add _ _ _ hθ hp hq hf').trans ?_
  rw [comp_apply, comp_apply]
  refine bochnerUpperEndpoint.coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h ?_
  refine ((bochnerUpperEndpoint.indicatorMultiplication_ae ht _).add
    (bochnerUpperEndpoint.indicatorMultiplication_ae ht _)).trans ?_
  rw [← Set.indicator_add']
  exact (hf'.symm.indicator.trans (Lp.indicatorMultiplication_eq_iff.1
    (Lp.indicatorMultiplication_eq_self_of_ae_notMem (𝕜 := ℂ) ht hf))).trans hf'

private theorem norm_localized_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖localized T₀ T₁ h hθ hp hq ht f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  refine norm_rieszThorin_apply_le _ _ _ hθ hp hq hM₀ hM₁ (fun g ↦ ?_) (fun g ↦ ?_) f
  · rw [comp_apply]
    exact (h₀ _).trans (mul_le_mul_of_nonneg_left
      (bochnerUpperEndpoint.norm_indicatorMultiplication_apply_le ht g) hM₀)
  · rw [comp_apply]
    exact (h₁ _).trans (mul_le_mul_of_nonneg_left
      (bochnerUpperEndpoint.norm_indicatorMultiplication_apply_le ht g) hM₁)

end Localization

omit [Fact (1 ≤ p)] in
include hθ hp in
/-- Every class of `Lᵖ` of σ-finite support is the sum of such classes of `L^{p₀}` and `L^{p₁}`. -/
private theorem exists_ae_eq_add_upperEndpoint (f : bochnerUpperEndpoint ℂ X p μ) :
    ∃ (f₀ : bochnerUpperEndpoint ℂ X p₀ μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
      ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) :=
  let ⟨f₀, f₁, hf, _⟩ := bochnerUpperEndpoint.exists_add_ae_eq_of_mem_uIcc f
    (zero_lt_one.trans_le Fact.out).ne' (zero_lt_one.trans_le Fact.out).ne'
    (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hp)
  ⟨f₀, f₁, hf.symm⟩

/-- Two localized operators agree on every function that vanishes off both sets. -/
private theorem localized_eq_localized {s t : Set α} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)]
    {f : Lp X p μ} (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hft : ∀ᵐ x ∂μ, x ∉ t → f x = 0) :
    localized T₀ T₁ h hθ hp hq hs f = localized T₀ T₁ h hθ hp hq ht f := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add_upperEndpoint hθ hp
    ⟨f, mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.2 ⟨s, hs, inferInstance, hfs⟩⟩
  exact Lp.ext ((coeFn_localized T₀ T₁ h hθ hp hq hs hfs hf).trans
    (coeFn_localized T₀ T₁ h hθ hp hq ht hft hf).symm)

/-- The linear map glued from the localized operators for all sets `t` on which `μ` is σ-finite,
each restricted to the functions that vanish off `t`. -/
private noncomputable def glued : bochnerUpperEndpoint ℂ X p μ →ₗ[ℂ] Lp Y q ν :=
  Submodule.iSupLift
    (fun t : {t : Set α // MeasurableSet t ∧ SigmaFinite (μ.restrict t)} ↦
      Lp.vanishingOn ℂ X p μ (t : Set α)ᶜ)
    (haveI : IsDirectedOrder {t : Set α // MeasurableSet t ∧ SigmaFinite (μ.restrict t)} :=
        ⟨fun s t ↦
          have := s.property.2
          have := t.property.2
          ⟨⟨s ∪ t, s.property.1.union t.property.1, inferInstance⟩, Set.subset_union_left,
            Set.subset_union_right⟩⟩
     Monotone.directed_le fun _ _ hst ↦ Lp.vanishingOn_anti (Set.compl_subset_compl.2 hst))
    (fun t ↦
      haveI := t.property.2
      (localized T₀ T₁ h hθ hp hq t.property.1).toLinearMap.domRestrict _)
    (fun s t hst ↦ by
      have := s.property.2
      have := t.property.2
      ext1 f
      rw [LinearMap.comp_apply, LinearMap.domRestrict_apply, LinearMap.domRestrict_apply,
        Submodule.coe_inclusion, coe_coe, coe_coe]
      exact localized_eq_localized T₀ T₁ h hθ hp hq s.property.1 t.property.1
        (Lp.mem_vanishingOn_iff.1 f.property) (Lp.mem_vanishingOn_iff.1 (hst f.property)))
    _ (fun _ hf ↦
      let ⟨t, ht, hσ, hft⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 hf
      Submodule.mem_iSup_of_mem ⟨t, ht, hσ⟩ (Lp.mem_vanishingOn_iff.2 hft))

private theorem glued_eq_localized {t : Set α} (ht : MeasurableSet t)
    [SigmaFinite (μ.restrict t)] (f : bochnerUpperEndpoint ℂ X p μ)
    (hf : ∀ᵐ x ∂μ, x ∉ t → (f : Lp X p μ) x = 0) :
    glued T₀ T₁ h hθ hp hq f = localized T₀ T₁ h hθ hp hq ht f := by
  let i : {t : Set α // MeasurableSet t ∧ SigmaFinite (μ.restrict t)} := ⟨t, ht, inferInstance⟩
  rw [glued, Submodule.iSupLift_of_mem (i := i) f (Lp.mem_vanishingOn_iff.2 hf),
    LinearMap.domRestrict_apply, coe_coe]

private theorem norm_glued_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖)
    (f : bochnerUpperEndpoint ℂ X p μ) :
    ‖glued T₀ T₁ h hθ hp hq f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  obtain ⟨t, ht, _, hf⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  rw [glued_eq_localized T₀ T₁ h hθ hp hq ht _ hf, ← Submodule.norm_coe]
  exact norm_localized_le T₀ T₁ h hθ hp hq ht hM₀ hM₁ h₀ h₁ f

/-- **The Riesz–Thorin operator for functions of σ-finite support.** Let
`T₀ : E_{p₀} → L^{q₀}(ν; Y)` and `T₁ : E_{p₁} → L^{q₁}(ν; Y)` be bounded operators that agree almost
everywhere on functions agreeing almost everywhere, where `E_r` is `L^r(μ; X)` for `r < ∞` and
consists of the classes of σ-finite support in `L^∞(μ; X)` for `r = ∞`
(`TauCeti.bochnerUpperEndpoint`). Let `0 < θ < 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`. This is the bounded operator `E_p → L^q(ν; Y)` that sends
`f = f₀ + f₁`, `fⱼ ∈ E_{pⱼ}`, to `T₀ f₀ + T₁ f₁`
(`ContinuousLinearMap.coeFn_rieszThorinUpperEndpoint_of_ae_eq_add`). The measures are arbitrary.

For operators defined on all of `L^{p₀}` and `L^{p₁}` see `ContinuousLinearMap.rieszThorin`. -/
noncomputable def rieszThorinUpperEndpoint : bochnerUpperEndpoint ℂ X p μ →L[ℂ] Lp Y q ν :=
  LinearMap.mkContinuous
    (glued T₀ T₁ h hθ hp hq) (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (norm_glued_le T₀ T₁ h hθ hp hq (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm T₁.le_opNorm)

private theorem rieszThorinUpperEndpoint_apply (f : bochnerUpperEndpoint ℂ X p μ) :
    rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f = glued T₀ T₁ h hθ hp hq f := by
  rw [rieszThorinUpperEndpoint, LinearMap.mkContinuous_apply]

/-- **The operator is the restriction of `T₀ + T₁`.** If `f` agrees almost everywhere with
`f₀ + f₁`, then `T f = T₀ f₀ + T₁ f₁` almost everywhere. -/
theorem coeFn_rieszThorinUpperEndpoint_of_ae_eq_add {f : bochnerUpperEndpoint ℂ X p μ}
    {f₀ : bochnerUpperEndpoint ℂ X p₀ μ} {f₁ : bochnerUpperEndpoint ℂ X p₁ μ}
    (hf : ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ)) :
    ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  obtain ⟨t, ht, _, hft⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  rw [rieszThorinUpperEndpoint_apply, glued_eq_localized T₀ T₁ h hθ hp hq ht f hft]
  exact coeFn_localized T₀ T₁ h hθ hp hq ht hft hf

/-- The interpolated operator agrees with `T₀` on common elements. -/
theorem coeFn_rieszThorinUpperEndpoint_of_ae_eq_fst {f : bochnerUpperEndpoint ℂ X p μ}
    {f₀ : bochnerUpperEndpoint ℂ X p₀ μ} (hf : ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ)) :
    ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) := by
  have hf' : ⇑(f : Lp X p μ) =ᵐ[μ]
      ⇑(f₀ : Lp X p₀ μ) + ⇑((0 : bochnerUpperEndpoint ℂ X p₁ μ) : Lp X p₁ μ) := by
    filter_upwards [hf, Lp.coeFn_zero X p₁ μ] with x hx h0
    rw [Pi.add_apply, hx, Submodule.coe_zero, h0, Pi.zero_apply, add_zero]
  filter_upwards [coeFn_rieszThorinUpperEndpoint_of_ae_eq_add T₀ T₁ h hθ hp hq hf',
    Lp.coeFn_zero Y q₁ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, add_zero]

/-- The interpolated operator agrees with `T₁` on common elements. -/
theorem coeFn_rieszThorinUpperEndpoint_of_ae_eq_snd {f : bochnerUpperEndpoint ℂ X p μ}
    {f₁ : bochnerUpperEndpoint ℂ X p₁ μ} (hf : ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₁ : Lp X p₁ μ)) :
    ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₁ f₁) := by
  have hf' : ⇑(f : Lp X p μ) =ᵐ[μ]
      ⇑((0 : bochnerUpperEndpoint ℂ X p₀ μ) : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) := by
    filter_upwards [hf, Lp.coeFn_zero X p₀ μ] with x hx h0
    rw [Pi.add_apply, hx, Submodule.coe_zero, h0, Pi.zero_apply, zero_add]
  filter_upwards [coeFn_rieszThorinUpperEndpoint_of_ae_eq_add T₀ T₁ h hθ hp hq hf',
    Lp.coeFn_zero Y q₀ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, zero_add]

/-- **The Riesz–Thorin theorem for functions of σ-finite support.** If
`‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`, then
`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`. -/
theorem norm_rieszThorinUpperEndpoint_apply_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖)
    (f : bochnerUpperEndpoint ℂ X p μ) :
    ‖rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  rw [rieszThorinUpperEndpoint_apply]
  exact norm_glued_le T₀ T₁ h hθ hp hq hM₀ hM₁ h₀ h₁ f

/-- **The Riesz–Thorin theorem for functions of σ-finite support**, in terms of operator norms:
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. -/
theorem opNorm_rieszThorinUpperEndpoint_le :
    ‖rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_le_bound _ (by positivity)
    (norm_rieszThorinUpperEndpoint_apply_le T₀ T₁ h hθ hp hq (norm_nonneg T₀) (norm_nonneg T₁)
      T₀.le_opNorm T₁.le_opNorm)

/-- If all values of one of the endpoint operators have σ-finite support, so have those of the
interpolated operator. This is a condition only for `q = ∞`. -/
theorem rieszThorinUpperEndpoint_mem_bochnerUpperEndpoint
    (hT : (∀ f, T₀ f ∈ bochnerUpperEndpoint ℂ Y q₀ ν) ∨ ∀ f, T₁ f ∈ bochnerUpperEndpoint ℂ Y q₁ ν)
    (f : bochnerUpperEndpoint ℂ X p μ) :
    rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f ∈ bochnerUpperEndpoint ℂ Y q ν := by
  set E := bochnerUpperEndpoint ℂ Y q ν
  have hE : IsClosed (E : Set (Lp Y q ν)) := isClosed_bochnerUpperEndpoint
  -- The composition with the quotient map by the closed subspace `E` vanishes, because it does so
  -- on the common elements with the domain of the chosen endpoint operator.
  suffices H : E.mkQL.comp (rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq) = 0 by
    simpa using congr($H f)
  have hmem {g : bochnerUpperEndpoint ℂ X p μ}
      (hg : rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq g ∈ E) :
      E.mkQL.comp (rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq) g = 0 := by
    simpa using hg
  rcases hT with hT | hT
  · refine bochnerUpperEndpoint.continuousLinearMap_ext_of_memLp
      (fun hp_top ↦ ((eq_top_iff_of_inv_eq hθ hp).1 hp_top).1) fun g hg ↦ hmem ?_
    have hg' := hg.coeFn_toLp.symm
    exact mem_bochnerUpperEndpoint_of_ae_eq (hT ⟨hg.toLp _,
      mem_bochnerUpperEndpoint_of_ae_eq g.property hg'⟩)
      (coeFn_rieszThorinUpperEndpoint_of_ae_eq_fst T₀ T₁ h hθ hp hq hg').symm
  · refine bochnerUpperEndpoint.continuousLinearMap_ext_of_memLp
      (fun hp_top ↦ ((eq_top_iff_of_inv_eq hθ hp).1 hp_top).2) fun g hg ↦ hmem ?_
    have hg' := hg.coeFn_toLp.symm
    exact mem_bochnerUpperEndpoint_of_ae_eq (hT ⟨hg.toLp _,
      mem_bochnerUpperEndpoint_of_ae_eq g.property hg'⟩)
      (coeFn_rieszThorinUpperEndpoint_of_ae_eq_snd T₀ T₁ h hθ hp hq hg').symm

/-- For operators defined on all of `L^{p₀}` and `L^{p₁}` that agree almost everywhere on functions
agreeing almost everywhere, interpolating their restrictions to the classes of σ-finite support
gives the restriction of `ContinuousLinearMap.rieszThorin`. -/
theorem rieszThorinUpperEndpoint_comp_subtypeL (S₀ : Lp X p₀ μ →L[ℂ] Lp Y q₀ ν)
    (S₁ : Lp X p₁ μ →L[ℂ] Lp Y q₁ ν)
    (hS : ∀ (f₀ : Lp X p₀ μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(S₀ f₀) =ᵐ[ν] ⇑(S₁ f₁)) :
    (S₀.comp (bochnerUpperEndpoint ℂ X p₀ μ).subtypeL).rieszThorinUpperEndpoint
        (S₁.comp (bochnerUpperEndpoint ℂ X p₁ μ).subtypeL) (fun f₀ f₁ ↦ hS f₀ f₁) hθ hp hq =
      (S₀.rieszThorin S₁ hS hθ hp hq).comp (bochnerUpperEndpoint ℂ X p μ).subtypeL := by
  ext1 f
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add_upperEndpoint hθ hp f
  refine Lp.ext ((coeFn_rieszThorinUpperEndpoint_of_ae_eq_add _ _ _ hθ hp hq hf).trans ?_)
  rw [comp_apply, comp_apply, comp_apply, Submodule.subtypeL_apply, Submodule.subtypeL_apply,
    Submodule.subtypeL_apply]
  exact (coeFn_rieszThorin_of_ae_eq_add S₀ S₁ hS hθ hp hq hf).symm

/-- **Consistency.** The operators obtained at two parameters `θ` and `θ'` agree on common
elements. -/
theorem coeFn_rieszThorinUpperEndpoint_ae_eq_rieszThorinUpperEndpoint {p' q' : ℝ≥0∞}
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] {θ' : ℝ} (hθ' : θ' ∈ Set.Ioo (0 : ℝ) 1)
    (hp' : p'⁻¹ = ENNReal.ofReal (1 - θ') * p₀⁻¹ + ENNReal.ofReal θ' * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ') * q₀⁻¹ + ENNReal.ofReal θ' * q₁⁻¹)
    {f : bochnerUpperEndpoint ℂ X p μ} {g : bochnerUpperEndpoint ℂ X p' μ}
    (hfg : ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(g : Lp X p' μ)) :
    ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f) =ᵐ[ν]
      ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ' hp' hq' g) := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add_upperEndpoint hθ hp f
  exact (coeFn_rieszThorinUpperEndpoint_of_ae_eq_add T₀ T₁ h hθ hp hq hf).trans
    (coeFn_rieszThorinUpperEndpoint_of_ae_eq_add T₀ T₁ h hθ' hp' hq' (hfg.symm.trans hf)).symm

/-- **Uniqueness.** A bounded operator that agrees with `T₀` on common elements is the interpolated
operator. This holds for all exponents, also for `p = ∞`. -/
theorem eq_rieszThorinUpperEndpoint_of_fst {S : bochnerUpperEndpoint ℂ X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : bochnerUpperEndpoint ℂ X p μ) (f₀ : bochnerUpperEndpoint ℂ X p₀ μ),
      ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) → ⇑(S f) =ᵐ[ν] ⇑(T₀ f₀)) :
    S = rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq :=
  bochnerUpperEndpoint.continuousLinearMap_ext_of_memLp
    (fun hp_top ↦ ((eq_top_iff_of_inv_eq hθ hp).1 hp_top).1) fun f hf ↦ by
      have hf' := hf.coeFn_toLp.symm
      let f₀ : bochnerUpperEndpoint ℂ X p₀ μ :=
        ⟨hf.toLp _, mem_bochnerUpperEndpoint_of_ae_eq f.property hf'⟩
      exact Lp.ext ((hS f f₀ hf').trans
        (coeFn_rieszThorinUpperEndpoint_of_ae_eq_fst T₀ T₁ h hθ hp hq (f₀ := f₀) hf').symm)

/-- **Uniqueness.** A bounded operator that agrees with `T₁` on common elements is the interpolated
operator. This holds for all exponents, also for `p = ∞`. -/
theorem eq_rieszThorinUpperEndpoint_of_snd {S : bochnerUpperEndpoint ℂ X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : bochnerUpperEndpoint ℂ X p μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
      ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₁ : Lp X p₁ μ) → ⇑(S f) =ᵐ[ν] ⇑(T₁ f₁)) :
    S = rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq :=
  bochnerUpperEndpoint.continuousLinearMap_ext_of_memLp
    (fun hp_top ↦ ((eq_top_iff_of_inv_eq hθ hp).1 hp_top).2) fun f hf ↦ by
      have hf' := hf.coeFn_toLp.symm
      let f₁ : bochnerUpperEndpoint ℂ X p₁ μ :=
        ⟨hf.toLp _, mem_bochnerUpperEndpoint_of_ae_eq f.property hf'⟩
      exact Lp.ext ((hS f f₁ hf').trans
        (coeFn_rieszThorinUpperEndpoint_of_ae_eq_snd T₀ T₁ h hθ hp hq (f₁ := f₁) hf').symm)

end ContinuousLinearMap
