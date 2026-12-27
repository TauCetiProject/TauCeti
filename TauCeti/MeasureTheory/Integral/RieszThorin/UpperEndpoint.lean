/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.MeasureTheory.Integral.RieszThorin.Bochner
import TauCeti.Data.ENNReal.InterpolatedExponent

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

Then `T (f₀ + f₁) = T₀ f₀ + T₁ f₁` is well defined on `E_{p₀} + E_{p₁}`, this sum contains `E_p`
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
* If `T₀` and `T₁` have values of σ-finite support, so has the interpolated operator
  (`ContinuousLinearMap.rieszThorinUpperEndpoint_mem_bochnerUpperEndpoint`).
* If `T₀` and `T₁` are restrictions of operators on all of `L^{p₀}` and `L^{p₁}`, the operator is
  the restriction of `ContinuousLinearMap.rieszThorin`
  (`ContinuousLinearMap.rieszThorinUpperEndpoint_comp_subtypeL`).

## The proof

Let `t` be a set on which `μ` is σ-finite. Precomposing `T₀` and `T₁` with the multiplication by
`𝟙_t` gives compatible operators on all of `L^{p₀}` and `L^{p₁}`, to which
`ContinuousLinearMap.rieszThorin` applies. On a function `f = f₀ + f₁` that vanishes off `t` the
resulting operator is `T₀ f₀ + T₁ f₁`, so its value at `f` does not depend on `t`. Every element of
`E_p` vanishes off such a set, and two elements have a common one, which gives a linear map on
`E_p` with the same bound.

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

section Localization

variable {t : Set α}

/-- Multiplication by the indicator of a set `t` on which `μ` is σ-finite, as a map from `Lᵖ` to
the classes of σ-finite support. -/
private noncomputable def cutoff (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)] :
    Lp X p μ →L[ℂ] bochnerUpperEndpoint ℂ X p μ :=
  (Lp.indicatorMultiplication ℂ p ht).codRestrict _
    (indicatorMultiplication_mem_bochnerUpperEndpoint ht)

private theorem coeFn_cutoff (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)] (f : Lp X p μ) :
    ⇑(cutoff ht f : Lp X p μ) =ᵐ[μ] t.indicator f := by
  rw [cutoff, coe_codRestrict_apply]
  exact Lp.indicatorMultiplication_ae ht f

private theorem norm_cutoff_le (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)]
    (f : Lp X p μ) : ‖cutoff ht f‖ ≤ ‖f‖ := by
  rw [← Submodule.norm_coe, cutoff, coe_codRestrict_apply]
  exact Lp.norm_indicatorMultiplication_apply_le ht f

end Localization

variable (T₀ : bochnerUpperEndpoint ℂ X p₀ μ →L[ℂ] Lp Y q₀ ν)
  (T₁ : bochnerUpperEndpoint ℂ X p₁ μ →L[ℂ] Lp Y q₁ ν)
  (h : ∀ (f₀ : bochnerUpperEndpoint ℂ X p₀ μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
    ⇑(f₀ : Lp X p₀ μ) =ᵐ[μ] ⇑(f₁ : Lp X p₁ μ) → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
  {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)

include h in
/-- The sum of two compatible endpoint operators is well defined: `T₀ f₀ + T₁ f₁` depends only on
`f₀ + f₁`. -/
private theorem coeFn_add_ae_eq_of_ae_eq_add {f₀ g₀ : bochnerUpperEndpoint ℂ X p₀ μ}
    {f₁ g₁ : bochnerUpperEndpoint ℂ X p₁ μ}
    (hfg : ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) =ᵐ[μ] ⇑(g₀ : Lp X p₀ μ) + ⇑(g₁ : Lp X p₁ μ)) :
    ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ g₀) + ⇑(T₁ g₁) := by
  have key := h (f₀ - g₀) (g₁ - f₁) (by
    filter_upwards [hfg, Lp.coeFn_sub (f₀ : Lp X p₀ μ) g₀, Lp.coeFn_sub (g₁ : Lp X p₁ μ) f₁] with
      x hx h₀ h₁
    rw [Submodule.coe_sub, Submodule.coe_sub, h₀, h₁, Pi.sub_apply, Pi.sub_apply,
      sub_eq_sub_iff_add_eq_add, add_comm (_ : X) ((g₀ : Lp X p₀ μ) x)]
    exact hx)
  rw [map_sub, map_sub] at key
  filter_upwards [key, Lp.coeFn_sub (T₀ f₀) (T₀ g₀), Lp.coeFn_sub (T₁ g₁) (T₁ f₁)] with x hx h₀ h₁
  rwa [h₀, h₁, Pi.sub_apply, Pi.sub_apply, sub_eq_sub_iff_add_eq_add,
    add_comm (T₁ g₁ x) (T₀ g₀ x)] at hx

section Localization

variable {t : Set α} (ht : MeasurableSet t) [SigmaFinite (μ.restrict t)]

/-- The Riesz–Thorin operator of `T₀` and `T₁` precomposed with the multiplication by `𝟙_t`. -/
private noncomputable def localized : Lp X p μ →L[ℂ] Lp Y q ν :=
  (T₀.comp (cutoff ht)).rieszThorin (T₁.comp (cutoff ht)) (fun f₀ f₁ hf ↦ by
    rw [comp_apply, comp_apply]
    exact h _ _ ((coeFn_cutoff ht f₀).trans (hf.indicator.trans (coeFn_cutoff ht f₁).symm)))
    hθ hp hq

/-- On a function that vanishes off `t`, the localized operator is `T₀ + T₁`, whatever `t` is. -/
private theorem coeFn_localized {f : Lp X p μ} (hf : ∀ᵐ x ∂μ, x ∉ t → f x = 0)
    {f₀ : bochnerUpperEndpoint ℂ X p₀ μ} {f₁ : bochnerUpperEndpoint ℂ X p₁ μ}
    (hf' : ⇑f =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ)) :
    ⇑(localized T₀ T₁ h hθ hp hq ht f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  refine (coeFn_rieszThorin_of_ae_eq_add _ _ _ hθ hp hq hf').trans ?_
  rw [comp_apply, comp_apply]
  refine coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h ?_
  refine ((coeFn_cutoff ht _).add (coeFn_cutoff ht _)).trans ?_
  rw [← Set.indicator_add']
  exact (hf'.symm.indicator.trans (Lp.indicatorMultiplication_eq_iff.1
    (Lp.indicatorMultiplication_eq_self_of_ae_notMem (𝕜 := ℂ) ht hf))).trans hf'

private theorem norm_localized_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖localized T₀ T₁ h hθ hp hq ht f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  refine norm_rieszThorin_apply_le (T₀.comp (cutoff ht)) (T₁.comp (cutoff ht)) _ hθ hp hq hM₀ hM₁
    (fun g ↦ ?_) (fun g ↦ ?_) f
  · rw [comp_apply]
    exact (h₀ (cutoff ht g)).trans (mul_le_mul_of_nonneg_left (norm_cutoff_le ht g) hM₀)
  · rw [comp_apply]
    exact (h₁ (cutoff ht g)).trans (mul_le_mul_of_nonneg_left (norm_cutoff_le ht g) hM₁)

end Localization

include hθ hp in
/-- Every class of `Lᵖ` of σ-finite support is the sum of such classes of `L^{p₀}` and `L^{p₁}`. -/
private theorem exists_ae_eq_add_upperEndpoint (f : bochnerUpperEndpoint ℂ X p μ) :
    ∃ (f₀ : bochnerUpperEndpoint ℂ X p₀ μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
      ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) :=
  let ⟨f₀, f₁, hf, _⟩ := bochnerUpperEndpoint.exists_add_ae_eq_of_mem_uIcc f
    (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hp)
  ⟨f₀, f₁, hf.symm⟩

include h hθ hp hq in
/-- The outputs `T₀ f₀ + T₁ f₁` of all decompositions `f = f₀ + f₁` are one class in `L^q`. -/
private theorem exists_coeFn_ae_eq_add (f : bochnerUpperEndpoint ℂ X p μ) :
    ∃ u : Lp Y q ν, ∀ (f₀ : bochnerUpperEndpoint ℂ X p₀ μ) (f₁ : bochnerUpperEndpoint ℂ X p₁ μ),
      ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) →
        ⇑u =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  obtain ⟨t, ht, hσ, hft⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  exact ⟨_, fun _ _ hf ↦ coeFn_localized T₀ T₁ h hθ hp hq ht hft hf⟩

/-- The common value of `T₀ f₀ + T₁ f₁` over the decompositions `f = f₀ + f₁`. -/
private noncomputable def upperFun (f : bochnerUpperEndpoint ℂ X p μ) : Lp Y q ν :=
  (exists_coeFn_ae_eq_add T₀ T₁ h hθ hp hq f).choose

private theorem upperFun_eq_localized {t : Set α} (ht : MeasurableSet t)
    [SigmaFinite (μ.restrict t)] (f : bochnerUpperEndpoint ℂ X p μ)
    (hf : ∀ᵐ x ∂μ, x ∉ t → (f : Lp X p μ) x = 0) :
    upperFun T₀ T₁ h hθ hp hq f = localized T₀ T₁ h hθ hp hq ht f := by
  obtain ⟨f₀, f₁, hf'⟩ := exists_ae_eq_add_upperEndpoint hθ hp f
  exact Lp.ext (((exists_coeFn_ae_eq_add T₀ T₁ h hθ hp hq f).choose_spec f₀ f₁ hf').trans
    (coeFn_localized T₀ T₁ h hθ hp hq ht hf hf').symm)

private theorem upperFun_add (f g : bochnerUpperEndpoint ℂ X p μ) :
    upperFun T₀ T₁ h hθ hp hq (f + g) =
      upperFun T₀ T₁ h hθ hp hq f + upperFun T₀ T₁ h hθ hp hq g := by
  obtain ⟨s, hs, _, hfs⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  obtain ⟨t, ht, _, hgt⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 g.property
  have hf : ∀ᵐ x ∂μ, x ∉ s ∪ t → (f : Lp X p μ) x = 0 :=
    hfs.mono fun x hx hxu ↦ hx fun hxs ↦ hxu (.inl hxs)
  have hg : ∀ᵐ x ∂μ, x ∉ s ∪ t → (g : Lp X p μ) x = 0 :=
    hgt.mono fun x hx hxu ↦ hx fun hxt ↦ hxu (.inr hxt)
  have hfg : ∀ᵐ x ∂μ, x ∉ s ∪ t → ((f + g : bochnerUpperEndpoint ℂ X p μ) : Lp X p μ) x = 0 := by
    filter_upwards [hf, hg, Lp.coeFn_add (f : Lp X p μ) g] with x hfx hgx hx hxu
    rw [Submodule.coe_add, hx, Pi.add_apply, hfx hxu, hgx hxu, add_zero]
  rw [upperFun_eq_localized T₀ T₁ h hθ hp hq (hs.union ht) _ hfg,
    upperFun_eq_localized T₀ T₁ h hθ hp hq (hs.union ht) _ hf,
    upperFun_eq_localized T₀ T₁ h hθ hp hq (hs.union ht) _ hg, Submodule.coe_add, map_add]

private theorem upperFun_smul (a : ℂ) (f : bochnerUpperEndpoint ℂ X p μ) :
    upperFun T₀ T₁ h hθ hp hq (a • f) = a • upperFun T₀ T₁ h hθ hp hq f := by
  obtain ⟨t, ht, _, hf⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  have haf : ∀ᵐ x ∂μ, x ∉ t → ((a • f : bochnerUpperEndpoint ℂ X p μ) : Lp X p μ) x = 0 := by
    filter_upwards [hf, Lp.coeFn_smul a (f : Lp X p μ)] with x hfx hx hxt
    rw [Submodule.coe_smul, hx, Pi.smul_apply, hfx hxt, smul_zero]
  rw [upperFun_eq_localized T₀ T₁ h hθ hp hq ht _ haf,
    upperFun_eq_localized T₀ T₁ h hθ hp hq ht _ hf, Submodule.coe_smul, map_smul]

private theorem norm_upperFun_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖)
    (f : bochnerUpperEndpoint ℂ X p μ) :
    ‖upperFun T₀ T₁ h hθ hp hq f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  obtain ⟨t, ht, _, hf⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  rw [upperFun_eq_localized T₀ T₁ h hθ hp hq ht _ hf, ← Submodule.norm_coe]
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
    { toFun := upperFun T₀ T₁ h hθ hp hq
      map_add' := upperFun_add T₀ T₁ h hθ hp hq
      map_smul' := upperFun_smul T₀ T₁ h hθ hp hq }
    (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (norm_upperFun_le T₀ T₁ h hθ hp hq (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm T₁.le_opNorm)

private theorem rieszThorinUpperEndpoint_apply (f : bochnerUpperEndpoint ℂ X p μ) :
    rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f = upperFun T₀ T₁ h hθ hp hq f :=
  (rfl)

/-- **The operator is the restriction of `T₀ + T₁`.** If `f` agrees almost everywhere with
`f₀ + f₁`, then `T f = T₀ f₀ + T₁ f₁` almost everywhere. -/
theorem coeFn_rieszThorinUpperEndpoint_of_ae_eq_add {f : bochnerUpperEndpoint ℂ X p μ}
    {f₀ : bochnerUpperEndpoint ℂ X p₀ μ} {f₁ : bochnerUpperEndpoint ℂ X p₁ μ}
    (hf : ⇑(f : Lp X p μ) =ᵐ[μ] ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ)) :
    ⇑(rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  rw [rieszThorinUpperEndpoint_apply]
  exact (exists_coeFn_ae_eq_add T₀ T₁ h hθ hp hq f).choose_spec f₀ f₁ hf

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
  exact norm_upperFun_le T₀ T₁ h hθ hp hq hM₀ hM₁ h₀ h₁ f

/-- **The Riesz–Thorin theorem for functions of σ-finite support**, in terms of operator norms:
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. -/
theorem opNorm_rieszThorinUpperEndpoint_le :
    ‖rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_le_bound _ (by positivity)
    (norm_rieszThorinUpperEndpoint_apply_le T₀ T₁ h hθ hp hq (norm_nonneg T₀) (norm_nonneg T₁)
      T₀.le_opNorm T₁.le_opNorm)

/-- If the endpoint operators have values of σ-finite support, so has the interpolated operator.
This is a condition only for `q = ∞`. -/
theorem rieszThorinUpperEndpoint_mem_bochnerUpperEndpoint
    (h₀ : ∀ f, T₀ f ∈ bochnerUpperEndpoint ℂ Y q₀ ν)
    (h₁ : ∀ f, T₁ f ∈ bochnerUpperEndpoint ℂ Y q₁ ν) (f : bochnerUpperEndpoint ℂ X p μ) :
    rieszThorinUpperEndpoint T₀ T₁ h hθ hp hq f ∈ bochnerUpperEndpoint ℂ Y q ν := by
  refine mem_bochnerUpperEndpoint_iff.2 fun hq_top ↦ ?_
  obtain ⟨hq₀, hq₁⟩ := (eq_top_iff_of_inv_eq hθ hq).1 hq_top
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add_upperEndpoint hθ hp f
  exact ((mem_bochnerUpperEndpoint_iff.1 (h₀ f₀) hq₀).add
    (mem_bochnerUpperEndpoint_iff.1 (h₁ f₁) hq₁)).congr
    (coeFn_rieszThorinUpperEndpoint_of_ae_eq_add T₀ T₁ h hθ hp hq hf).symm

/-- For operators defined on all of `L^{p₀}` and `L^{p₁}`, interpolating their restrictions to the
classes of σ-finite support gives the restriction of `ContinuousLinearMap.rieszThorin`. -/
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
