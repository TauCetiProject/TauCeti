/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Differentiating the translation action on `W^{1,p}` of the strip

Translation in the `s` direction, `ξ ↦ ξ (· + a, ·)`, acts on the Sobolev spaces `W^{1,p}` of the
strip `ℝ × [0, 1]` and of the cylinder by linear isometries (`TauCeti.StripSobolev.translate`).
This file differentiates the orbit maps of this action. Reparametrization loses a derivative: the
orbit map `a ↦ ξ (· + a, ·)` of a `W^{1,p}` section is differentiable as a map into `Lᵖ`, with
derivative the `s`-derivative `ξ_s (· + a, ·)`, which is in general only an `Lᵖ` section, not a
`W^{1,p}` one.

The results are stated for the closure `TauCeti.StripSobolev.jetClosure p S` of the `Lᵖ` jets
`(ξ, ξ_s, ξ_t)` of a space `S` of sections which are `C¹` and vanish for `|s|` large, as are the
test sections of the strip with boundary conditions and those of the cylinder. For an `Lᵖ` jet `x`
write `x.1` for its value and `x.2.1` for its `s`-derivative, the components picked out by
`ContinuousLinearMap.compLpL`.

* **The translation estimate** (`TauCeti.StripSobolev.norm_fst_translateLp_sub_le`): for every `x`
  in `jetClosure p S` and every `1 ≤ p ≤ ∞`,
  `‖x.1 (· + a, ·) - x.1‖_p ≤ |a| ‖x.2.1‖_p`.
* **The derivative of the orbit map** (`TauCeti.StripSobolev.hasDerivAt_fst_translateLp`): for
  every `1 ≤ p ≤ ∞`, when `S` is translation invariant, the map `b ↦ x.1 (· + b, ·)` into `Lᵖ` has
  derivative `x.2.1 (· + a, ·)` at every `a`.
* **The orbit map is `C¹`** (`TauCeti.StripSobolev.contDiff_fst_translateLp`) when `p < ∞`, since
  translation is then strongly continuous (`TauCeti.StripSobolev.continuous_translateLp`).

The results specialize to the Sobolev spaces `W^{1,p}_F(ℝ × [0, 1], V)` of the strip with boundary
values in subspaces `F₀`, `F₁` (`TauCeti.StripSobolev.hasDerivAt_valueL_translate`,
`TauCeti.StripSobolev.contDiff_valueL_translate`), and in
`TauCeti.Analysis.Sobolev.Cylinder.Translation` to the cylinder. For `p = ∞` these spaces are only
the closures of the test sections, not `W^{1,∞}`.

The `s`-derivative of a section `u` of the strip is the derivative of the `ℝ`-action at `u`; along
a solution of a translation-invariant equation, such as a Floer strip, it is the tangent vector to
the orbit of reparametrizations.

The file closes with the slice for this action at a `C¹` map `u` of the plane with bounded
derivative, whose `s`-derivative `∂_s u` is integrable on the strip. When `∂_s u` does not vanish
almost everywhere, the function `c ↦ ∫ ⟪∂_s u(z), u(z + (c, 0)) - u(z)⟫` has derivative
`∫ ‖∂_s u‖² > 0` at `c = 0`, so by the intermediate value theorem every continuous map `v`
uniformly close enough to `u` has a translate `v(· + (c, 0))` by a small `c` for which
`v(· + (c, 0)) - u` is `L²`-orthogonal to `∂_s u` on the strip
(`TauCeti.StripSobolev.exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero`).

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.3, on the translation estimate.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Difference quotients of `C¹` sections vanishing for `|s|` large -/

section DifferenceQuotient

/-- **Difference quotients in the `s` direction converge in `Lᵖ` of the strip** for a `C¹` section
vanishing for `|s|` large, for every exponent `p`. -/
private theorem tendsto_eLpNorm_slope_sub_fderiv {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) (p : ℝ≥0∞) :
    Tendsto (fun h : ℝ ↦ eLpNorm (fun z ↦ h⁻¹ • (ξ (z + (h, 0)) - ξ z) - fderiv ℝ ξ z (1, 0)) p
      stripMeasure) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨u, hu, hsupp, hloc⟩ := exists_contDiff_hasCompactSupport_eventuallyEq (n := 1) hξ hR
  -- On the strip the difference quotients of `u` and `ξ` agree, since translation in `s` stays in
  -- the strip.
  have heq : ∀ h : ℝ, (fun z ↦ h⁻¹ • (u (z + h • ((1 : ℝ), (0 : ℝ))) - u z) -
      fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure]
      fun z ↦ h⁻¹ • (ξ (z + (h, 0)) - ξ z) - fderiv ℝ ξ z (1, 0) := fun h ↦ by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    have hsm : h • ((1 : ℝ), (0 : ℝ)) = (h, 0) := by simp
    rw [hsm, (hloc z hz).fderiv_eq, (hloc z hz).eq_of_nhds,
      (hloc (z + (h, 0)) (by simpa using hz)).eq_of_nhds]
  exact (hsupp.tendsto_eLpNorm_inv_smul_comp_add_smul_sub_sub_fderiv (mu := stripMeasure) hu (1, 0)
    (p := p)).congr fun h ↦ eLpNorm_congr_ae (heq h)

end DifferenceQuotient

/-! ### Translation on the closure of the `Lᵖ` jets -/

section JetClosure

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S]

/-- The value `(ξ, ξ_s, ξ_t) ↦ ξ` of `Lᵖ` jets of the strip. -/
local notation "valLp" =>
  ContinuousLinearMap.compLpL (p := p) (μ := stripMeasure) (ContinuousLinearMap.fst ℝ V (V × V))

/-- The `s`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_s` of `Lᵖ` jets of the strip. -/
local notation "sDerLp" =>
  ContinuousLinearMap.compLpL (p := p) (μ := stripMeasure)
    (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V V) (ContinuousLinearMap.snd ℝ V (V × V)))

/-- The value of the translate of the `Lᵖ` jet of an element of `S` is represented by the
translate of the element. -/
private theorem fst_translateLp_jetLp_ae_eq (ξ : S) (a : ℝ) :
    valLp (translateLp a (jetLp p S ξ)) =ᵐ[stripMeasure] fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL (p := p)
      (translateLp a (jetLp p S ξ)), coeFn_translateLp a (jetLp p S ξ),
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp (coeFn_jetLp p ξ)]
    with z h₁ h₂ h₃
  rw [h₁, h₂]
  simp only [Function.comp_apply] at h₃
  simp [h₃, jet_apply]

/-- The value of the `Lᵖ` jet of an element of `S` is represented by the element. -/
private theorem fst_jetLp_ae_eq (ξ : S) :
    valLp (jetLp p S ξ) =ᵐ[stripMeasure] (ξ : ℝ × ℝ → V) := by
  have h := fst_translateLp_jetLp_ae_eq (p := p) ξ 0
  simp only [translateLp_zero, Prod.mk_zero_zero, add_zero] at h
  exact h

/-- The change of the value of the `Lᵖ` jet of an element of `S` under translation is represented
by the change of the element. -/
private theorem fst_translateLp_sub_jetLp_ae_eq (ξ : S) (a : ℝ) :
    ⇑(valLp (translateLp a (jetLp p S ξ)) - valLp (jetLp p S ξ)) =ᵐ[stripMeasure]
      fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) - (ξ : ℝ × ℝ → V) z := by
  filter_upwards [Lp.coeFn_sub (valLp (translateLp a (jetLp p S ξ))) (valLp (jetLp p S ξ)),
    fst_translateLp_jetLp_ae_eq (p := p) ξ a, fst_jetLp_ae_eq (p := p) ξ] with z h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]

/-- The `s`-derivative of the `Lᵖ` jet of an element of `S` is represented by its classical
`s`-derivative. -/
private theorem sDeriv_jetLp_ae_eq (ξ : S) :
    sDerLp (jetLp p S ξ) =ᵐ[stripMeasure] fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0) := by
  filter_upwards [((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL (p := p) (jetLp p S ξ),
    coeFn_jetLp p ξ] with z h₁ h₂
  rw [h₁, h₂]
  simp [jet_apply]

/-- **The translation estimate on `W^{1,p}` of the strip.** If the elements of `S` are `C¹`, then
for every `x` in `jetClosure p S` and every translation `a` in the `s` direction, the value `x.1`
of `x` moves in `Lᵖ` by at most `|a|` times the `Lᵖ` norm of its `s`-derivative `x.2.1`:

`‖x.1 (· + a, ·) - x.1‖_p ≤ |a| ‖x.2.1‖_p`. -/
theorem norm_fst_translateLp_sub_le (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) (a : ℝ) :
    ‖valLp (translateLp a x) - valLp x‖ ≤ |a| * ‖sDerLp x‖ := by
  -- The inequality is closed in `x`, so it suffices to prove it on the jets of `S`.
  refine jetClosure_subset_of_isClosed
    (s := {y | ‖valLp (translateLp a y) - valLp y‖ ≤ |a| * ‖sDerLp y‖})
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ hx
  rintro _ ⟨ξ, rfl⟩
  rw [mem_ofPred_eq]
  -- The segment from `z` to `z + (a, 0)` stays in the strip, where only `ξ_s` enters.
  -- `stripMeasure` is the restriction of `volume.prod volume`, which is translation invariant.
  have hseg : eLpNorm (fun z ↦ (ξ : ℝ × ℝ → V) (z + (a, 0)) - (ξ : ℝ × ℝ → V) z) p stripMeasure ≤
      eLpNorm (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (a, 0)) p stripMeasure :=
    (hS ξ ξ.property).eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply
      (mu := (volume : Measure ℝ).prod volume) (Fact.out : 1 ≤ p) ((a, 0) : ℝ × ℝ)
      (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
      (K := univ ×ˢ Icc 0 1) fun z hz t _ ↦ by simpa using hz
  have hfd : (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (a, 0)) =ᵐ[stripMeasure]
      a • ⇑(sDerLp (jetLp p S ξ)) := by
    filter_upwards [sDeriv_jetLp_ae_eq (p := p) ξ] with z hz
    have hsm : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [Pi.smul_apply, hz, hsm, map_smul]
  rw [eLpNorm_congr_ae hfd, eLpNorm_const_smul] at hseg
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (fst_translateLp_sub_jetLp_ae_eq ξ a),
    ← Real.norm_eq_abs, ← toReal_eNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top _)) hseg

/-- The error of the difference quotient of the translation orbit of `x` at `0`. -/
private def slopeError (h : ℝ) (x : Lp (V × V × V) p stripMeasure) : Lp V p stripMeasure :=
  h⁻¹ • (valLp (translateLp h x) - valLp x) - sDerLp x

private theorem slopeError_sub (h : ℝ) (x y : Lp (V × V × V) p stripMeasure) :
    slopeError h (x - y) = slopeError h x - slopeError h y := by
  simp only [slopeError, map_sub]
  module

/-- On `jetClosure p S` the difference quotients are bounded by twice the `s`-derivative. -/
private theorem norm_slopeError_le (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ) {h : ℝ} (hh : h ≠ 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ‖slopeError h x‖ ≤ 2 * ‖sDerLp x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_inv, Real.norm_eq_abs, two_mul]
  gcongr
  calc |h|⁻¹ * ‖valLp (translateLp h x) - valLp x‖
      ≤ |h|⁻¹ * (|h| * ‖sDerLp x‖) := by
        gcongr
        exact norm_fst_translateLp_sub_le hS hx h
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh), one_mul]

/-- The error of the difference quotient on the `Lᵖ` jet of an element of `S` is represented by
the error of the classical difference quotient. -/
private theorem coeFn_slopeError_jetLp (h : ℝ) (ξ : S) :
    slopeError h (jetLp p S ξ) =ᵐ[stripMeasure] fun z ↦
      h⁻¹ • ((ξ : ℝ × ℝ → V) (z + (h, 0)) - (ξ : ℝ × ℝ → V) z) -
        fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0) := by
  filter_upwards [Lp.coeFn_sub (h⁻¹ • (valLp (translateLp h (jetLp p S ξ)) -
      valLp (jetLp p S ξ))) (sDerLp (jetLp p S ξ)),
    Lp.coeFn_smul h⁻¹ (valLp (translateLp h (jetLp p S ξ)) - valLp (jetLp p S ξ)),
    fst_translateLp_sub_jetLp_ae_eq (p := p) ξ h, sDeriv_jetLp_ae_eq (p := p) ξ]
    with z h₁ h₂ h₃ h₄
  rw [slopeError, h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄]

/-- On the jets of the elements of `S` the difference quotients converge. -/
private theorem tendsto_norm_slopeError_jetLp
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0) (ξ : S) :
    Tendsto (fun h : ℝ ↦ ‖slopeError h (jetLp p S ξ)‖) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hξ, R, hR⟩ := hS ξ ξ.property
  have h₀ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_slope_sub_fderiv hξ hR p)
  rw [ENNReal.toReal_zero] at h₀
  exact h₀.congr fun h ↦ by
    rw [Function.comp_apply, Lp.norm_def, eLpNorm_congr_ae (coeFn_slopeError_jetLp h ξ)]

/-- The derivative of the translation orbit at `0`. -/
private theorem hasDerivAt_fst_translateLp_zero
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    HasDerivAt (fun b : ℝ ↦ valLp (translateLp b x)) (sDerLp x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  simp only [zero_add, translateLp_zero]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Approximate `x` by the jet of an element of `S` whose `s`-derivative is `ε / 4`-close.
  obtain ⟨_, hy, ξ, rfl⟩ : ∃ y ∈ {y | ‖sDerLp (x - y)‖ < ε / 4}, y ∈ range (jetLp p S) := by
    have hcl : x ∈ closure (range (jetLp p S)) := by
      rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, ← jetClosure_def]
      exact hx
    exact mem_closure_iff.1 hcl _ (isOpen_lt (by fun_prop) continuous_const)
      (by simpa using div_pos hε four_pos)
  have hxξ : x - jetLp p S ξ ∈ jetClosure p S :=
    (jetClosure p S).sub_mem hx (jetLp_mem_jetClosure (p := p) ξ)
  filter_upwards [(tendsto_norm_slopeError_jetLp (p := p) hS ξ).eventually
    (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin] with h hh hne
  rw [dist_zero_right]
  calc ‖slopeError h x‖
      = ‖slopeError h (x - jetLp p S ξ) + slopeError h (jetLp p S ξ)‖ := by
        rw [slopeError_sub, sub_add_cancel]
    _ ≤ 2 * ‖sDerLp (x - jetLp p S ξ)‖ + ‖slopeError h (jetLp p S ξ)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_slopeError_le (fun ξ hξ ↦ (hS ξ hξ).1)
          hne hxξ) _)
    _ < 2 * (ε / 4) + ε / 2 := by gcongr; exact hy
    _ = ε := by ring

/-- **The derivative of the translation orbit.** Let the elements of `S` be `C¹` and vanish for
`|s|` large, and let `S` be invariant under translation in `s`. Then for every `x` in
`jetClosure p S` and every `1 ≤ p ≤ ∞`, the orbit map `b ↦ x.1 (· + b, ·)` of the value of `x`,
a map into `Lᵖ` of the strip, has derivative the translate `x.2.1 (· + a, ·)` of the
`s`-derivative of `x` at every `a`. -/
theorem hasDerivAt_fst_translateLp [IsTranslationInvariant S]
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valLp (translateLp b x)) (sDerLp (translateLp a x)) a := by
  have h₀ := hasDerivAt_fst_translateLp_zero hS (translateLp_mem_jetClosure a hx)
  rw [← sub_self a] at h₀
  have h := h₀.comp_sub_const a a
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  simp

/-- **The translation orbit is `C¹`.** Under the hypotheses of
`TauCeti.StripSobolev.hasDerivAt_fst_translateLp`, for `p < ∞` the orbit map `b ↦ x.1 (· + b, ·)`
into `Lᵖ` of the strip is continuously differentiable: its derivative `b ↦ x.2.1 (· + b, ·)` is
continuous since translation is strongly continuous. -/
theorem contDiff_fst_translateLp [IsTranslationInvariant S] (hp : p ≠ ∞)
    (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ContDiff ℝ 1 fun b : ℝ ↦ valLp (translateLp b x) := by
  refine contDiff_one_iff_deriv.2 ⟨fun a ↦ (hasDerivAt_fst_translateLp hS hx a).differentiableAt,
    ?_⟩
  rw [funext fun a ↦ (hasDerivAt_fst_translateLp hS hx a).deriv]
  exact (ContinuousLinearMap.continuous _).comp (continuous_translateLp hp x)

end JetClosure

/-! ### The Sobolev spaces `W^{1,p}` of the strip with boundary conditions -/

section W1p

variable {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The test sections of the strip are `C¹` and vanish for `|s|` large. -/
private theorem contDiff_and_exists_of_mem_testSection {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ testSection F₀ F₁) :
    ContDiff ℝ 1 ξ ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  ⟨contDiff_one_of_mem_testSection hξ, (mem_testSection_iff.1 hξ).2.2.2⟩

/-- **The derivative of the translation orbit in `W^{1,p}_F(ℝ × [0, 1], V)`.** For every
`1 ≤ p ≤ ∞`, the value `b ↦ ξ (· + b, ·)` of the translates of an element `ξ` of
`TauCeti.StripSobolev.W1p F₀ F₁ p` has derivative `ξ_s (· + a, ·)` in `Lᵖ(ℝ × [0, 1], V)` at every
`a`. For `p < ∞` this is the Sobolev space of the strip with boundary values in `F₀`, `F₁`; for
`p = ∞` it is only the closure of the test sections, not `W^{1,∞}`. -/
theorem hasDerivAt_valueL_translate (x : W1p F₀ F₁ p) (a : ℝ) :
    HasDerivAt (fun b : ℝ ↦ valueL F₀ F₁ p (translate p (testSection F₀ F₁) b x))
      (derivSL F₀ F₁ p (translate p (testSection F₀ F₁) a x)) a := by
  simp only [valueL_eq_compLpL, derivSL_eq_compLpL, coe_translate]
  exact hasDerivAt_fst_translateLp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property a

/-- **The translation orbit in `W^{1,p}_F(ℝ × [0, 1], V)` is `C¹` into `Lᵖ`** for `p < ∞`. -/
theorem contDiff_valueL_translate (hp : p ≠ ∞) (x : W1p F₀ F₁ p) :
    ContDiff ℝ 1 fun b : ℝ ↦ valueL F₀ F₁ p (translate p (testSection F₀ F₁) b x) := by
  simp only [valueL_eq_compLpL, coe_translate]
  exact contDiff_fst_translateLp hp (fun _ ↦ contDiff_and_exists_of_mem_testSection) x.property

end W1p

/-! ### Translating a section to a slice orthogonal to `∂_s u` -/

section Slice

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Translation moves the `L²` pairing with `∂_s u`.** The integral of
`⟪∂_s u(z), u(z + (c, 0)) - u(z)⟫` over the strip has derivative `∫ ‖∂_s u‖²` at `c = 0`. -/
private theorem hasDerivAt_integral_inner_comp_add_sub {u : ℝ × ℝ → E}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure) :
    HasDerivAt (fun c : ℝ ↦ ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (c, 0)) - u z⟫ ∂stripMeasure)
      (∫ z, ⟪fderiv ℝ u z (1, 0), fderiv ℝ u z (1, 0)⟫ ∂stripMeasure) 0 := by
  set w : ℝ × ℝ → E := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwM (z : ℝ × ℝ) : ‖w z‖ ≤ M := ((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans (hM z)
  have hzero (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
  have hadd (c : ℝ) : Continuous fun z : ℝ × ℝ ↦ z + (c, 0) := by fun_prop
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stripMeasure) (x₀ := (0 : ℝ))
    (F := fun c z ↦ ⟪w z, u (z + (c, 0)) - u z⟫) (F' := fun c z ↦ ⟪w z, w (z + (c, 0))⟫)
    (bound := fun z ↦ M * ‖w z‖) univ_mem (.of_forall fun c ↦
      (hwc.inner ((hu.continuous.comp (hadd c)).sub hu.continuous)).aestronglyMeasurable)
    (by simp only [hzero, sub_self, inner_zero_right]; exact integrable_zero _ _ _)
    (hwc.inner (hwc.comp (hadd 0))).aestronglyMeasurable
    (.of_forall fun z c _ ↦ (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hwM _) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    (hint.norm.const_mul M) (.of_forall fun z c _ ↦ ?_)).2
  · simp only [hzero] at h
    exact h
  · have hline : HasDerivAt (fun c : ℝ ↦ z + (c, (0 : ℝ))) (1, 0) c :=
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0 : ℝ))).const_add z
    exact (innerSL ℝ (w z)).hasFDerivAt.comp_hasDerivAt c
      (((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt c hline).sub_const (u z))

/-- If `∂_s u` is bounded, integrable and not almost everywhere zero on the strip, the integral of
`⟪∂_s u(z), u(z + (c, 0)) - u(z)⟫` takes a positive value at some `c ∈ (0, ε)` and a negative value
at some `c ∈ (-ε, 0)`. -/
private theorem exists_integral_inner_comp_add_sub_pos_neg {u : ℝ × ℝ → E}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure)
    (hne : ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ Ioo 0 ε, 0 < ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (a, 0)) - u z⟫ ∂stripMeasure) ∧
      ∃ b ∈ Ioo (-ε) 0, ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (b, 0)) - u z⟫ ∂stripMeasure < 0 := by
  set w : ℝ × ℝ → E := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsq : Integrable (fun z ↦ ⟪w z, w z⟫) stripMeasure :=
    (hint.norm.const_mul M).mono' (hwc.inner hwc).aestronglyMeasurable (.of_forall fun z ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans (hM z)) (norm_nonneg _)))
  have hpos : 0 < ∫ z, ⟪w z, w z⟫ ∂stripMeasure := by
    refine (integral_nonneg fun z ↦ real_inner_self_nonneg).lt_of_ne' fun h0 ↦ hne ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z ↦ real_inner_self_nonneg) hsq).1 h0]
      with z hz
    exact inner_self_eq_zero.1 hz
  set G : ℝ → ℝ := fun c ↦ ∫ z, ⟪w z, u (z + (c, 0)) - u z⟫ ∂stripMeasure
  have hslope := (hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_integral_inner_comp_add_sub hu hM hint)).eventually (lt_mem_nhds hpos)
  have hG0 : G 0 = 0 := by
    have hzero (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
    simp only [G, hzero, sub_self, inner_zero_right, integral_zero]
  have hsl (c : ℝ) : G c = c * slope G 0 c := by
    simpa [hG0] using (sub_smul_slope G 0 c).symm
  obtain ⟨a, haS, ha⟩ := ((hslope.filter_mono (nhdsGT_le_nhdsNE 0)).and
    (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨b, hbS, hb⟩ := ((hslope.filter_mono (nhdsLT_le_nhdsNE 0)).and
    (Ioo_mem_nhdsLT (neg_lt_zero.2 hε))).exists
  exact ⟨⟨a, ha, (mul_pos ha.1 haS).trans_eq (hsl a).symm⟩,
    b, hb, (hsl b).trans_lt (mul_neg_of_neg_of_pos hb.2 hbS)⟩

/-- If `v` is `η`-close to `u` and `|c| ≤ ε`, the pairing of a vector `a` with
`v(z + (c, 0)) - u(z)` is at most `(η + M ε) ‖a‖`, where `M` bounds the derivative of `u`. -/
private theorem norm_inner_comp_add_sub_le {u v : ℝ × ℝ → E} (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M) {η ε c : ℝ} (hvu : ∀ z, ‖v z - u z‖ ≤ η) (hc : |c| ≤ ε) (a : E)
    (z : ℝ × ℝ) : ‖⟪a, v (z + (c, 0)) - u z⟫‖ ≤ (η + M * ε) * ‖a‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := (hu.differentiable one_ne_zero).norm_comp_add_sub_le hM hvu (c, 0) z
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg c), Real.norm_eq_abs] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hc ((norm_nonneg _).trans (hM 0))) _)

/-- The slice condition `exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero` when `∂_s u`
does not vanish almost everywhere on the strip: for `v = u` the pairing takes both signs for small
`c`, so for `v` close to `u` it vanishes in between. -/
private theorem exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero_of_not_ae_eq_zero
    {u : ℝ × ℝ → E} (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure)
    (hne : ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : ℝ × ℝ → E, Continuous v → (∀ z, ‖v z - u z‖ ≤ η) →
      ∃ c, |c| ≤ ε ∧ ∫ z, ⟪fderiv ℝ u z (1, 0), v (z + (c, 0)) - u z⟫ ∂stripMeasure = 0 := by
  set w : ℝ × ℝ → E := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- For `v = u`, the integral takes both signs for small `c`.
  set G : (ℝ × ℝ → E) → ℝ → ℝ := fun v c ↦ ∫ z, ⟪w z, v (z + (c, 0)) - u z⟫ ∂stripMeasure
  have hadd (c : ℝ) : Continuous fun z : ℝ × ℝ ↦ z + (c, 0) := by fun_prop
  have hGm {v : ℝ × ℝ → E} (hv : Continuous v) (c : ℝ) :
      AEStronglyMeasurable (fun z ↦ ⟪w z, v (z + (c, 0)) - u z⟫) stripMeasure :=
    (hwc.inner ((hv.comp (hadd c)).sub hu.continuous)).aestronglyMeasurable
  obtain ⟨⟨a, ha, hGa⟩, b, hb, hGb⟩ := exists_integral_inner_comp_add_sub_pos_neg hu hM hint hne hε
  -- `change` only folds the local abbreviations `w` and `G` into the two values.
  change 0 < G u a at hGa
  change G u b < 0 at hGb
  set I := ∫ z, ‖w z‖ ∂stripMeasure
  have : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  set m := min (G u a) (-G u b)
  have hm : 0 < m := lt_min hGa (neg_pos.2 hGb)
  refine ⟨m / (I + 1), by positivity, fun v hv hvu ↦ ?_⟩
  set η := m / (I + 1)
  have hη : 0 < η := by positivity
  have hηI : η * I < m := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  -- The integrand for `v` is dominated on bounded sets of translations.
  have hdom {v' : ℝ × ℝ → E} (hv' : ∀ z, ‖v' z - u z‖ ≤ η) (z : ℝ × ℝ) {c : ℝ} (hc : |c| ≤ ε) :
      ‖⟪w z, v' (z + (c, 0)) - u z⟫‖ ≤ (η + M * ε) * ‖w z‖ :=
    norm_inner_comp_add_sub_le hu hM hv' hc (w z) z
  have hii {v' : ℝ × ℝ → E} (hc' : Continuous v') (hv' : ∀ z, ‖v' z - u z‖ ≤ η) {c : ℝ}
      (hc : |c| ≤ ε) : Integrable (fun z ↦ ⟪w z, v' (z + (c, 0)) - u z⟫) stripMeasure :=
    (hint.norm.const_mul _).mono' (hGm hc' c) (.of_forall fun z ↦ hdom hv' z hc)
  have hclose {c : ℝ} (hc : |c| ≤ ε) : |G v c - G u c| ≤ η * I := by
    rw [← integral_sub (hii hv hvu hc) (hii hu.continuous (by simp [hη.le]) hc),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint.norm.const_mul η) (.of_forall fun z ↦ ?_)
    rw [← inner_sub_right, sub_sub_sub_cancel_right, mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hvu _) (norm_nonneg _))
  have hba : b ≤ a := (hb.2.trans ha.1).le
  have habs {c : ℝ} (hc : c ∈ Icc b a) : |c| ≤ ε :=
    abs_le.2 ⟨by linarith [hc.1, hb.1], by linarith [hc.2, ha.2]⟩
  have hcont : ContinuousOn (G v) (Icc b a) :=
    continuousOn_of_dominated (fun c _ ↦ hGm hv c)
      (fun c hc ↦ .of_forall fun z ↦ hdom hvu z (habs hc)) (hint.norm.const_mul _)
      (.of_forall fun z ↦ (continuous_const.inner ((hv.comp (by fun_prop)).sub
        continuous_const)).continuousOn)
  have h1 := abs_le.1 (hclose (habs (right_mem_Icc.2 hba)))
  have h2 := abs_le.1 (hclose (habs (left_mem_Icc.2 hba)))
  obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc hba hcont (show (0 : ℝ) ∈ Icc (G v b) (G v a) from
    ⟨by linarith [min_le_right (G u a) (-G u b), h2.2],
      by linarith [min_le_left (G u a) (-G u b), h1.1]⟩)
  exact ⟨c, habs hc, hGc⟩

/-- **The slice condition can be achieved by a small translation.** Let `u` be a `C¹` map of the
plane with bounded derivative, whose derivative `∂_s u` is integrable on the strip `ℝ × [0, 1]`.
For every `ε > 0`, each continuous map `v` that is uniformly close enough to `u` has a translate
`v(· + (c, 0))` with `|c| ≤ ε` for which `v(· + (c, 0)) - u` is `L²`-orthogonal to `∂_s u` on the
strip. When `∂_s u` vanishes almost everywhere this holds with `c = 0`; otherwise the pairing takes
both signs for small `c` and vanishes in between. -/
theorem exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero {u : ℝ × ℝ → E}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : ℝ × ℝ → E, Continuous v → (∀ z, ‖v z - u z‖ ≤ η) →
      ∃ c, |c| ≤ ε ∧ ∫ z, ⟪fderiv ℝ u z (1, 0), v (z + (c, 0)) - u z⟫ ∂stripMeasure = 0 := by
  by_cases hne : (fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0
  · refine ⟨1, one_pos, fun v _ _ ↦ ⟨0, by simpa using hε.le, integral_eq_zero_of_ae ?_⟩⟩
    filter_upwards [hne] with z hz
    simp only [Pi.zero_apply] at hz
    rw [hz, inner_zero_left, Pi.zero_apply]
  · exact exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero_of_not_ae_eq_zero hu hM hint
      hne hε

end Slice

end TauCeti.StripSobolev
