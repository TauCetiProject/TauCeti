/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.SelfAdjoint

/-!
# Rank-one identities for forms of type `e`

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, and let `e` be an idempotent kernel on `G_∞(s)`
(`TauCeti.IsIdempotentKernel`) for a left and inversion invariant measure `μ'`. Right convolution
`R(e)` with `e` compresses every right translation by `x ∈ G_∞(s)` on the forms of type `e` to
the scalar `conj (e x) / e 1`. This file records the consequences of this for values of forms and
for their Petersson products over `Γ_V \ G(s)` (`TauCeti.adelicUnitaryGroup.petersson`).

## Main results

* `TauCeti.FramedHermitianSpace.integral_mul_apply_mul_ofInfinite_eq`: for a form `F` of type
  `e`, `∫ e(z) F(g z x) dz = (conj e(x) / e(1)) F(g)`.
* `TauCeti.FramedHermitianSpace.petersson_comp_mul_ofInfinite_right`: for forms `F`, `F'` of
  type `e`, `⟨F, F'(· x)⟩ = (conj e(x) / e(1)) ⟨F, F'⟩`.
* `TauCeti.FramedHermitianSpace.petersson_infiniteConv_infiniteConv`: for forms `F`, `F'` of
  type `e` and integrable `α`, `β` on `G_∞(s)`,
  `⟨R(α)F, R(β)F'⟩ = (∫∫ conj α(x) β(y) conj e(x⁻¹y) / e(1) dx dy) ⟨F, F'⟩`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`, declarations
`New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`. There `e` is a cusp kernel for the Haar measure;
here it is any idempotent kernel for a left and inversion invariant measure `μ'`, and the
measures are parameters.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} {V : FramedHermitianSpace E s}

/-- The right translate `F(· x)` of a bounded automorphic function by `x ∈ G_∞(s)`. -/
private def translate (F : V.BoundedAutomorphicFunction) (x : infiniteAdelicUnitaryGroup E s) :
    V.BoundedAutomorphicFunction :=
  .ofFunction V (fun g ↦ F (g * ofInfinite E s x))
    (F.continuous.comp (continuous_mul_const _)) ‖F.val‖ (fun _ ↦ F.val.norm_coe_le_norm _)
    (fun γ hγ g ↦ by simpa only [mul_assoc] using F.rationalPoint_mul hγ _)
    F.exists_openSubgroup.choose fun k hk g ↦ by
      simpa only [mul_assoc, ofInfinite_mul_ofFinite] using
        F.exists_openSubgroup.choose_spec k hk (g * ofInfinite E s x)

private theorem coe_translate (F : V.BoundedAutomorphicFunction)
    (x : infiniteAdelicUnitaryGroup E s) :
    ⇑(translate F x) = fun g ↦ F (g * ofInfinite E s x) := by
  rw [translate, BoundedAutomorphicFunction.coe_ofFunction, coe_ofNormedAddCommGroup]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  {μ' : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite μ'] [μ'.IsMulLeftInvariant]
  {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **The rank-one identity for values of forms**: for an idempotent kernel `e`, a form `F` of
type `e`, `g ∈ G(s)` and `x ∈ G_∞(s)`, `∫ e(z) F(g z x) dz = (conj e(x) / e(1)) F(g)`. -/
theorem integral_mul_apply_mul_ofInfinite_eq (he : IsIdempotentKernel e μ')
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ' e)
    (g : adelicUnitaryGroup E s) (x : infiniteAdelicUnitaryGroup E s) :
    ∫ z, e z * F (g * ofInfinite E s z * ofInfinite E s x) ∂μ' = conj (e x) / e 1 * F g := by
  let Fg : infiniteAdelicUnitaryGroup E s →ᵇ ℂ := F.val.compContinuous
    ⟨fun y ↦ g * ofInfinite E s y, continuous_const.mul (continuous_ofInfinite s)⟩
  have hρ : rightRegularIntegral e μ' Fg = Fg := by
    ext y
    have h := (mem_formsOfType_iff F).1 hF he.integrable (g * ofInfinite E s y)
    simpa [rightRegularIntegral_apply he.integrable, Fg, infiniteConv_apply, mul_assoc] using h
  simpa [Fg, mul_assoc] using he.integral_mul_apply_mul_mul_eq hρ 1 x

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [Countable V.rationalPoints]
  {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
  [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]

variable [μ'.IsInvInvariant]

/-- **The rank-one identity for the Petersson product**: for an idempotent kernel `e`, forms `F`,
`F'` of type `e` and `x ∈ G_∞(s)`, `⟨F, F'(· x)⟩ = (conj e(x) / e(1)) ⟨F, F'⟩`. -/
theorem petersson_comp_mul_ofInfinite_right (he : IsIdempotentKernel e μ')
    {F F' : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ' e)
    (hF' : F' ∈ V.formsOfType μ' e) (x : infiniteAdelicUnitaryGroup E s) :
    petersson (V.rationalPoints.cutoffMeasure μ) F (fun g ↦ F' (g * ofInfinite E s x)) =
      conj (e x) / e 1 * petersson (V.rationalPoints.cutoffMeasure μ) F F' := by
  have hFe : infiniteConv μ' e F = F :=
    funext ((mem_formsOfType_iff F).1 hF he.integrable)
  have hconv : infiniteConv μ' e (translate F' x) = (conj (e x) / e 1) • ⇑F' := by
    funext g
    simpa [coe_translate, infiniteConv_apply] using
      integral_mul_apply_mul_ofInfinite_eq he hF' g x
  have h := petersson_infiniteConv_comm (μ := μ) he.integrable he.apply_inv F (translate F' x)
  rw [hconv, hFe, petersson_smul_right] at h
  rw [← coe_translate, ← h]

/-- **The rank-one identity for convolutions of forms**: for an idempotent kernel `e`, forms `F`,
`F'` of type `e` and integrable `α`, `β` on `G_∞(s)`,
`⟨R(α)F, R(β)F'⟩ = (∫∫ conj α(x) β(y) conj e(x⁻¹y) / e(1) dx dy) ⟨F, F'⟩`. -/
theorem petersson_infiniteConv_infiniteConv (he : IsIdempotentKernel e μ')
    {F F' : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ' e)
    (hF' : F' ∈ V.formsOfType μ' e) {α β : infiniteAdelicUnitaryGroup E s → ℂ}
    (hα : Integrable α μ') (hβ : Integrable β μ') :
    petersson (V.rationalPoints.cutoffMeasure μ) (infiniteConv μ' α F) (infiniteConv μ' β F') =
      (∫ x, ∫ y, conj (α x) * β y * (conj (e (x⁻¹ * y)) / e 1) ∂μ' ∂μ') *
        petersson (V.rationalPoints.cutoffMeasure μ) F F' := by
  set ν := V.rationalPoints.cutoffMeasure μ with hν
  have htr (x y : infiniteAdelicUnitaryGroup E s) :
      petersson ν (fun g ↦ F (g * ofInfinite E s x)) (fun g ↦ F' (g * ofInfinite E s y)) =
        conj (e (x⁻¹ * y)) / e 1 * petersson ν F F' := by
    rw [← coe_translate F' y, hν, BoundedAutomorphicFunction.petersson_comp_mul_right,
      ← petersson_comp_mul_ofInfinite_right he hF hF' (x⁻¹ * y)]
    congr 1
    funext g
    simp [coe_translate, mul_assoc]
  have hB : ⇑(V.boundedAutomorphicInfiniteConv hβ F') = infiniteConv μ' β F' :=
    funext (boundedAutomorphicInfiniteConv_apply hβ F')
  calc petersson ν (infiniteConv μ' α F) (infiniteConv μ' β F')
      = conj (∫ x, α x * petersson ν (infiniteConv μ' β F') (fun g ↦ F (g * ofInfinite E s x))
          ∂μ') := by
        rw [← conj_petersson, ← hB, petersson_infiniteConv_right hα F.val]
    _ = ∫ x, conj (α x) * ∫ y, β y * (conj (e (x⁻¹ * y)) / e 1 * petersson ν F F') ∂μ' ∂μ' := by
        rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        have hR := petersson_infiniteConv_right (ν := ν) hβ F'.val
          (F.val.compContinuous ⟨fun g ↦ g * ofInfinite E s x, continuous_mul_const _⟩)
        simp only [coe_compContinuous, ContinuousMap.coe_mk, Function.comp_def] at hR
        rw [map_mul, conj_petersson, hR]
        simp only [htr]
    _ = _ := by
        simp only [← integral_const_mul, ← integral_mul_const, mul_assoc]

end TauCeti.FramedHermitianSpace
