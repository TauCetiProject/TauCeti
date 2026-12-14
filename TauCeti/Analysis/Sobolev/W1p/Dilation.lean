/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Dilations in `W^{1,p}`

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, let `c ≠ 0`, and let `U, V ⊆ E` be open with `U = c⁻¹ V`, that is
`U = (c • ·)⁻¹(V)`. For every exponent `1 ≤ p ≤ ∞`, precomposition with the dilation
`x ↦ c • x` is a bounded operator `W^{1,p}(V) →L[ℝ] W^{1,p}(U)` (`TauCeti.W1p.compSMulL`), the case
`e = c • id` of the linear change of variables `TauCeti.W1p.compContinuousLinearEquivL`. Its value
is `u (c • ·)` and its weak gradient is `c • (∇u) (c • ·)`, by the chain rule, and it rescales the
two halves of the Sobolev norm by exact factors:

`‖u (c • ·)‖_{Lᵖ(U)} = |c| ^ (-n / p) ‖u‖_{Lᵖ(V)}` and
`‖∇(u (c • ·))‖_{Lᵖ(U)} = |c| ^ (1 - n / p) ‖∇u‖_{Lᵖ(V)}`

(`TauCeti.W1p.norm_value_compSMulL`, `TauCeti.W1p.norm_gradient_compSMulL`). The extra factor
`|c|` in the gradient is the chain rule. The ratio of the two norms thus scales by `|c|⁻¹`, which
is why the constant of every first-order Poincaré inequality is proportional to the size of the
domain (`TauCeti.Analysis.Sobolev.Poincare.Dilation`).

## Main declarations

* `TauCeti.W1p.compSMulL`: precomposition with the dilation `x ↦ c • x`.
* `TauCeti.W1p.value_compSMulL_ae`, `TauCeti.W1p.gradient_compSMulL_ae`: its value and its weak
  gradient.
* `TauCeti.W1p.eLpNorm_value_compSMulL_sub`: the `Lᵖ` seminorm of the deviation of the dilate from
  a constant.
* `TauCeti.W1p.norm_value_compSMulL`, `TauCeti.W1p.norm_gradient_compSMulL`: the exact scaling of
  the `Lᵖ` norms of the value and of the weak gradient, and `TauCeti.W1p.enorm_gradient_compSMulL`,
  the latter in the extended norm.
* `TauCeti.W1p.setAverage_value_compSMulL`: means over a set are unchanged by the dilation.
* `TauCeti.W1p.compSMulL_compSMulL_of_mul_eq_one`: dilating by `d` and then by `c = d⁻¹` is the
  identity.
* `TauCeti.W1p.compSMulL_mem_w1pVanishingOnSubmodule_iff`: dilations preserve the spaces
  `W^{1,p}_Γ` of Sobolev functions vanishing on a boundary part `Γ`, which is dilated along: the
  dilation case of `TauCeti.W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule`.

The `Lᵖ` identities are `MeasureTheory.Measure.eLpNorm_comp_smul_restrict_preimage`. At `p = ∞`
the factor `|c| ^ (-n / p)` is `1`, since `n / p` is `n / p.toReal = 0` there.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {U V : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℝ}

/-- The dilation `x ↦ c • x` by `c ≠ 0`, as a continuous linear automorphism of `E`. -/
private def dilationEquiv (hc : c ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_dilationEquiv (hc : c ≠ 0) : ⇑(dilationEquiv (E := E) hc) = (c • ·) := by
  ext x
  simp [dilationEquiv]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The adjoint of the dilation `c • id` is itself. -/
private theorem adjoint_dilationEquiv (hc : c ≠ 0) :
    ((dilationEquiv (E := E) hc : E →L[ℝ] E)).adjoint = c • ContinuousLinearMap.id ℝ E := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro y z
  simp [dilationEquiv, real_inner_smul_left, real_inner_smul_right]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem eq_preimage_dilationEquiv (hc : c ≠ 0) (hUV : (U : Set E) = (c • ·) ⁻¹' V) :
    (U : Set E) = dilationEquiv hc ⁻¹' V := by
  rw [coe_dilationEquiv, hUV]

variable (mu) in
/-- **Dilation in `W^{1,p}`.** For `c ≠ 0`, every exponent `1 ≤ p ≤ ∞` and `U = (c • ·)⁻¹(V)`,
precomposition with the dilation `x ↦ c • x` is a bounded linear operator
`W^{1,p}(V) →L[ℝ] W^{1,p}(U)`, with value `u (c • ·)` (`TauCeti.W1p.value_compSMulL_ae`) and weak
gradient `c • (∇u) (c • ·)` (`TauCeti.W1p.gradient_compSMulL_ae`). -/
def W1p.compSMulL (hc : c ≠ 0) (hUV : (U : Set E) = (c • ·) ⁻¹' V) :
    W1p mu V p →L[ℝ] W1p mu U p :=
  W1p.compContinuousLinearEquivL (dilationEquiv hc) (eq_preimage_dilationEquiv hc hUV)

/-- The value of `W1p.compSMulL … u` is `u (c • ·)`, almost everywhere on `U`. -/
theorem W1p.value_compSMulL_ae (hc : c ≠ 0) (hUV : (U : Set E) = (c • ·) ⁻¹' V)
    (u : W1p mu V p) :
    W1p.value (W1p.compSMulL mu hc hUV u) =ᵐ[mu.restrict U] fun x => W1p.value u (c • x) := by
  rw [W1p.compSMulL]
  simpa only [coe_dilationEquiv] using W1p.value_compContinuousLinearEquivL_ae (dilationEquiv hc)
    (eq_preimage_dilationEquiv hc hUV) u

/-- **The chain rule for dilations.** The weak gradient of `W1p.compSMulL … u` is
`c • (∇u) (c • ·)`, almost everywhere on `U`. -/
theorem W1p.gradient_compSMulL_ae (hc : c ≠ 0) (hUV : (U : Set E) = (c • ·) ⁻¹' V)
    (u : W1p mu V p) :
    W1p.gradient (W1p.compSMulL mu hc hUV u) =ᵐ[mu.restrict U]
      fun x => c • W1p.gradient u (c • x) := by
  filter_upwards [W1p.gradient_compContinuousLinearEquivL_ae (dilationEquiv hc)
    (eq_preimage_dilationEquiv hc hUV) u] with x hx
  rw [W1p.compSMulL, hx, adjoint_dilationEquiv, coe_dilationEquiv, smul_apply,
    ContinuousLinearMap.id_apply]

/-- **Dilation scaling of the deviation from a constant.** For every `a`,
`‖u (c • ·) - a‖_{Lᵖ(U)} = |c| ^ (-n / p) ‖u - a‖_{Lᵖ(V)}`, where `n` is the dimension of `E`. -/
theorem W1p.eLpNorm_value_compSMulL_sub (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) (u : W1p mu V p) (a : ℝ) :
    eLpNorm (fun x => W1p.value (W1p.compSMulL mu hc hUV u) x - a) p (mu.restrict U) =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ *
        eLpNorm (fun x => W1p.value u x - a) p (mu.restrict V) := by
  rw [← Measure.eLpNorm_comp_smul_restrict_preimage mu _ hc p (V : Set E), ← hUV]
  refine eLpNorm_congr_ae ?_
  filter_upwards [W1p.value_compSMulL_ae hc hUV u] with x hx
  rw [hx]

/-- **Dilation scaling of the value.** `‖u (c • ·)‖_{Lᵖ(U)} = |c| ^ (-n / p) ‖u‖_{Lᵖ(V)}`, where
`n` is the dimension of `E`. -/
@[simp]
theorem W1p.norm_value_compSMulL (hc : c ≠ 0) (hUV : (U : Set E) = (c • ·) ⁻¹' V)
    (u : W1p mu V p) :
    ‖W1p.value (W1p.compSMulL mu hc hUV u)‖ =
      (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ * ‖W1p.value u‖ := by
  have h := W1p.eLpNorm_value_compSMulL_sub hc hUV u 0
  simp only [sub_zero] at h
  rw [Lp.norm_def, Lp.norm_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **Dilation scaling of the weak gradient.**
`‖∇(u (c • ·))‖_{Lᵖ(U)} = |c| ^ (1 - n / p) ‖∇u‖_{Lᵖ(V)}`, written as `|c| * |c| ^ (-n / p)`, where
`n` is the dimension of `E`. -/
@[simp]
theorem W1p.norm_gradient_compSMulL (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) (u : W1p mu V p) :
    ‖W1p.gradient (W1p.compSMulL mu hc hUV u)‖ =
      |c| * (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ * ‖W1p.gradient u‖ := by
  have h : (fun x => c • W1p.gradient u (c • x)) = c • fun x => W1p.gradient u (c • x) :=
    (Pi.smul_def c _).symm
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.gradient_compSMulL_ae hc hUV u), h,
    eLpNorm_const_smul, hUV, Measure.eLpNorm_comp_smul_restrict_preimage mu _ hc]
  have hk : 0 ≤ (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ := by positivity
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk, mul_assoc]

/-- **Dilation scaling of the weak gradient**, in the extended norm:
`‖∇(u (c • ·))‖ₑ = |c| * |c| ^ (-n / p) * ‖∇u‖ₑ`, where `n` is the dimension of `E`. -/
theorem W1p.enorm_gradient_compSMulL (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) (u : W1p mu V p) :
    ‖W1p.gradient (W1p.compSMulL mu hc hUV u)‖ₑ =
      ENNReal.ofReal |c| * ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ *
        ‖W1p.gradient u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, W1p.norm_gradient_compSMulL, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (abs_nonneg c)]

/-- **Means are invariant under dilation.** For `S ⊆ V`, the mean of the dilate `u (c • ·)` over
`(c • ·)⁻¹(S)` is the mean of `u` over `S`. -/
theorem W1p.setAverage_value_compSMulL (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) {S : Set E} (hS : S ⊆ V) (u : W1p mu V p) :
    ⨍ y in (c • ·) ⁻¹' S, W1p.value (W1p.compSMulL mu hc hUV u) y ∂mu =
      ⨍ y in S, W1p.value u y ∂mu := by
  have hSU : (c • ·) ⁻¹' S ⊆ (U : Set E) := (preimage_mono hS).trans hUV.symm.subset
  rw [average_congr (ae_restrict_of_ae_restrict_of_subset hSU (W1p.value_compSMulL_ae hc hUV u))]
  -- Change variables by `x ↦ c • x`, which pushes `mu` forward to `|c ^ n|⁻¹ • mu`.
  exact setAverage_comp_preimage_of_map_eq_smul
    (e := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv) (Measure.map_addHaar_smul mu hc)
    (by simp [hc]) ENNReal.ofReal_ne_top _ S

/-- Dilating by `d` and then by `c` with `d * c = 1` is the identity: for `u ∈ W^{1,p}(U)`,
`(u (d • ·)) (c • ·) = u`. -/
theorem W1p.compSMulL_compSMulL_of_mul_eq_one {d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hdc : d * c = 1) (hUV : (U : Set E) = (c • ·) ⁻¹' V) (hVU : (V : Set E) = (d • ·) ⁻¹' U)
    (u : W1p mu U p) :
    W1p.compSMulL mu hc hUV (W1p.compSMulL mu hd hVU u) = u := by
  have hqmp := (dilationEquiv (E := E) hc).quasiMeasurePreserving_restrict mu
    (s := U) (t := V) (by rw [eq_preimage_dilationEquiv hc hUV]; exact mapsTo_preimage _ _)
  rw [coe_dilationEquiv] at hqmp
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compSMulL_ae hc hUV (W1p.compSMulL mu hd hVU u),
    hqmp.ae (W1p.value_compSMulL_ae hd hVU u)] with x h1 h2
  rw [h1, h2, smul_smul, hdc, one_smul]

/-- **Dilations preserve vanishing on a boundary part.** For `c ≠ 0`, every exponent
`1 ≤ p ≤ ∞` and `U = (c • ·)⁻¹(V)`, the dilate `u (c • ·)` lies in `W^{1,p}_{(c • ·)⁻¹(Γ)}(U)`
exactly when `u` lies in `W^{1,p}_Γ(V)`. -/
@[simp]
theorem W1p.compSMulL_mem_w1pVanishingOnSubmodule_iff (hc : c ≠ 0)
    (hUV : (U : Set E) = (c • ·) ⁻¹' V) {Γ : Set E} {u : W1p mu V p} :
    W1p.compSMulL mu hc hUV u ∈ w1pVanishingOnSubmodule mu U p ((c • ·) ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule mu V p Γ := by
  have hmem {c : ℝ} (hc : c ≠ 0) {U V : Opens E} (hUV : (U : Set E) = (c • ·) ⁻¹' V) {Γ : Set E}
      {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
      W1p.compSMulL mu hc hUV u ∈ w1pVanishingOnSubmodule mu U p ((c • ·) ⁻¹' Γ) := by
    rw [W1p.compSMulL]
    simpa only [coe_dilationEquiv] using
      W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule (dilationEquiv hc)
        (eq_preimage_dilationEquiv hc hUV) hu
  refine ⟨fun hu => ?_, hmem hc hUV⟩
  -- Dilate back by `c⁻¹`, which maps `V` onto `U` and `(c • ·)⁻¹(Γ)` onto `Γ`.
  have hVU := eq_preimage_inv_smul_of_eq_preimage_smul₀ hc hUV
  have h := hmem (inv_ne_zero hc) hVU hu
  rwa [W1p.compSMulL_compSMulL_of_mul_eq_one (inv_ne_zero hc) hc (mul_inv_cancel₀ hc),
    Function.LeftInverse.preimage_preimage (fun x => smul_inv_smul₀ hc x)] at h

end TauCeti
