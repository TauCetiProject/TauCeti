/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Seminorm
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
public import TauCeti.Geometry.Lie.SchwartzFunction.Convolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Integral
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# Convolution of adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and a left-invariant measure `μ` for which some
negative power of `H` is integrable (`TauCeti.GroupHeight.HasIntegrableInvPow`), and let `Gf` be a
Hausdorff topological group with a complex-valued Haar measure `ν`. The convolution of adelic
Schwartz functions on `G × Gf` is the bilinear map with
`(a ⊗ f) * (b ⊗ k) = (a * b) ⊗ (f * k)`. Its slices are

`(Φ * Ψ) (·, h) = ∫ y, Φ (·, y) * Ψ (·, y⁻¹ * h) ∂ν`,

an integral of a locally constant function with compact support whose values are convolutions of
Schwartz functions on `G`. If `ν` comes from a measure `m` on `Gf`, then `Φ * Ψ` is the convolution
`p ↦ ∫ q, Φ q * Ψ (q⁻¹ * p) ∂(μ × m)` on the product group.

The convolution of functions of supports `C`, `C'` and levels `J`, `J'` has the support `C * C'` and
the level `J ∩ J'`. On these stages convolution is jointly continuous, with the estimate
`p_{r, w, v} (Φ * Ψ) ≤ A * p_{r + N, w, ∅} Φ * p_{r, ∅, v} Ψ` for the seminorms
`p_{r, w, v} Φ = sup_{g, h} H g ^ r * ‖L_w R_v Φ(·, h) g‖`. Hence convolution is separately
continuous on the whole space `TauCeti.AdelicSchwartzFunction I H Gf`, with its inductive limit
topology.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.convolution hH ν`: the convolution, a `ℂ`-bilinear map.
* `TauCeti.adelicSchwartzStage.convolution hH ν C C' J J'`: the convolution of the stages of the
  supports `C`, `C'` and the levels `J`, `J'`.

## Main results

* `TauCeti.AdelicSchwartzFunction.slice_convolution`: the slices of a convolution.
* `TauCeti.AdelicSchwartzFunction.convolution_ofMeasureRCLike_apply`: convolution is convolution on
  the product group.
* `TauCeti.AdelicSchwartzFunction.slices_convolution_mem`: the support and the level of a
  convolution.
* `TauCeti.adelicSchwartzStage.exists_forall_seminorm_convolution_le`,
  `TauCeti.adelicSchwartzStage.continuous_convolution`: the estimate and joint continuity on the
  stages.
* `TauCeti.AdelicSchwartzFunction.continuous_convolution_left`,
  `TauCeti.AdelicSchwartzFunction.continuous_convolution_right`: separate continuity.
* `TauCeti.AdelicSchwartzFunction.convolution_assoc`: associativity.
* `TauCeti.AdelicSchwartzFunction.leftDeriv_convolution`,
  `TauCeti.AdelicSchwartzFunction.rightDeriv_convolution`: left derivatives fall on the first
  factor, right derivatives on the second.
* `TauCeti.AdelicSchwartzFunction.involution_convolution`: the involution reverses products.
* `TauCeti.AdelicSchwartzFunction.ofTestFunction_convolution`: the inclusion of the adelic test
  functions is multiplicative.
* `TauCeti.AdelicSchwartzFunction.integral_convolution`: the integral is multiplicative.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsMulLeftInvariant] {H H' : GroupHeight G} (hH : H.HasIntegrableInvPow μ)
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]

namespace AdelicSchwartzFunction

section Convolution

variable [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf)

/-- The **convolution** of adelic Schwartz functions, the `ℂ`-bilinear map with
`(a ⊗ f) * (b ⊗ k) = (a * b) ⊗ (f * k)`. The hypothesis `hH`, that some negative power of the height
is integrable, makes Schwartz functions on `G` integrable. -/
def convolution : AdelicSchwartzFunction I H Gf →ₗ[ℂ] AdelicSchwartzFunction I H Gf →ₗ[ℂ]
    AdelicSchwartzFunction I H Gf :=
  ((TensorProduct.map₂ (LieSchwartzFunction.convolution hH) ν.convolution).compr₂
    (tensorEquiv I H Gf).toLinearMap).compl₁₂
      (tensorEquiv I H Gf).symm.toLinearMap (tensorEquiv I H Gf).symm.toLinearMap

/-- **The convolution of pure tensors**: `(a ⊗ f) * (b ⊗ k) = (a * b) ⊗ (f * k)`. -/
@[simp]
theorem convolution_tensorEquiv_tmul (a b : LieSchwartzFunction I H)
    (f k : compactlySupported ℂ Gf ℂ) :
    convolution hH ν (tensorEquiv I H Gf (a ⊗ₜ[ℂ] f)) (tensorEquiv I H Gf (b ⊗ₜ[ℂ] k)) =
      tensorEquiv I H Gf
        (LieSchwartzFunction.convolution hH a b ⊗ₜ[ℂ] ν.convolution f k) := by
  simp [convolution]

/-! ### The slices of a convolution -/

/-- The integrand `y ↦ Φ (·, y) * Ψ (·, y⁻¹ * h)` of the slice at `h` of a convolution, a locally
constant function with compact support from `Gf` to the Schwartz functions on `G`. -/
def convolutionIntegrand (Φ Ψ : AdelicSchwartzFunction I H Gf) (h : Gf) :
    compactlySupported ℂ Gf (LieSchwartzFunction I H) :=
  ⟨⟨fun y ↦ LieSchwartzFunction.convolution hH (slice I H y Φ) (slice I H (y⁻¹ * h) Ψ), by
      have h₁ := (compactlySupportedEquiv I H Gf Φ).val.isLocallyConstant
      have h₂ := (compactlySupportedEquiv I H Gf Ψ).val.isLocallyConstant.comp_continuous
        (f := fun y : Gf ↦ y⁻¹ * h) (by fun_prop)
      simpa [comp_def] using h₁.comp₂ h₂ fun a b ↦ LieSchwartzFunction.convolution hH a b⟩, by
    refine mem_compactlySupported.2 ((mem_compactlySupported.1
      (compactlySupportedEquiv I H Gf Φ).property).mono fun y hy h0 ↦ hy ?_)
    rw [compactlySupportedEquiv_apply] at h0
    simp [h0]⟩

omit [T2Space Gf] in
@[simp]
theorem convolutionIntegrand_apply (Φ Ψ : AdelicSchwartzFunction I H Gf) (h y : Gf) :
    (convolutionIntegrand hH Φ Ψ h : LocallyConstant Gf (LieSchwartzFunction I H)) y =
      LieSchwartzFunction.convolution hH (slice I H y Φ) (slice I H (y⁻¹ * h) Ψ) :=
  (rfl)

/-- **The slices of a convolution**: `(Φ * Ψ) (·, h) = ∫ y, Φ (·, y) * Ψ (·, y⁻¹ * h) ∂ν`. This is
not a `simp` lemma, since `simp` evaluates a slice at a point of `G`. -/
theorem slice_convolution (Φ Ψ : AdelicSchwartzFunction I H Gf) (h : Gf) :
    slice I H h (convolution hH ν Φ Ψ) = ν.integral (convolutionIntegrand hH Φ Ψ h) := by
  induction Φ using induction_on_tmul with
  | add Φ Φ' hΦ hΦ' =>
    rw [map_add, LinearMap.add_apply, map_add, hΦ, hΦ', ← map_add]
    exact congrArg _ (compactlySupported.ext fun y ↦ by
      simp only [Submodule.coe_add, add_apply, convolutionIntegrand_apply, map_add,
        LinearMap.add_apply])
  | tmul a f =>
    induction Ψ using induction_on_tmul with
    | add Ψ Ψ' hΨ hΨ' =>
      rw [map_add, map_add, hΨ, hΨ', ← map_add]
      exact congrArg _ (compactlySupported.ext fun y ↦ by
        simp only [Submodule.coe_add, add_apply, convolutionIntegrand_apply, map_add])
    | tmul b k =>
      have hF : convolutionIntegrand hH (tensorEquiv I H Gf (a ⊗ₜ[ℂ] f))
          (tensorEquiv I H Gf (b ⊗ₜ[ℂ] k)) h =
          compactlySupported.map
            (LinearMap.toSpanSingleton ℂ _ (LieSchwartzFunction.convolution hH a b))
            (compactlySupported.sliceRight ℂ ℂ h (HaarMeasureWithValues.convolutionKernel f k)) :=
        compactlySupported.ext fun y ↦ by
          simp only [convolutionIntegrand_apply, slice_tensorEquiv_tmul, map_smul,
            LinearMap.smul_apply, compactlySupported.map_apply, compactlySupported.sliceRight_apply,
            HaarMeasureWithValues.convolutionKernel_apply, LinearMap.toSpanSingleton_apply,
            smul_smul, mul_comm]
      rw [hF, CompactOpensAddContent.integral_comp_comm, convolution_tensorEquiv_tmul,
        slice_tensorEquiv_tmul, ν.convolution_apply, LinearMap.toSpanSingleton_apply]

/-- **Naturality.** Suppose that the linear map `T` on Schwartz functions sends the integrand of
`(Φ * Ψ) (·, h)` to that of `(Φ' * Ψ') (·, h')`, up to a left translation by `z` of the variable of
integration. Then it sends the first slice to the second. -/
private theorem map_slice_convolution
    (T : LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H')
    (hH' : H'.HasIntegrableInvPow μ) {Φ Ψ : AdelicSchwartzFunction I H Gf}
    {Φ' Ψ' : AdelicSchwartzFunction I H' Gf} {h h' : Gf} (z : Gf)
    (hT : ∀ y, T (LieSchwartzFunction.convolution hH (slice I H (z⁻¹ * y) Φ)
        (slice I H ((z⁻¹ * y)⁻¹ * h) Ψ)) =
      LieSchwartzFunction.convolution hH' (slice I H' y Φ') (slice I H' (y⁻¹ * h') Ψ')) :
    T (slice I H h (convolution hH ν Φ Ψ)) = slice I H' h' (convolution hH' ν Φ' Ψ') := by
  rw [slice_convolution, slice_convolution, ← ν.integral_compactlySupportedRep z,
    ← ContinuousLinearMap.coe_coe, ← CompactOpensAddContent.integral_comp_comm]
  refine congrArg _ (compactlySupported.ext fun y ↦ ?_)
  rw [compactlySupported.map_apply, compactlySupportedRep_apply_coe, smul_eq_mul,
    ContinuousLinearMap.coe_coe, convolutionIntegrand_apply, convolutionIntegrand_apply, hT]

/-! ### Derivatives, translations and the involution -/

/-- **Right derivatives of a convolution** fall on the second factor: `R_X (Φ * Ψ) = Φ * R_X Ψ`. -/
theorem rightDeriv_convolution (X : GroupLieAlgebra I G) (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (convolution hH ν Φ Ψ) = convolution hH ν Φ (rightDeriv X Ψ) :=
  ext_slice fun h ↦ by
    rw [slice_rightDeriv]
    exact map_slice_convolution hH ν _ hH 1 fun y ↦ by
      simp only [inv_one, one_mul, slice_rightDeriv, LieSchwartzFunction.rightDeriv_convolution]

/-- **Left derivatives of a convolution** fall on the first factor: `L_X (Φ * Ψ) = L_X Φ * Ψ`. -/
theorem leftDeriv_convolution [CompleteSpace E] (X : GroupLieAlgebra I G)
    (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (convolution hH ν Φ Ψ) = convolution hH ν (leftDeriv X Φ) Ψ :=
  ext_slice fun h ↦ by
    rw [slice_leftDeriv]
    exact map_slice_convolution hH ν _ hH 1 fun y ↦ by
      simp only [inv_one, one_mul, slice_leftDeriv, LieSchwartzFunction.leftDeriv_convolution]

/-- Right translation of a convolution translates the second factor. -/
theorem rightTranslate_convolution (x : G × Gf) (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    rightTranslate x (convolution hH ν Φ Ψ) = convolution hH ν Φ (rightTranslate x Ψ) :=
  ext_slice fun h ↦ by
    rw [slice_rightTranslate]
    exact map_slice_convolution hH ν _ hH 1 fun y ↦ by
      simp only [inv_one, one_mul, slice_rightTranslate, mul_assoc,
        LieSchwartzFunction.rightTranslate_convolution]

/-- Left translation of a convolution translates the first factor. -/
theorem leftTranslate_convolution (x : G × Gf) (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    leftTranslate x (convolution hH ν Φ Ψ) = convolution hH ν (leftTranslate x Φ) Ψ :=
  ext_slice fun h ↦ by
    rw [slice_leftTranslate]
    exact map_slice_convolution hH ν _ hH x.2 fun y ↦ by
      rw [slice_leftTranslate, LieSchwartzFunction.leftTranslate_convolution, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left]

/-- Inversion reverses convolution. -/
theorem inversion_convolution [CompleteSpace E] (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    inversion (convolution hH ν Φ Ψ) = convolution hH ν (inversion Ψ) (inversion Φ) :=
  ext_slice fun h ↦ by
    rw [slice_inversion]
    exact map_slice_convolution hH ν _ hH h fun y ↦ by
      rw [slice_inversion, slice_inversion, LieSchwartzFunction.inversion_convolution]
      simp only [mul_inv_rev, inv_inv, mul_inv_cancel_right]

/-- Complex conjugation distributes over convolution, `conj (Φ * Ψ) = conj Φ * conj Ψ`, if the
volumes of the Haar measure on `Gf` are real. -/
theorem conj_convolution (hν : ν.map (starRingEnd ℂ : ℂ →+ ℂ) = ν)
    (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    conj (convolution hH ν Φ Ψ) = convolution hH ν (conj Φ) (conj Ψ) :=
  ext_slice fun h ↦ by
    have hc := ν.integral_comp_commSL (starRingEnd ℂ)
      (LieSchwartzFunction.conj (I := I) (H := H)).toLinearMap (convolutionIntegrand hH Φ Ψ h)
    rw [← HaarMeasureWithValues.toCompactOpensAddContent_map, hν, ContinuousLinearMap.coe_coe] at hc
    rw [slice_conj, slice_convolution, slice_convolution, ← hc]
    refine congrArg _ (compactlySupported.ext fun y ↦ ?_)
    rw [compactlySupported.map_apply, convolutionIntegrand_apply, convolutionIntegrand_apply,
      ContinuousLinearMap.coe_coe, LieSchwartzFunction.conj_convolution, slice_conj, slice_conj]

/-- **The involution reverses convolution**, `(Φ * Ψ)^* = Ψ^* * Φ^*`, if the volumes of the Haar
measure on `Gf` are real. -/
theorem involution_convolution [CompleteSpace E] (hν : ν.map (starRingEnd ℂ : ℂ →+ ℂ) = ν)
    (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    involution (convolution hH ν Φ Ψ) = convolution hH ν (involution Ψ) (involution Φ) := by
  simp only [involution_eq_conj_inversion, inversion_convolution, conj_convolution hH ν hν]

/-- Convolution commutes with the change of the height. If `H'` is polynomially dominated by `H`
and has an integrable negative power, then so has `H`. -/
theorem changeHeight_convolution (hH' : H'.HasIntegrableInvPow μ) (h : HasModerateGrowth ⇑H ⇑H')
    (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    changeHeight h (convolution (hH'.of_hasModerateGrowth h) ν Φ Ψ) =
      convolution hH' ν (changeHeight h Φ) (changeHeight h Ψ) :=
  ext_slice fun x ↦ by
    rw [slice_changeHeight]
    exact map_slice_convolution _ ν _ hH' 1 fun y ↦ by
      simp only [inv_one, one_mul, slice_changeHeight,
        LieSchwartzFunction.changeHeight_convolution]

/-! ### Associativity and test functions -/

/-- **Convolution of adelic Schwartz functions is associative.** -/
theorem convolution_assoc (Φ₁ Φ₂ Φ₃ : AdelicSchwartzFunction I H Gf) :
    convolution hH ν (convolution hH ν Φ₁ Φ₂) Φ₃ =
      convolution hH ν Φ₁ (convolution hH ν Φ₂ Φ₃) := by
  induction Φ₁ using induction_on_tmul with
  | add Φ Φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a₁ f₁ =>
    induction Φ₂ using induction_on_tmul with
    | add Φ Φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a₂ f₂ =>
      induction Φ₃ using induction_on_tmul with
      | add Φ Φ' h h' => simp only [map_add, h, h']
      | tmul a₃ f₃ =>
        simp only [convolution_tensorEquiv_tmul, LieSchwartzFunction.convolution_assoc,
          ν.convolution_assoc]

/-- **The inclusion of the adelic test functions is multiplicative.** -/
theorem ofTestFunction_convolution [IsFiniteMeasureOnCompacts μ]
    (F F' : AdelicTestFunction I G Gf) :
    ofTestFunction I H Gf (AdelicTestFunction.convolution μ ν F F') =
      convolution hH ν (ofTestFunction I H Gf F) (ofTestFunction I H Gf F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k =>
      simp only [AdelicTestFunction.convolution_tmul, ofTestFunction_tmul,
        convolution_tensorEquiv_tmul, LieSchwartzFunction.ofTestFunction_convolution hH]

/-! ### Supports and levels -/

/-- **Support and level of a convolution.** If `Φ` has the support `C` and the level `J`, and `Ψ`
the support `C'` and the level `J'`, then `Φ * Ψ` has the support `C * C'` and the level
`J ∩ J'`. -/
theorem slices_convolution_mem {Φ Ψ : AdelicSchwartzFunction I H Gf} {C C' : Set Gf}
    {J J' : Subgroup Gf} (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J)
    (hΨ : slices I H Gf Ψ ∈ adelicSchwartzStage I H C' J') :
    slices I H Gf (convolution hH ν Φ Ψ) ∈ adelicSchwartzStage I H (C * C') (J ⊓ J') := by
  rw [mem_biInvariantSupportedIn] at hΦ hΨ ⊢
  simp only [Subgroup.biInvariant_iff_forall_mul_eq, ← slice_eq_slices] at hΦ hΨ ⊢
  refine ⟨fun h hh ↦ ?_, fun u hu h ↦ ⟨?_, ?_⟩⟩
  · rw [slice_convolution]
    convert map_zero ν.integral
    refine compactlySupported.ext fun y ↦ ?_
    by_cases hy : y ∈ C
    · have hy' : y⁻¹ * h ∉ C' := fun h' ↦ hh ⟨y, hy, _, h', mul_inv_cancel_left y h⟩
      simp [hΨ.1 _ hy']
    · simp [hΦ.1 y hy]
  · have hu' : leftTranslate (1, u⁻¹) Φ = Φ := ext_slice fun y ↦ by
      simp [slice_leftTranslate, (hΦ.2 u hu.1 y).1]
    simpa [slice_leftTranslate, hu'] using
      congrArg (slice I H h) (leftTranslate_convolution hH ν (1, u⁻¹) Φ Ψ)
  · have hu' : rightTranslate (1, u) Ψ = Ψ := ext_slice fun y ↦ by
      simp [slice_rightTranslate, (hΨ.2 u hu.2 y).2]
    simpa [slice_rightTranslate, hu'] using
      congrArg (slice I H h) (rightTranslate_convolution hH ν (1, u) Φ Ψ)

end Convolution

end AdelicSchwartzFunction

/-! ### Convolution on the stages -/

namespace adelicSchwartzStage

open AdelicSchwartzFunction

variable [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf) (C C' : Compacts Gf) (J J' : OpenSubgroup Gf)

/-- The **convolution of the stages** of the supports `C`, `C'` and the levels `J`, `J'`, a bilinear
map to the stage of the support `C * C'` and the level `J ∩ J'`. -/
def convolution : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) →ₗ[ℂ]
    adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf) →ₗ[ℂ]
      adelicSchwartzStage I H (C * C' : Set Gf) (J ⊓ J' : Subgroup Gf) :=
  LinearMap.mk₂ ℂ (fun φ ψ ↦ ⟨slices I H Gf
      (AdelicSchwartzFunction.convolution hH ν (ofStage C J φ) (ofStage C' J' ψ)),
        slices_convolution_mem hH ν (by simp) (by simp)⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)

variable {C C' J J'}

/-- The convolution of the stages is the restriction of the convolution of adelic Schwartz
functions. -/
@[simp]
theorem coe_convolution (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf))
    (ψ : adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf)) :
    (convolution hH ν C C' J J' φ ψ).val = slices I H Gf
      (AdelicSchwartzFunction.convolution hH ν (ofStage C J φ) (ofStage C' J' ψ)) :=
  (rfl)

variable (C C' J J')

/-- **The seminorms of a convolution** on the stages: left derivatives fall on the first factor,
right derivatives on the second, and the weight is shared between both. The constants do not depend
on the functions and the derivatives. -/
theorem exists_forall_seminorm_convolution_le (r : ℕ) :
    ∃ (A : ℝ) (N : ℕ), ∀ (w v : List (GroupLieAlgebra I G))
      (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf))
      (ψ : adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf)),
      seminorm r w v (convolution hH ν C C' J J' φ ψ) ≤
        A * seminorm (r + N) w [] φ * seminorm r [] v ψ := by
  obtain ⟨B, N, hB⟩ :=
    LieSchwartzFunction.exists_forall_seminorm_convolution_le (I := I) hH r
  obtain ⟨t, c, ht⟩ := ν.exists_forall_integral_eq_smul_sum (M := LieSchwartzFunction I H)
    C.isCompact (J ⊓ J')
  refine ⟨‖c‖ * (t.card * |B|), N, fun w v φ ψ ↦ ?_⟩
  have hφ := mem_biInvariantSupportedIn.1 φ.property
  have hψ := mem_biInvariantSupportedIn.1 ψ.property
  have hS (φ : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf)) (y : Gf) :
      slice I H y (ofStage C J φ) = φ.val y := by rw [slice_eq_slices, slices_ofStage]
  have hS' (ψ : adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf)) (y : Gf) :
      slice I H y (ofStage C' J' ψ) = ψ.val y := by rw [slice_eq_slices, slices_ofStage]
  rw [seminorm_apply (C.isCompact.mul C'.isCompact) (J ⊓ J').isOpen]
  refine ciSup_le fun h ↦ ?_
  rw [coe_convolution, ← slice_eq_slices, slice_convolution, ht _ (fun y hy ↦ by
      simp [-coe_slice, hS, hφ.1 y hy]) fun u hu y ↦ by
      simp only [convolutionIntegrand_apply, hS, hS', mul_inv_rev, mul_assoc,
        hφ.2.mul_right y hu.1, hψ.2.mul_left _ (inv_mem hu.2)],
    map_smul_eq_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  refine (Finset.le_sum_of_subadditive _ (map_zero _) (map_add_le_add _) t _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ ?_
  rw [convolutionIntegrand_apply, hS, hS']
  refine (hB w v _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self B) (mul_le_mul
    (seminorm_slice_le C.isCompact J.isOpen (r + N) w [] φ y)
    (seminorm_slice_le C'.isCompact J'.isOpen r [] v ψ _) (apply_nonneg _ _) (apply_nonneg _ _))
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (abs_nonneg B)

/-- **Convolution is jointly continuous on the stages** of compact supports and open levels. -/
theorem continuous_convolution :
    Continuous fun p : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) ×
      adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf) ↦
        convolution hH ν C C' J J' p.1 p.2 :=
  (withSeminorms C.isCompact J.isOpen).continuous_bilinear_of_seminorm_le
    (withSeminorms C'.isCompact J'.isOpen)
    (withSeminorms (C.isCompact.mul C'.isCompact) (J ⊓ J').isOpen) (convolution hH ν C C' J J')
    fun i ↦ by
      obtain ⟨A, N, h⟩ := exists_forall_seminorm_convolution_le (I := I) hH ν C C' J J' i.1
      exact ⟨{(i.1 + N, i.2.1, [])}, {(i.1, [], i.2.2)}, A, fun φ ψ ↦ by
        simpa only [Finset.sum_singleton, seminormFamily_apply] using h i.2.1 i.2.2 φ ψ⟩

end adelicSchwartzStage

namespace AdelicSchwartzFunction

section Continuity

variable [T2Space Gf] (ν : HaarMeasureWithValues ℂ Gf)

/-- The convolution of functions from two stages is jointly continuous. -/
theorem continuous_convolution_ofStage (C C' : Compacts Gf) (J J' : OpenSubgroup Gf) :
    Continuous fun p : adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf) ×
      adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf) ↦
        convolution hH ν (ofStage C J p.1) (ofStage C' J' p.2) :=
  ((continuous_ofStage ⟨C * C', C.isCompact.mul C'.isCompact⟩ (J ⊓ J')).comp
    (adelicSchwartzStage.continuous_convolution hH ν C C' J J')).congr fun p ↦
      slices_injective (adelicSchwartzStage.coe_convolution hH ν p.1 p.2)

/-- With the second factor fixed, convolution of adelic Schwartz functions is continuous. -/
theorem continuous_convolution_left (Ψ : AdelicSchwartzFunction I H Gf) :
    Continuous fun Φ ↦ convolution hH ν Φ Ψ := by
  obtain ⟨C', J', ψ, rfl⟩ := exists_ofStage_eq Ψ
  exact (continuous_iff_continuous_comp ((convolution hH ν).flip (ofStage C' J' ψ))).2
    fun C J ↦ (continuous_convolution_ofStage hH ν C C' J J').comp (.prodMk_left ψ)

/-- With the first factor fixed, convolution of adelic Schwartz functions is continuous. -/
theorem continuous_convolution_right (Φ : AdelicSchwartzFunction I H Gf) :
    Continuous (convolution hH ν Φ) := by
  obtain ⟨C, J, φ, rfl⟩ := exists_ofStage_eq Φ
  exact (continuous_iff_continuous_comp _).2
    fun C' J' ↦ (continuous_convolution_ofStage hH ν C C' J J').comp (.prodMk_right φ)

end Continuity

/-! ### Convolution on the product group -/

section Product

variable [T2Space Gf] [MeasurableSpace Gf] {m : Measure Gf} [IsFiniteMeasureOnCompacts m]

/-- The convolution integrand of two pure tensors on `G × Gf` is a product of functions of the two
variables. -/
private theorem tensorEquiv_tmul_mul_tensorEquiv_tmul (a b : LieSchwartzFunction I H)
    (f k : compactlySupported ℂ Gf ℂ) (p q : G × Gf) :
    tensorEquiv I H Gf (a ⊗ₜ[ℂ] f) q * tensorEquiv I H Gf (b ⊗ₜ[ℂ] k) (q⁻¹ * p) =
      a q.1 * b (q.1⁻¹ * p.1) *
        ((f : LocallyConstant Gf ℂ) q.2 * (k : LocallyConstant Gf ℂ) (q.2⁻¹ * p.2)) := by
  simp only [tensorEquiv_tmul_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  ring

include hH in
/-- The convolution integrand `q ↦ Φ q * Ψ (q⁻¹ * p)` is integrable on `G × Gf`. -/
theorem integrable_mul_inv_mul [OpensMeasurableSpace Gf] (Φ Ψ : AdelicSchwartzFunction I H Gf)
    (p : G × Gf) : Integrable (fun q ↦ Φ q * Ψ (q⁻¹ * p)) (μ.prod m) := by
  induction Φ using induction_on_tmul with
  | add Φ Φ' h h' =>
    simp only [add_apply, add_mul]
    exact h.add h'
  | tmul a f =>
    induction Ψ using induction_on_tmul with
    | add Ψ Ψ' h h' =>
      simp only [add_apply, mul_add]
      exact h.add h'
    | tmul b k =>
      simp only [tensorEquiv_tmul_mul_tensorEquiv_tmul]
      exact (LieSchwartzFunction.integrable_mul_inv_mul hH a b p.1).mul_prod
        (compactlySupported.integrable_mul_inv_mul m f k p.2)

variable [BorelSpace Gf] [SFinite m] [m.IsMulLeftInvariant]

/-- **Convolution is convolution on the product group**: for the Haar measure on compact open sets
defined by a measure `m` on `Gf`, `(Φ * Ψ) p = ∫ q, Φ q * Ψ (q⁻¹ * p) ∂(μ.prod m)`. -/
theorem convolution_ofMeasureRCLike_apply (Φ Ψ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    convolution hH (.ofMeasureRCLike ℂ m) Φ Ψ p = ∫ q, Φ q * Ψ (q⁻¹ * p) ∂μ.prod m := by
  have := hH.sigmaFinite
  have hi (Φ Ψ : AdelicSchwartzFunction I H Gf) := integrable_mul_inv_mul hH Φ Ψ p (m := m)
  induction Φ using induction_on_tmul with
  | add Φ Φ' h h' =>
    simp only [map_add, LinearMap.add_apply, add_apply, add_mul, h, h']
    exact (integral_add (hi Φ Ψ) (hi Φ' Ψ)).symm
  | tmul a f =>
    induction Ψ using induction_on_tmul with
    | add Ψ Ψ' h h' =>
      simp only [map_add, add_apply, mul_add, h, h']
      exact (integral_add (hi _ Ψ) (hi _ Ψ')).symm
    | tmul b k =>
      simp only [tensorEquiv_tmul_mul_tensorEquiv_tmul]
      rw [integral_prod_mul (fun x ↦ a x * b (x⁻¹ * p.1)) fun y ↦
        (f : LocallyConstant Gf ℂ) y * (k : LocallyConstant Gf ℂ) (y⁻¹ * p.2),
        convolution_tensorEquiv_tmul, tensorEquiv_tmul_apply, LieSchwartzFunction.convolution_apply,
        HaarMeasureWithValues.convolution_ofMeasureRCLike_apply]

/-- **The integral of a convolution** of adelic Schwartz functions is the product of the
integrals. -/
theorem integral_convolution (Φ Ψ : AdelicSchwartzFunction I H Gf) :
    ∫ p, convolution hH (.ofMeasureRCLike ℂ m) Φ Ψ p ∂μ.prod m =
      (∫ p, Φ p ∂μ.prod m) * ∫ p, Ψ p ∂μ.prod m := by
  have := hH.sigmaFinite
  have hi (Φ : AdelicSchwartzFunction I H Gf) := Φ.integrable hH (m := m)
  have ht (a : LieSchwartzFunction I H) (f : compactlySupported ℂ Gf ℂ) :
      ∫ p, tensorEquiv I H Gf (a ⊗ₜ[ℂ] f) p ∂μ.prod m =
        (∫ g, a g ∂μ) * (HaarMeasureWithValues.ofMeasureRCLike ℂ m).integral f := by
    simp only [tensorEquiv_tmul_apply, HaarMeasureWithValues.integral_ofMeasureRCLike]
    exact integral_prod_mul a (f : LocallyConstant Gf ℂ)
  induction Φ using induction_on_tmul with
  | add Φ Φ' h h' =>
    simp only [map_add, LinearMap.add_apply, add_apply]
    rw [integral_add (hi _) (hi _), integral_add (hi _) (hi _), h, h', add_mul]
  | tmul a f =>
    induction Ψ using induction_on_tmul with
    | add Ψ Ψ' h h' =>
      simp only [map_add, add_apply]
      rw [integral_add (hi _) (hi _), integral_add (hi _) (hi _), h, h', mul_add]
    | tmul b k =>
      rw [convolution_tensorEquiv_tmul, ht, ht, ht, LieSchwartzFunction.integral_convolution,
        HaarMeasureWithValues.integral_convolution, mul_mul_mul_comm]

end Product

end AdelicSchwartzFunction

end TauCeti
