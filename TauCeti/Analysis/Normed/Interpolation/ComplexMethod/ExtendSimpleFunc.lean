/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Maps from `Lᵖ` into a complex interpolation space, built on simple functions

Let `Φ : Lᵖ(μ; E) → V` be a continuous linear map into the ambient space of a compatible couple
`(X₀, X₁)`, with `p < ∞`. If for every simple function `g` some `v ∈ [X₀, X₁]_θ` of norm at most
`‖g‖_p` has image `Φ g` in `V`, then `Φ` factors through `[X₀, X₁]_θ` by a continuous linear map
of norm at most one. This is how inclusions `Lᵖ ⊆ [X₀, X₁]_θ` are proved: one interpolates simple
functions explicitly and extends by density of the simple functions in `Lᵖ`.

## Main declarations

* `TauCeti.CompatibleCouple.ComplexMethodSpace.extendSimpleFunc`: the factorisation
  `Lᵖ(μ; E) → [X₀, X₁]_θ`. It lies over `Φ`
  (`TauCeti.CompatibleCouple.ComplexMethodSpace.sumSpaceEmbed_toSum_extendSimpleFunc`), has norm at
  most one (`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_extendSimpleFunc_le`), and is
  injective when `Φ` is.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (Φ : Lp E p μ →L[ℂ] V)

attribute [local instance] Lp.simpleFunc.module

private theorem sumSpaceEmbed_toSum_choose
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
      C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) (g : Lp.simpleFunc E p μ) :
    C.sumSpaceEmbed (toSum (h g).choose) = Φ g :=
  (h g).choose_spec.1

/-- The linear map on simple functions chosen by the hypothesis of `extendSimpleFunc`. -/
private def simpleFuncMap
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
      C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp.simpleFunc E p μ →ₗ[ℂ] C.ComplexMethodSpace θ where
  toFun g := (h g).choose
  map_add' g g' := ext <| C.sumSpace_ext <| by
    rw [sumSpaceEmbed_toSum_choose]
    simp [sumSpaceEmbed_toSum_choose]
  map_smul' c g := ext <| C.sumSpace_ext <| by
    rw [sumSpaceEmbed_toSum_choose]
    simp [sumSpaceEmbed_toSum_choose]

private theorem sumSpaceEmbed_toSum_simpleFuncMap
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
      C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) (g : Lp.simpleFunc E p μ) :
    C.sumSpaceEmbed (toSum (simpleFuncMap Φ h g)) = Φ g :=
  sumSpaceEmbed_toSum_choose Φ h g

private theorem norm_simpleFuncMap_le
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
      C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) (g : Lp.simpleFunc E p μ) :
    ‖simpleFuncMap Φ h g‖ ≤ 1 * ‖Lp.simpleFunc.coeToLp α E ℂ g‖ :=
  (one_mul (‖(g : Lp E p μ)‖)).symm ▸ (h g).choose_spec.2

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- **Extension from simple functions.** Let `Φ : Lᵖ(μ; E) → V` be a continuous linear map into
the ambient space of the couple, such that the image `Φ g` of every simple function `g` is the
image of some `v ∈ [X₀, X₁]_θ` with `‖v‖_θ ≤ ‖g‖_p`. For `p < ∞` this continuous linear map
`Lᵖ(μ; E) → [X₀, X₁]_θ` lies over `Φ` (`sumSpaceEmbed_toSum_extendSimpleFunc`) and has norm at
most one (`norm_extendSimpleFunc_le`). -/
def extendSimpleFunc
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
      C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp E p μ →L[ℂ] C.ComplexMethodSpace θ :=
  (simpleFuncMap Φ h).extendOfNorm
    (Lp.simpleFunc.coeToLp α E ℂ : Lp.simpleFunc E p μ →L[ℂ] Lp E p μ).toLinearMap

variable {Φ} (h : ∀ g : Lp.simpleFunc E p μ, ∃ v : C.ComplexMethodSpace θ,
  C.sumSpaceEmbed (toSum v) = Φ g ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖) (hp : p ≠ ∞)
include hp

/-- `extendSimpleFunc` lies over `Φ`: the element of `[X₀, X₁]_θ` it produces from `f` has image
`Φ f` in the ambient space. -/
@[simp]
theorem sumSpaceEmbed_toSum_extendSimpleFunc [T2Space V] (f : Lp E p μ) :
    C.sumSpaceEmbed (toSum (extendSimpleFunc Φ h f)) = Φ f := by
  refine congrFun ((Lp.simpleFunc.denseRange hp).equalizer
    (C.sumSpaceEmbed.comp (toSum.comp (extendSimpleFunc Φ h))).continuous Φ.continuous
    (funext fun g => ?_)) f
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [← sumSpaceEmbed_toSum_simpleFuncMap Φ h g, extendSimpleFunc]
  congr 2
  exact LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange hp) ⟨1, norm_simpleFuncMap_le Φ h⟩ g

/-- `extendSimpleFunc` does not increase norms. -/
theorem norm_extendSimpleFunc_le (f : Lp E p μ) : ‖extendSimpleFunc Φ h f‖ ≤ ‖f‖ := by
  rw [extendSimpleFunc]
  simpa using LinearMap.norm_extendOfNorm_apply_le (Lp.simpleFunc.denseRange hp) 1
    (norm_simpleFuncMap_le Φ h) f

/-- `extendSimpleFunc` has operator norm at most one. -/
theorem opNorm_extendSimpleFunc_le : ‖extendSimpleFunc Φ h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using norm_extendSimpleFunc_le h hp f

/-- `extendSimpleFunc` is injective when `Φ` is. -/
theorem extendSimpleFunc_injective [T2Space V] (hΦ : Function.Injective Φ) :
    Function.Injective (extendSimpleFunc Φ h) := fun f g hfg => hΦ <| by
  rw [← sumSpaceEmbed_toSum_extendSimpleFunc h hp, hfg, sumSpaceEmbed_toSum_extendSimpleFunc h hp]

end TauCeti.CompatibleCouple.ComplexMethodSpace
