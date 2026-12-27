/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Lifting a map out of `Lᵖ` through an injection, from its values on simple functions

Let `Φ : Lᵖ(μ; E) → V` be a continuous linear map into a Hausdorff topological vector space, and
let `ι : W → V` be a continuous linear injection from a Banach space `W`. Suppose that for every
simple function `g` some `w ∈ W` of norm at most `‖g‖_p` has image `ι w = Φ g`. For `p < ∞` the
simple functions are dense in `Lᵖ`, so `Φ` factors as `ι ∘ Ψ` for a continuous linear map
`Ψ : Lᵖ(μ; E) → W` of norm at most one.

This is how inclusions of `Lᵖ` spaces into interpolation spaces are proved: `W` is an
interpolation space of a couple, `ι` its inclusion into the ambient space of the couple, and the
required elements `w` are obtained by interpolating simple functions explicitly.

## Main declarations

* `ContinuousLinearMap.liftOfSimpleFunc`: the factorisation `Ψ : Lᵖ(μ; E) → W`. It lifts `Φ`
  (`ContinuousLinearMap.apply_liftOfSimpleFunc`), has norm at most one
  (`ContinuousLinearMap.norm_liftOfSimpleFunc_le`), preserves norms when the chosen elements do
  (`ContinuousLinearMap.norm_liftOfSimpleFunc`), and is injective when `Φ` is
  (`ContinuousLinearMap.liftOfSimpleFunc_injective`).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E W V α : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (Φ : Lp E p μ →L[𝕜] V) (ι : W →L[𝕜] V) (hι : Function.Injective ι)

attribute [local instance] Lp.simpleFunc.module

/-- The linear map on simple functions chosen by the hypothesis of `liftOfSimpleFunc`. -/
private def simpleFuncLift
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp.simpleFunc E p μ →ₗ[𝕜] W :=
  (Φ.toLinearMap.comp (Lp.simpleFunc.coeToLp α E 𝕜).toLinearMap).codLift ι.toLinearMap hι
    fun g ↦ ⟨(h g).choose, (h g).choose_spec.1⟩

private theorem ι_simpleFuncLift
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
    (g : Lp.simpleFunc E p μ) : ι (simpleFuncLift Φ ι hι h g) = Φ g := by
  rw [simpleFuncLift]
  exact LinearMap.congr_fun (LinearMap.comp_codLift _ _ hι _) g

private theorem norm_simpleFuncLift_le
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
    (g : Lp.simpleFunc E p μ) :
    ‖simpleFuncLift Φ ι hι h g‖ ≤ 1 * ‖Lp.simpleFunc.coeToLp α E 𝕜 g‖ := by
  rw [one_mul, hι ((ι_simpleFuncLift Φ ι hι h g).trans (h g).choose_spec.1.symm)]
  exact (h g).choose_spec.2

variable [CompleteSpace W]

/-- **Lifting from simple functions.** Let `Φ : Lᵖ(μ; E) → V` be continuous linear and
`ι : W → V` a continuous linear injection from a Banach space, such that `Φ g = ι w` for every
simple function `g` and some `w ∈ W` with `‖w‖ ≤ ‖g‖_p`. For `p < ∞` this continuous linear map
`Lᵖ(μ; E) → W` lifts `Φ` through `ι` (`apply_liftOfSimpleFunc`) and has norm at most one
(`norm_liftOfSimpleFunc_le`). -/
def liftOfSimpleFunc
    (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖) :
    Lp E p μ →L[𝕜] W :=
  (simpleFuncLift Φ ι hι h).extendOfNorm
    (Lp.simpleFunc.coeToLp α E 𝕜 : Lp.simpleFunc E p μ →L[𝕜] Lp E p μ).toLinearMap

variable {Φ ι hι} (h : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖w‖ ≤ ‖(g : Lp E p μ)‖)
  (hp : p ≠ ∞)
include hp

/-- `liftOfSimpleFunc` lifts `Φ` through `ι`. -/
@[simp]
theorem apply_liftOfSimpleFunc [T2Space V] (f : Lp E p μ) :
    ι (Φ.liftOfSimpleFunc ι hι h f) = Φ f := by
  refine congrFun ((Lp.simpleFunc.denseRange hp).equalizer
    (ι.comp (Φ.liftOfSimpleFunc ι hι h)).continuous Φ.continuous (funext fun g => ?_)) f
  simp only [Function.comp_apply, coe_comp]
  rw [liftOfSimpleFunc]
  exact (congrArg ι (LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange hp)
    ⟨1, norm_simpleFuncLift_le Φ ι hι h⟩ g)).trans (ι_simpleFuncLift Φ ι hι h g)

/-- `liftOfSimpleFunc` does not increase norms. -/
theorem norm_liftOfSimpleFunc_le (f : Lp E p μ) : ‖Φ.liftOfSimpleFunc ι hι h f‖ ≤ ‖f‖ := by
  rw [liftOfSimpleFunc]
  simpa using LinearMap.norm_extendOfNorm_apply_le (Lp.simpleFunc.denseRange hp) 1
    (norm_simpleFuncLift_le Φ ι hι h) f

/-- `liftOfSimpleFunc` preserves norms when, for every simple function `g`, some `w ∈ W` with
`ι w = Φ g` has norm at least `‖g‖_p`. -/
theorem norm_liftOfSimpleFunc
    (h' : ∀ g : Lp.simpleFunc E p μ, ∃ w : W, ι w = Φ g ∧ ‖(g : Lp E p μ)‖ ≤ ‖w‖)
    (f : Lp E p μ) : ‖Φ.liftOfSimpleFunc ι hι h f‖ = ‖f‖ := by
  have hnorm (g : Lp.simpleFunc E p μ) :
      ‖simpleFuncLift Φ ι hι h g‖ = ‖Lp.simpleFunc.coeToLp α E 𝕜 g‖ := by
    refine le_antisymm (by simpa using norm_simpleFuncLift_le Φ ι hι h g) ?_
    obtain ⟨w, hw, hgw⟩ := h' g
    rw [hι ((ι_simpleFuncLift Φ ι hι h g).trans hw.symm)]
    exact hgw
  rw [liftOfSimpleFunc, ← LinearMap.extendOfIsometry_apply _ (Lp.simpleFunc.denseRange hp) hnorm]
  exact LinearIsometry.norm_map _ f

/-- `liftOfSimpleFunc` has operator norm at most one. -/
theorem opNorm_liftOfSimpleFunc_le : ‖Φ.liftOfSimpleFunc ι hι h‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (Lp.simpleFunc.denseRange hp) zero_le_one
    (norm_simpleFuncLift_le Φ ι hι h)

/-- `liftOfSimpleFunc` is injective when `Φ` is. -/
theorem liftOfSimpleFunc_injective [T2Space V] (hΦ : Function.Injective Φ) :
    Function.Injective (Φ.liftOfSimpleFunc ι hι h) := fun f g hfg => hΦ <| by
  rw [← apply_liftOfSimpleFunc (hι := hι) h hp, hfg, apply_liftOfSimpleFunc (hι := hι) h hp]

end ContinuousLinearMap
