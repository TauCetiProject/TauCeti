/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Slices of Schwartz functions on `Lᵖ` products

Fixing one variable of a Schwartz function on the product `WithLp p (E × D)` gives a Schwartz
function of the other variable: `x ↦ f (x, y)` on `E` (`SchwartzMap.withLpSliceLeftCLM`) and
`y ↦ f (x, y)` on `D` (`SchwartzMap.withLpSliceRightCLM`). Both are continuous linear maps
between Schwartz spaces. They are the slices `SchwartzMap.sliceRightCLM` of the plain product,
read through the identification `WithLp p (E × D) ≃ E × D` (and, for the left slice, the swap of
the two factors). On the Euclidean product `WithLp 2 (E × D)` of two inner product spaces they are
the fibres on which an operator acting in one factor, with the other variable as a parameter,
acts.
-/

public section

open scoped SchwartzMap

namespace SchwartzMap

variable {𝕜 E D F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  {p : ENNReal} [Fact (1 ≤ p)]

/-- Fix the first variable of a Schwartz function on `WithLp p (E × D)`: the Schwartz function
`y ↦ f (x, y)` on `D`, as a continuous linear map. -/
noncomputable def withLpSliceRightCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (x : E) : 𝓢(WithLp p (E × D), F) →L[𝕜] 𝓢(D, F) :=
  sliceRightCLM 𝕜 x ∘L
    compCLMOfContinuousLinearEquiv 𝕜 (WithLp.prodContinuousLinearEquiv p ℝ E D).symm

@[simp]
theorem withLpSliceRightCLM_apply (x : E) (f : 𝓢(WithLp p (E × D), F)) (y : D) :
    withLpSliceRightCLM 𝕜 x f y = f (WithLp.toLp p (x, y)) := by
  simp [withLpSliceRightCLM]

theorem coe_withLpSliceRightCLM (x : E) (f : 𝓢(WithLp p (E × D), F)) :
    ⇑(withLpSliceRightCLM 𝕜 x f) = fun y ↦ f (WithLp.toLp p (x, y)) :=
  funext (withLpSliceRightCLM_apply x f)

/-- Fix the second variable of a Schwartz function on `WithLp p (E × D)`: the Schwartz function
`x ↦ f (x, y)` on `E`, as a continuous linear map. -/
noncomputable def withLpSliceLeftCLM (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (y : D) : 𝓢(WithLp p (E × D), F) →L[𝕜] 𝓢(E, F) :=
  sliceRightCLM 𝕜 y ∘L compCLMOfContinuousLinearEquiv 𝕜
    ((ContinuousLinearEquiv.prodComm ℝ D E).trans (WithLp.prodContinuousLinearEquiv p ℝ E D).symm)

@[simp]
theorem withLpSliceLeftCLM_apply (y : D) (f : 𝓢(WithLp p (E × D), F)) (x : E) :
    withLpSliceLeftCLM 𝕜 y f x = f (WithLp.toLp p (x, y)) := by
  simp [withLpSliceLeftCLM]

theorem coe_withLpSliceLeftCLM (y : D) (f : 𝓢(WithLp p (E × D), F)) :
    ⇑(withLpSliceLeftCLM 𝕜 y f) = fun x ↦ f (WithLp.toLp p (x, y)) :=
  funext (withLpSliceLeftCLM_apply y f)

end SchwartzMap
