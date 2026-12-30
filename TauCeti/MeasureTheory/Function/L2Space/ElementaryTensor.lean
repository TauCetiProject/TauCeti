/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Elementary tensors in vector-valued L²

The inner product of the functions `ω ↦ f ω • x` and `ω ↦ g ω • y` factors into the scalar
L² inner product of `f` and `g` and the inner product of `x` and `y`.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace MeasureTheory

/-- The L² inner product of two elementary tensors factors into the scalar and vector
inner products. -/
@[simp]
theorem Lp.inner_toSpanSingleton_compLp {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : Lp 𝕜 2 μ) (x y : E) :
    ⟪(toSpanSingleton 𝕜 x).compLp f, (toSpanSingleton 𝕜 y).compLp g⟫_𝕜 =
      ⟪f, g⟫_𝕜 * ⟪x, y⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(toSpanSingleton 𝕜 x).coeFn_compLp f,
    (toSpanSingleton 𝕜 y).coeFn_compLp g] with ω hx hy
  rw [hx, hy]
  simpa only [toSpanSingleton_apply, lsmul_apply] using
    TauCeti.inner_lsmul_lsmul (f ω) (g ω) x y

end MeasureTheory
