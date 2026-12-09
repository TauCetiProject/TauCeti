/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Composition with a map commuting with a scalar

Mathlib's `ContinuousLinearMap.compLpL` sends `c • f` to `σ c • L.compLp f` when `c` is a scalar
of the field over which `L` is semilinear. This file treats a scalar `c` from an unrelated ring
`R` acting on both the source and the target of `L`: if `L (c • x) = c • L x` for every `x`, then
pushing an `Lᵖ` class forward along `L` commutes with multiplication by `c`
(`ContinuousLinearMap.compLpL_smul_of_map_smul`). A typical use is a real-linear map between
complex Banach spaces that happens to commute with one complex scalar.
-/

public section

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal

variable {α E F 𝕜 𝕜' R : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  [NormedRing R] [Module R E] [IsBoundedSMul R E] [Module R F] [IsBoundedSMul R F]

/-- Pushing an `Lᵖ` class forward along a continuous semilinear map that commutes with
multiplication by a scalar `c` commutes with multiplication by `c`. -/
theorem compLpL_smul_of_map_smul (L : E →SL[σ] F) {c : R} (hL : ∀ x, L (c • x) = c • L x)
    (f : Lp E p μ) : L.compLpL p μ (c • f) = c • L.compLpL p μ f := by
  ext1
  filter_upwards [L.coeFn_compLpL (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (L.compLpL p μ f),
    L.coeFn_compLpL f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, Pi.smul_apply, Pi.smul_apply, hL, h₄]

end ContinuousLinearMap
