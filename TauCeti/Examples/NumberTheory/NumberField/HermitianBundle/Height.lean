/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Height

/-!
# The height of a linear map: examples

Multiplication by `2` on the trivial line `Ō_ℚ` has archimedean operator norm `2`, and its height is
`0`: the finite places contribute `-log 2`. So the archimedean part alone is not the height.
-/

public section

open scoped TensorProduct
open NumberField TauCeti

namespace TauCeti.HermitianBundleHeightExamples

/-- Multiplication by `2` on `Ō_ℚ` has height `0`. -/
example : (HermitianMetric.trivial ℚ).height (HermitianMetric.trivial ℚ)
    ((2 : ℚ) • LinearMap.id) = 0 := by
  have : Nontrivial (ℚ ⊗[𝓞 ℚ] 𝓞 ℚ) := (TensorProduct.rid (𝓞 ℚ) ℚ).toEquiv.nontrivial
  have hid : (LinearMap.id : ℚ ⊗[𝓞 ℚ] 𝓞 ℚ →ₗ[ℚ] ℚ ⊗[𝓞 ℚ] 𝓞 ℚ) ≠ 0 := by
    rw [← Module.End.one_eq_id]
    exact one_ne_zero
  rw [HermitianMetric.height_smul _ _ two_ne_zero hid, HermitianMetric.height_id]

/-- Multiplication by `2` on `Ō_ℚ` has operator norm `2` at the complex embedding of `ℚ`. -/
example (σ : ℚ →+* ℂ) : (HermitianMetric.trivial ℚ).opNorm (HermitianMetric.trivial ℚ) σ
    ((2 : ℚ) • LinearMap.id) = 2 := by
  have : Nontrivial (ℚ ⊗[𝓞 ℚ] 𝓞 ℚ) := (TensorProduct.rid (𝓞 ℚ) ℚ).toEquiv.nontrivial
  rw [HermitianMetric.opNorm_smul, HermitianMetric.opNorm_id]
  simp

end TauCeti.HermitianBundleHeightExamples
