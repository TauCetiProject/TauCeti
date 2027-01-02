/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Instances.AddCircle.ZSMulAdd

/-!
# The derivative of the maps `x ↦ k • x + c` of a circle

On the circle `AddCircle p = ℝ ⧸ pℤ`, the map `x ↦ k • x + c` with `k : ℤ`
(`AddCircle.zsmulAdd k c`) has derivative `k` at every point.

## Main results

* `AddCircle.mfderiv_zsmulAdd`: its derivative is `k`.
* `AddCircle.mfderiv_zsmulAdd_surjective`: for `k ≠ 0` its derivative is surjective.
-/

public section

open scoped Manifold ContDiff

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- The map `x ↦ k • x + c` has derivative `k` at every point. -/
@[simp]
theorem mfderiv_zsmulAdd (k : ℤ) (c x : AddCircle p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (zsmulAdd k c) x = (k : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  have hk : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle p ↦ k • y) x :=
    (TauCeti.contMDiff_zsmul (n := 1) k x).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (· + c) (k • x) :=
    ((contMDiff_id.add contMDiff_const : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 _) _).mdifferentiableAt
      one_ne_zero
  rw [coe_zsmulAdd, show (fun y : AddCircle p ↦ k • y + c) = (· + c) ∘ (k • ·) from rfl,
    mfderiv_comp x hc hk, mfderiv_add_right, mfderiv_zsmul]
  exact (ContinuousLinearMap.id_comp _).trans (Int.cast_smul_eq_zsmul ℝ k _).symm

/-- For `k ≠ 0`, the derivative of `x ↦ k • x + c` is surjective at every point. -/
theorem mfderiv_zsmulAdd_surjective {k : ℤ} (hk : k ≠ 0) (c x : AddCircle p) :
    Function.Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (zsmulAdd k c) x) := by
  rw [mfderiv_zsmulAdd]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)).smul_bijective.surjective

end AddCircle
