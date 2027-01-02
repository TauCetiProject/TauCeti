/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.RelativeApproximation
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Injectivity from approximate reconstruction

If an additive sampling map `S` on a normed additive group admits a reconstruction `R`
with `‖v - R (S v)‖ ≤ η * ‖v‖` for every vector `v` and `η < 1`, then `S` is injective.
This certifies that samples determine the original vector from an error bound on an
approximate, possibly nonlinear reconstruction, without requiring an exact left inverse.
-/

public section

namespace TauCeti

/-- An additive sampling map admitting a reconstruction with uniform relative norm error
strictly below one on a normed additive group is injective. -/
theorem _root_.AddMonoidHomClass.injective_of_norm_sub_comp_le_mul
    {E F 𝓢 : Type*} [NormedAddGroup E] [AddZeroClass F] [FunLike 𝓢 E F]
    [AddMonoidHomClass 𝓢 E F] (S : 𝓢) (R : F → E) {η : ℝ} (hη : η < 1)
    (h : ∀ v, ‖v - R (S v)‖ ≤ η * ‖v‖) : Function.Injective S := by
  have hR0 : R 0 = 0 := by
    simpa only [map_zero, zero_sub, norm_neg, norm_zero, mul_zero, norm_le_zero_iff] using h 0
  refine (injective_iff_map_eq_zero S).2 fun x hx ↦ ?_
  exact eq_zero_of_mul_norm_le_norm (sub_pos.mpr hη)
    (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm
      (x := R (S x)) (y := x) ((norm_sub_rev _ _).trans_le (h x))).1
    (by rw [hx, hR0])

end TauCeti
