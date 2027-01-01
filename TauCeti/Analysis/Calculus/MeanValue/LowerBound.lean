/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Growth along a segment from a lower bound on a directional derivative

If the derivative of a real function in the direction `v` is at least `ρ` along the segment from `x`
to `x + s • v`, `s ≥ 0`, then the function grows by at least `ρ s` along it
(`Convex.add_mul_le_of_le_hasFDerivWithinAt_apply`). The derivative is taken within a convex set
containing the two end points, so the segment may run in the boundary of the set. In one variable
this is Mathlib's `Convex.mul_sub_le_image_sub_of_le_deriv`.
-/

public section

open Set

/-- **The lower mean value inequality along a segment.** Let `f` have the derivative `f'` within a
convex set `K` containing `x` and `x + s • v`, where `s ≥ 0`. If `f' (x + t • v) v ≥ ρ` for every
`t ∈ [0, s]`, then `f (x + s • v) ≥ f x + ρ s`. -/
theorem Convex.add_mul_le_of_le_hasFDerivWithinAt_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {f : E → ℝ} {f' : E → StrongDual ℝ E} {ρ s : ℝ} {x v : E}
    (hK : Convex ℝ K) (hf : ∀ y ∈ K, HasFDerivWithinAt f (f' y) K y) (hs : 0 ≤ s) (hx : x ∈ K)
    (hxs : x + s • v ∈ K) (hρ : ∀ t ∈ Icc 0 s, ρ ≤ f' (x + t • v) v) :
    f x + ρ * s ≤ f (x + s • v) := by
  obtain ⟨z, hz, h⟩ := domain_mvt hf hK hx hxs
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have := hρ (t * s) ⟨mul_nonneg ht.1 hs, mul_le_of_le_one_left hs ht.2⟩
  simp only [add_sub_cancel_left, smul_smul, map_smul, smul_eq_mul] at h
  nlinarith
