/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Perturbing linear forms over an ordered field

To move into an open chamber from one of its faces, the perturbation only has to
point inwards on the walls through the starting point. All strict inequalities
can be preserved simultaneously, without a topology on the field.
-/

public section

namespace Module.Dual

open Filter

/-- A positive step from `x` in direction `z` preserves all strict positive evaluations on
a finite family of vectors. At an initial zero the direction decides the sign. -/
theorem exists_pos_forall_pos_add_smul {K M ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommMonoid M] [Module K M] [Finite ι]
    (x z : Dual K M) (v : ι → M) :
    ∃ t : K, 0 < t ∧ ∀ i, (0 < x (v i) ∨ x (v i) = 0 ∧ 0 < z (v i)) →
      0 < (x + t • z) (v i) := by
  have h : ∀ᶠ c in atTop, ∀ i, 0 < x (v i) → 0 < z (v i) + c * x (v i) := by
    refine eventually_all.mpr fun i ↦ eventually_imp_distrib_left.mpr fun hi ↦ ?_
    exact (eventually_gt_atTop (-z (v i) / x (v i))).mono fun _ hc ↦
      neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hi).mp hc)
  obtain ⟨c, hc, hc'⟩ := ((eventually_gt_atTop (0 : K)).and h).exists
  refine ⟨c⁻¹, inv_pos.mpr hc, fun i hi ↦ ?_⟩
  rcases hi with hi | ⟨hi, hz⟩
  · simpa [mul_add, inv_mul_cancel_left₀ hc.ne', add_comm] using
      mul_pos (inv_pos.mpr hc) (hc' i hi)
  simpa [hi] using mul_pos (inv_pos.mpr hc) hz

end Module.Dual
