/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of additive characters over cosets

An additive character `χ` that is nontrivial on an additive subgroup `H` has integral zero over
every coset `x₀ + H`, for any right-invariant measure: translating by an element `v ∈ H` with
`χ v ≠ 1` multiplies the integral by `χ v` and leaves the coset unchanged. No finiteness of the
measure or integrability of `χ` is needed, because the Bochner integral is totalized.

## Main results

* `AddChar.setIntegral_vadd_addSubgroup_eq_zero`: integrals of a character over cosets of a
  subgroup on which it is nontrivial vanish.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory
open scoped Pointwise

namespace AddChar

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (χ : AddChar G Circle) (μ : Measure G) [μ.IsAddRightInvariant]

/-- **Orthogonality on cosets.** If the character `χ` is nontrivial on the additive subgroup `H`,
as witnessed by `v ∈ H` with `χ v ≠ 1`, then its integral over every coset `x₀ + H` vanishes for
a right-invariant measure. -/
theorem setIntegral_vadd_addSubgroup_eq_zero (H : AddSubgroup G) (x₀ : G) {v : G} (hv : v ∈ H)
    (hχ : χ v ≠ 1) : ∫ x in x₀ +ᵥ (H : Set G), (χ x : ℂ) ∂μ = 0 := by
  -- right translation by `v` is the action of `op v`, which fixes the coset since `-v ∈ H`
  have hpre : (· + v) ⁻¹' (x₀ +ᵥ (H : Set G)) = x₀ +ᵥ (H : Set G) := by
    change (fun y ↦ AddOpposite.op v +ᵥ y) ⁻¹' _ = _
    rw [Set.preimage_vadd, ← AddOpposite.op_neg, leftAddCoset_rightAddCoset,
      rightAddCoset_mem_rightAddCoset H (H.neg_mem hv)]
  have key := setIntegral_map_equiv (μ := μ) (MeasurableEquiv.addRight v) (fun x ↦ (χ x : ℂ))
    (x₀ +ᵥ (H : Set G))
  rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self, hpre] at key
  simp only [map_add_eq_mul, Circle.coe_mul, integral_mul_const] at key
  refine ((mul_eq_mul_left_iff.1 ((mul_one _).trans key)).resolve_left fun h ↦ hχ ?_)
  exact Circle.coe_inj.1 (h.symm.trans Circle.coe_one.symm)

end AddChar
