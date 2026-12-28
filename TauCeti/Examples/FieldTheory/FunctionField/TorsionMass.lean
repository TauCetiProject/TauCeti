/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.FunctionField.Zeta.TorsionMass
import TauCeti.FieldTheory.FunctionField.Zeta.RatFunc

/-!
# Masses of torsion sheaves on the projective line over `𝔽₂`

The projective line over `𝔽₂` has three rational points and one point of degree two. The torsion
sheaves of degree one on it are the three skyscrapers, each with trivial automorphism group `𝔽₂ˣ`,
so their mass is `3`. In degree two there are

* the sheaves supported at one rational point, `𝒪 / 𝔪²` with two automorphisms and `κ²` with
  `|GL₂(𝔽₂)| = 6` automorphisms, of mass `3 * (1/2 + 1/6) = 2`;
* the sums of two skyscrapers at distinct rational points, of mass `3`;
* the skyscraper at the point of degree two, of mass `1 / |𝔽₄ˣ| = 1/3`,

of total mass `16/3`. This differs from `9/2`, the coefficient of `s²` in the ordinary exponential
`exp(3 s)`.
-/

public section

open Finset

namespace TauCeti.TorsionMassExamples

/-- On the projective line over `𝔽₂` the torsion sheaves of degree one have mass `3`. -/
theorem groupoidMass_torsionSheafOfDegree_one_ratFunc_zmod_two :
    groupoidMass (torsionSheafOfDegree (ZMod 2) (RatFunc (ZMod 2)) 1).FullSubcategory = 3 := by
  rw [groupoidMass_torsionSheafOfDegree_one (IsFunctionField.ratFunc _),
    pointCount_ratFunc _ one_ne_zero]
  norm_num [Nat.card_zmod]

/-- On the projective line over `𝔽₂` the torsion sheaves of degree two have mass `16/3`. -/
theorem groupoidMass_torsionSheafOfDegree_two_ratFunc_zmod_two :
    groupoidMass (torsionSheafOfDegree (ZMod 2) (RatFunc (ZMod 2)) 2).FullSubcategory = 16 / 3 := by
  have h := natCard_pow_mul_groupoidMass_torsionSheafOfDegree
    (IsFunctionField.ratFunc (ZMod 2)) 2
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.sub_zero,
    effectiveDivisorCount_ratFunc, Nat.card_zmod, Nat.add_one_sub_one,
    groupoidMass_torsionSheafOfDegree_one_ratFunc_zmod_two,
    groupoidMass_torsionSheafOfDegree_zero (IsFunctionField.ratFunc (ZMod 2))] at h
  norm_num at h
  linarith

end TauCeti.TorsionMassExamples
