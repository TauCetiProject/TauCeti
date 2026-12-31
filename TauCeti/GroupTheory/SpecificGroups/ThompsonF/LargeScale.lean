/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Hyperbolic.Basic
public import TauCeti.Geometry.Group.WordMetric.Growth
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generators
import TauCeti.Geometry.Group.Hyperbolic.Commute
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.EndpointSlope
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generation
import TauCeti.GroupTheory.SpecificGroups.ThompsonF.WreathProduct

/-!
# Growth and non-hyperbolicity of Thompson's group `F`

Thompson's group `F` has exponential growth and is not a hyperbolic group.

As `F` has no free subgroup of rank two (`TauCeti.ThompsonF.not_injective_freeGroup_hom`), its
growth has to come from elsewhere: `F` contains the restricted wreath product `ℤ ≀ ℤ`, in which the
shift and the product of the lamp and the shift generate a free submonoid of rank two.

The elements `x 0 * (x 1)⁻¹` and `x 2` of `F` commute, and the logarithms of the slopes at `0` and
at `1` take the values `(-1, 0)` and `(0, 1)` on them. In a hyperbolic group the values of two
homomorphisms to `ℝ` on a commuting pair are always proportional
(`Group.IsHyperbolic.map_mul_map_eq_of_commute`), so `F` is not hyperbolic.

## Main results

* `TauCeti.ThompsonF.growthExponent_pos`: the volume growth exponent of `F` is positive for every
  finite generating family.
* `TauCeti.ThompsonF.exists_one_lt_pow_le_ncard`: for some `c > 1` and every `n`, at least `c ^ n`
  elements of `F` are products of `n` factors from `1`, `x 0`, `(x 0)⁻¹`, `x 1`, `(x 1)⁻¹`.
* `TauCeti.ThompsonF.not_isHyperbolic`: `F` is not hyperbolic.

## References

* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*).
* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §4.
-/

public section

open Group
open scoped Pointwise

namespace TauCeti.ThompsonF

/-- **Thompson's group `F` has exponential growth**: its volume growth exponent is positive for
every finite generating family. -/
theorem growthExponent_pos {ι : Type*} [Finite ι] (P : Generators ThompsonF ι) :
    0 < P.growthExponent := by
  obtain ⟨φ, hφ⟩ := exists_injective_intWreathInt_hom
  refine P.growthExponent_pos_of_freeMonoid_lift_injective
    (f := φ ∘ ![IntWreathInt.shift, IntWreathInt.lamp * IntWreathInt.shift]) ?_
  rw [← FreeMonoid.comp_lift]
  exact hφ.comp IntWreathInt.freeMonoid_lift_shift_lamp_mul_shift_injective

/-- **Exponential growth of `F` for the generators `x 0` and `x 1`**: for some `c > 1` and every
`n`, at least `c ^ n` elements of `F` are products of `n` factors from `1`, `x 0`, `(x 0)⁻¹`, `x 1`,
`(x 1)⁻¹`. -/
theorem exists_one_lt_pow_le_ncard :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, c ^ n ≤ (({1, x 0, (x 0)⁻¹, x 1, (x 1)⁻¹} : Set ThompsonF) ^ n).ncard := by
  let P := Generators.ofSet closure_x_zero_x_one_eq_top
  refine ⟨Real.exp P.growthExponent, Real.one_lt_exp_iff.2 (growthExponent_pos P), fun n ↦ ?_⟩
  have hS : ({1, x 0, (x 0)⁻¹, x 1, (x 1)⁻¹} : Set ThompsonF) =
      insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) := by
    simp only [P, Generators.ofSet_val, Subtype.range_coe, Set.inv_insert, Set.inv_singleton]
    grind
  rw [hS, ← P.setOf_wordLength_le_eq_pow, ← P.growth_def]
  exact P.exp_growthExponent_pow_le_growth n

/-- **Thompson's group `F` is not hyperbolic.** -/
theorem not_isHyperbolic : ¬ IsHyperbolic ThompsonF := fun _ ↦ by
  -- The logarithms of the slopes at `0` and at `1`, as homomorphisms to `ℝ`.
  have h := IsHyperbolic.map_mul_map_eq_of_commute (commute_x_zero_mul_inv_x_one le_rfl)
    ((Int.castAddHom ℝ).comp logSlopeZero.toAdditiveLeft)
    ((Int.castAddHom ℝ).comp logSlopeOne.toAdditiveLeft)
  -- Their values on the commuting pair are `(-1, 0)` and `(0, 1)`, so `h` says `-1 * 1 = 0 * 0`.
  simp [logSlopeZero_x_of_ne_zero] at h

end TauCeti.ThompsonF
