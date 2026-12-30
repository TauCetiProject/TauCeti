/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Nat.Cast.Basic
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# Homomorphisms with finite range

A composite of two group homomorphisms has finite range if one of them has. So an action through a
finite quotient, given by a homomorphism with finite range, stays one if it is restricted along a
homomorphism to the acting group or followed by a homomorphism of the groups of automorphisms. The
theorem `MonoidHom.finite_range_comp` assumes instead that the group in the middle is finite.

The trivial homomorphism has finite range, and its range has one element.

## Main results

* `MonoidHom.finite_range_comp_of_left`: `g.comp f` has finite range if `g` has.
* `MonoidHom.finite_range_comp_of_right`: `g.comp f` has finite range if `f` has.
* `MonoidHom.finite_range_one`: the trivial homomorphism has finite range.
* `MonoidHom.neZero_natCard_range_of_eq_one`: the order of the range of a trivial homomorphism is
  nonzero in every nontrivial semiring.
-/

public section

namespace MonoidHom

variable {G H K : Type*} [Group G] [Group H] [Group K] (g : H →* K) (f : G →* H)

/-- The composite `g.comp f` has finite range if `g` has finite range. -/
instance finite_range_comp_of_left [Finite g.range] : Finite (g.comp f).range := by
  rw [← g.subtype_comp_rangeRestrict, comp_assoc]
  exact finite_range_comp _ _

/-- The composite `g.comp f` has finite range if `f` has finite range. -/
instance finite_range_comp_of_right [Finite f.range] : Finite (g.comp f).range := by
  rw [← f.subtype_comp_rangeRestrict, ← comp_assoc]
  exact finite_range_comp _ _

/-- The trivial homomorphism has finite range. -/
instance finite_range_one : Finite (1 : G →* H).range := by
  rw [range_one]
  infer_instance

variable {f} in
/-- The range of a trivial homomorphism has one element, so its order is nonzero in every nontrivial
semiring. -/
theorem neZero_natCard_range_of_eq_one (hf : f = 1) (R : Type*) [AddMonoidWithOne R]
    [NeZero (1 : R)] : NeZero (Nat.card f.range : R) :=
  ⟨by simp [hf, range_one]⟩

end MonoidHom
