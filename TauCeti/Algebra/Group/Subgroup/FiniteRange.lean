/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# Homomorphisms with finite range

The trivial homomorphism has finite range. A composite of two group homomorphisms has finite range
if one of them has. So an action through a finite quotient, given by a homomorphism with finite
range, stays one if it is restricted along a homomorphism to the acting group or followed by a
homomorphism of the groups of automorphisms. The theorem `MonoidHom.finite_range_comp` assumes
instead that the group in the middle is finite. The range of a trivial homomorphism has order `1`,
so its order is nonzero wherever `1 ≠ 0`.

## Main results

* `MonoidHom.finite_range_one`: the trivial homomorphism has finite range.
* `MonoidHom.finite_range_comp_of_left`: `g.comp f` has finite range if `g` has.
* `MonoidHom.finite_range_comp_of_right`: `g.comp f` has finite range if `f` has.
* `MonoidHom.neZero_natCard_range_of_eq_one`: the order of the range of a trivial homomorphism is
  nonzero wherever `1 ≠ 0`.
-/

public section

namespace MonoidHom

variable {G H K : Type*} [Group G] [Group H] [Group K] (g : H →* K) (f : G →* H)

/-- The trivial homomorphism has finite range. -/
instance finite_range_one : Finite (1 : G →* H).range := by
  rw [range_one]
  infer_instance

/-- The composite `g.comp f` has finite range if `g` has finite range. -/
instance finite_range_comp_of_left [Finite g.range] : Finite (g.comp f).range := by
  rw [← g.subtype_comp_rangeRestrict, comp_assoc]
  exact finite_range_comp _ _

/-- The composite `g.comp f` has finite range if `f` has finite range. -/
instance finite_range_comp_of_right [Finite f.range] : Finite (g.comp f).range := by
  rw [← f.subtype_comp_rangeRestrict, ← comp_assoc]
  exact finite_range_comp _ _

/-- The range of a trivial homomorphism has order `1`, which is nonzero in every `R` with
`1 ≠ 0`. -/
theorem neZero_natCard_range_of_eq_one {R : Type*} [AddMonoidWithOne R] [NeZero (1 : R)]
    {f : G →* H} (hf : f = 1) : NeZero (Nat.card f.range : R) :=
  ⟨by simp [hf, MonoidHom.range_one]⟩

end MonoidHom
