/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Elements of the Grothendieck group

Two basic facts about the Grothendieck group `M^gp` of a commutative monoid `M`: the lift of a
monoid homomorphism `f : M →* G` to `M^gp` restricts to `f` on `M`, and every element `x` of
`M^gp` is a fraction of elements of `M`, in the form `x * b = a`.

## Main statements

* `Algebra.GrothendieckGroup.lift_of`: `lift f (of m) = f m`.
* `Algebra.GrothendieckGroup.exists_mul_of_eq_of`: every `x` satisfies `x * of b = of a` for
  some `a b : M`.
-/

public section

namespace Algebra.GrothendieckGroup

variable {M G : Type*} [CommMonoid M] [CommGroup G]

/-- The lift of `f : M →* G` to the Grothendieck group restricts to `f` on `M`. Not `@[simp]`:
`simp` rewrites `of m` to `Localization.monoidOf ⊤ m` first. -/
@[to_additive
/-- The lift of `f : M →+ G` to the Grothendieck group restricts to `f` on `M`. -/]
theorem lift_of (f : M →* G) (m : M) : lift f (of m) = f m :=
  DFunLike.congr_fun (lift.symm_apply_apply f) m

/-- Every element `x` of the Grothendieck group is a fraction `a / b` of elements of `M`, in the
form `x * b = a`. This uses that `of` is the localization map `(Localization.monoidOf ⊤)` at the
top submonoid, whose `sec` picks such a representation. -/
@[to_additive
/-- Every element `x` of the Grothendieck group is a difference `a - b` of elements of `M`, in
the form `x + b = a`. -/]
theorem exists_mul_of_eq_of (x : GrothendieckGroup M) : ∃ a b : M, x * of b = of a :=
  ⟨_, _, (Localization.monoidOf ⊤).sec_spec x⟩

end Algebra.GrothendieckGroup
