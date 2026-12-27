/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Central elements of a localized algebra

Let `A` be an algebra, not necessarily commutative, over a commutative semiring `R`, and let `S` be
a submonoid of `R`. A fraction `a / s` in the localization of `A` at `S` is central if `a` is
central in `A`.

## Main statements

* `LocalizedModule.mk_mem_center`: a fraction with central numerator is central.
-/

public section

namespace LocalizedModule

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {S : Submonoid R}

/-- In the localization of an algebra `A` at a submonoid of the scalars, a fraction whose numerator
is central in `A` is central. -/
theorem mk_mem_center {a : A} (ha : a ∈ Set.center A) (s : S) :
    mk a s ∈ Set.center (LocalizedModule S A) := by
  refine Semigroup.mem_center_iff.mpr fun x => ?_
  induction x using induction_on with
  | _ b t => rw [mk_mul_mk, mk_mul_mk, Semigroup.mem_center_iff.mp ha b, mul_comm t s]

end LocalizedModule
