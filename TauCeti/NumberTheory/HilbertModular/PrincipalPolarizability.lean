/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
public import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Principal polarizability of Hilbert modular components

Using `NarrowClassGroup.mk` and the trace dual `FractionalIdeal.dualEquiv` of the unit ideal,
`IsPrincipallyPolarizable` singles out the narrow class of the inverse different.
This condition is invariant under multiplication by a totally positive principal ideal
(Assaf et al., §2.2).
-/

public section

open NumberField FractionalIdeal TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.HilbertModular

variable {K : Type*} [Field K] [NumberField K]

/-- An invertible fractional ideal `b` labels a principally polarizable component if its
`NarrowClassGroup.mk` class is that of the inverse different, the trace dual of the unit ideal. -/
def IsPrincipallyPolarizable (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Prop :=
  NarrowClassGroup.mk b = NarrowClassGroup.mk (dualEquiv ℤ ℚ 1)

/-- The narrow-class criterion for `IsPrincipallyPolarizable`: the class of `b` must be the class
of the inverse different. -/
@[simp] theorem isPrincipallyPolarizable_iff_narrowClass_eq_inverseDifferent
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsPrincipallyPolarizable b ↔
      NarrowClassGroup.mk b = NarrowClassGroup.mk (dualEquiv ℤ ℚ 1) :=
  Iff.rfl

/-- Multiplication by the principal fractional ideal of `x` preserves
`IsPrincipallyPolarizable` if `narrowRayClassPrincipal x` is trivial. -/
theorem isPrincipallyPolarizable_mul_iff_of_narrowRayClassPrincipal_eq_one
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : Kˣ} (hx : narrowRayClassPrincipal x = 1) :
    IsPrincipallyPolarizable (b * toPrincipalIdeal (𝓞 K) K x) ↔
      IsPrincipallyPolarizable b := by
  have hclass : NarrowClassGroup.mk (toPrincipalIdeal (𝓞 K) K x) = 1 := by
    rw [← NarrowClassGroup.mkPrincipal_apply]
    exact narrowClassGroup_mkPrincipal_eq_one_of_narrowRayClassPrincipal_eq_one hx
  simp only [isPrincipallyPolarizable_iff_narrowClass_eq_inverseDifferent, map_mul, hclass, mul_one]

/-- Multiplication by the principal fractional ideal of a totally positive `x` preserves
`IsPrincipallyPolarizable`. -/
theorem isPrincipallyPolarizable_mul_iff_of_isTotallyPositive
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : Kˣ} (hx : IsTotallyPositive (x : K)) :
    IsPrincipallyPolarizable (b * toPrincipalIdeal (𝓞 K) K x) ↔
      IsPrincipallyPolarizable b :=
  isPrincipallyPolarizable_mul_iff_of_narrowRayClassPrincipal_eq_one b
    (narrowRayClassPrincipal_eq_one_of_isTotallyPositive hx)

end TauCeti.HilbertModular
