/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import Mathlib.RingTheory.ZMod
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Bockstein

/-!
# Integral classes with the same reduction modulo `m`

For `m ≠ 0`, two integral cohomology classes of a space have the same reduction modulo `m` exactly
when they differ by `m` times an integral class
(`TopCat.singularCohomologyRingCoefficientMap_intCast_eq_iff`). This is exactness of the Bockstein
sequence `Hⁿ(X; ℤ) → Hⁿ(X; ℤ) → Hⁿ(X; ℤ/m)` at its middle term, for the classes with values in
`ULift ℤ` in which Chern and Euler classes are written.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.E.
-/

public section

open CategoryTheory

namespace TopCat

variable {X : TopCat.{0}} {n : ℕ}

/-- **Integral classes with the same reduction modulo `m`** are those which differ by `m` times an
integral class. -/
theorem singularCohomologyRingCoefficientMap_intCast_eq_iff {m : ℕ} [NeZero m]
    {a b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n} :
    X.singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod m)) n
        (X.uliftIntegralCohomologyEquiv n a) =
      X.singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod m)) n
        (X.uliftIntegralCohomologyEquiv n b) ↔
    ∃ d, a = b + m • d := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub,
    X.singularCohomologyRingCoefficientMap_eq_zero_iff (Int.castRingHom (ZMod m))
      ZMod.intCast_surjective (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m)))
      (ZMod.ker_intCastRingHom m)]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨(X.uliftIntegralCohomologyEquiv n).symm d, ?_⟩, ?_⟩
  · rw [← sub_eq_iff_eq_add']
    apply (X.uliftIntegralCohomologyEquiv n).injective
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact hd.trans (Nat.cast_smul_eq_nsmul ℤ m d)
  · rintro ⟨d, rfl⟩
    refine ⟨X.uliftIntegralCohomologyEquiv n d, ?_⟩
    rw [add_sub_cancel_left, map_nsmul]
    exact (Nat.cast_smul_eq_nsmul ℤ m _).symm

end TopCat
