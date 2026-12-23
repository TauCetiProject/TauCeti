/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.CrossedProduct.Cyclic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant

/-!
# The local invariant of an unramified cyclic algebra

Let `F/K` be an unramified extension of nonarchimedean local fields and `b ∈ Kˣ`. The
crossed product of the cyclic cocycle of `b` at arithmetic Frobenius is, classically, the cyclic
algebra `(F/K, Frob, b)`: it is generated over `F` by an element `u` with `u x = Frob(x) u` and
`u ^ [F:K] = b`. This file computes its local invariant, `v(b)/[F:K]`, which fixes the sign of the
invariant on explicit algebras.

## Main results

* `TauCeti.ClassFieldTheory.invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv`:
  the invariant of the cyclic algebra of `b` at arithmetic Frobenius is `v(b)/[F:K]`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
-/

public section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

attribute [local instance] finite_of_valuativeExtension IsUnramified.isGalois

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [IsUnramified K F]

/-- **The invariant of an unramified cyclic algebra.** Let `F/K` be an unramified extension of
nonarchimedean local fields and `b ∈ Kˣ`. The local invariant of the crossed product of the cyclic
cocycle of `b` at arithmetic Frobenius is `v(b)/[F:K]`, where `v` is the normalized valuation of
`K`. The extension is finite and Galois because it is unramified. -/
theorem invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv (b : Kˣ) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.crossedProductClass
        (TwoCocycle.cyclic (mem_zpowers_frobeniusAlgEquiv K F) b)))) =
      (((normalizedValuation K b).toAdd / Module.finrank K F : ℚ) : AddCircle (1 : ℚ)) := by
  rw [brauerGroupEquivBr_crossedProductClass K F IsSepClosed.lift, invMap_relBrInfl_unramified,
    TwoCocycle.cohomologyClass_cyclic, ← unramifiedClass_eq_cyclicClass,
    unramifiedInv_unramifiedClass]

end TauCeti.ClassFieldTheory
