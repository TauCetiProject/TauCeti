/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cyclic.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.Algebra.AddCircle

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
* `invMap_brauerGroupEquivBr_crossedProductClass_cyclic_unramifiedExtension`: for the unramified
  extension of degree `f` inside a separably closed field the invariant is `v(b)/f`.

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
@[simp]
theorem invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv (b : Kˣ) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.crossedProductClass
        (TwoCocycle.cyclic (mem_zpowers_frobeniusAlgEquiv K F) b)))) =
      (((normalizedValuation K b).toAdd / Module.finrank K F : ℚ) : AddCircle (1 : ℚ)) := by
  rw [brauerGroupEquivBr_crossedProductClass K F IsSepClosed.lift, invMap_relBrInfl_unramified,
    TwoCocycle.cohomologyClass_cyclic, ← unramifiedClass_eq_cyclicClass,
    unramifiedInv_unramifiedClass]

/-- **The invariant of the cyclic algebra of the unramified extension of degree `f`.** Let `K_f` be
the unramified extension of `K` of degree `f` in a separably closed extension `Ω` of `K`, and
`b ∈ Kˣ`. The local invariant of the cyclic algebra of `b` at the arithmetic Frobenius of `K_f` is
`v(b)/f`. No structure of local field on `K_f` is chosen. For `f = 0` the field `K_f` is `K`, and
both sides are zero. -/
@[simp]
theorem invMap_brauerGroupEquivBr_crossedProductClass_cyclic_unramifiedExtension (Ω : Type)
    [Field Ω] [Algebra K Ω] [IsSepClosed Ω] (f : ℕ) (b : Kˣ) :
    invMap K (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.crossedProductClass
        (TwoCocycle.cyclic (mem_zpowers_unramifiedExtensionFrobenius K Ω f) b)))) =
      (((normalizedValuation K b).toAdd / f : ℚ) : AddCircle (1 : ℚ)) := by
  let F := unramifiedExtension K Ω f
  let := finiteIntermediateFieldValuativeRel K Ω F
  let := finiteIntermediateFieldTopology K Ω F
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω F
  have := finiteIntermediateField_valuativeExtension K Ω F
  have : IsUnramified K F := isUnramified_unramifiedExtension
  have h := invMap_brauerGroupEquivBr_crossedProductClass_cyclic_frobeniusAlgEquiv K F b
  simp only [unramifiedExtensionFrobenius_eq_frobeniusAlgEquiv, h]
  rcases eq_or_ne f 0 with rfl | hf
  · have h1 : Module.finrank K F = 1 :=
      IntermediateField.finrank_eq_one_iff.2 (unramifiedExtension_zero K Ω)
    rw [h1, Nat.cast_one, div_one, Nat.cast_zero, div_zero, AddCircle.coe_zero,
      AddCircle.coe_eq_zero_iff_den_eq_one, Rat.den_intCast]
  · rw [finrank_unramifiedExtension hf]

end TauCeti.ClassFieldTheory
