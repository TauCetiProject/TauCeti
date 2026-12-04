/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-!
# The cohomological Brauer group is the Brauer group of central simple algebras

Class field theory works with the cohomological Brauer group
`TauCeti.ClassFieldTheory.Br F = H²(G_F, (Fˢ)ˣ)`, on the coefficient object `unitsRep F` over
`Field.absoluteGaloisGroup F`. The crossed-product comparison
`TauCeti.brauerExplicitH2Equiv F` identifies Mathlib's `BrauerGroup F` of central simple algebras
with the explicit continuous `H²` of the separable-closure model `AbsoluteGaloisGroup F` with
coefficients `UnitsCoeff F`. Following it with `TauCeti.ClassFieldTheory.unitsRepH2Equiv F`, which
changes the model of the Galois group and of the coefficients, gives

```text
brauerGroupEquivBr F : Additive (BrauerGroup F) ≃+ Br F.
```

This is the bridge along which the local invariant `TauCeti.ClassFieldTheory.invMap` and the other
invariants of class field theory evaluate Brauer classes of central simple algebras, such as the
classes of quaternion algebras.

## Main definitions

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr F`: the identification
  `Additive (BrauerGroup F) ≃+ Br F`.

## Main results

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr_crossedProductClass`: the class of the crossed
  product of a cocycle of a finite Galois extension inside `Fˢ` goes to the inflation
  `TauCeti.ClassFieldTheory.relBrInfl` of the class of the cocycle.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.4.
* J.-P. Serre, *Local Fields*, Chapter X, §5.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

universe u

variable (F : Type u) [Field F]

/-- **The Brauer group of central simple algebras is the cohomological Brauer group.** The
crossed-product comparison `TauCeti.brauerExplicitH2Equiv F` into the explicit model of
`H²(G_F, (Fˢ)ˣ)`, transported to the carrier `Br F` of class field theory. Multiplication of
Brauer classes goes to addition of cohomology classes. -/
def brauerGroupEquivBr : Additive (BrauerGroup.{u, u} F) ≃+ Br F :=
  (brauerExplicitH2Equiv F).trans (unitsRepH2Equiv F)

/-- `brauerGroupEquivBr` is the crossed-product comparison followed by the change of model to
`Br F`. -/
theorem brauerGroupEquivBr_apply (x : Additive (BrauerGroup.{u, u} F)) :
    brauerGroupEquivBr F x = unitsRepH2Equiv F (brauerExplicitH2Equiv F x) :=
  (rfl)

/-- **A crossed product goes to the inflation of the class of its cocycle.** For a finite Galois
extension `L ⊆ Kˢ` and a `2`-cocycle `z` of `Gal(L/K)` with values in `Lˣ`, `brauerGroupEquivBr`
sends the Brauer class of the crossed product of `z` to the inflation `relBrInfl` of the class of
`z` in `H²(Gal(L/K), Lˣ)`. -/
theorem brauerGroupEquivBr_crossedProductClass {K : Type} [Field K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] [IsGalois K L]
    (z : TwoCocycle K L) :
    brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.crossedProductClass z)) =
      relBrInfl K L L.val z.cohomologyClass := by
  rw [brauerGroupEquivBr_apply, brauerExplicitH2Equiv_crossedProductClass,
    TwoCocycle.cohomologyClass_def, relBrInfl_H2π, TwoCocycle.inflateH2_def,
    QuotientAddGroup.mk'_apply]
  refine congrArg _ (congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_)))
  -- both cocycles take the value of `z` at the restrictions of `g` and `h`, read in `Kˢ`
  rw [relBrCocycle_apply, TwoCocycle.coe_inflateZ2]
  refine Additive.toMul.injective ?_
  simp only [toMul_ofMul, TwoCocycle.inflate_toFun, embeddedUnitsEquivInvariants_apply,
    toMul_coe_embeddedUnitsInvariants, TwoCocycle.coe_toCocycles₂,
    IntermediateField.restrictNormalHom_val]
  -- `Rep.toAdditive` is the identity of `Additive Lˣ`
  rfl

end TauCeti.ClassFieldTheory
