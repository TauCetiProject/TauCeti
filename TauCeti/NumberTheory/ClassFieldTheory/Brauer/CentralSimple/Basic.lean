/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import TauCeti.Algebra.CrossedProduct.Comap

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

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr_crossedProductClass`: the Brauer class of a cocycle
  of a finite Galois extension `L/K` goes to the inflation of its class in `H²(Gal(L/K), Lˣ)`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.4.
* J.-P. Serre, *Local Fields*, Chapter X, §5.
-/

public section

noncomputable section

open TauCeti.ContCohomology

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

section CrossedProduct

variable (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L] (σ : L →ₐ[K] SeparableClosure K)

/-- **The Brauer class of a crossed product is an inflated class.** For a cocycle `c` of a finite
Galois extension `L/K` and an embedding `σ` of `L` in the separable closure, `brauerGroupEquivBr`
sends the class of the crossed product of `c` to the inflation along `σ` of the class of `c` in
`H²(Gal(L/K), Lˣ)`. -/
theorem brauerGroupEquivBr_crossedProductClass (c : TwoCocycle K L) :
    brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.crossedProductClass c)) =
      relBrInfl K L σ c.cohomologyClass := by
  have : FiniteDimensional K σ.fieldRange := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois K σ.fieldRange := IsGalois.of_algEquiv σ.equivFieldRange
  have hf (g : σ.fieldRange ≃ₐ[K] σ.fieldRange) (x : L) :
      σ.equivFieldRange.toAlgHom (σ.equivFieldRange.autCongr.symm.toMonoidHom g x) =
        g (σ.equivFieldRange.toAlgHom x) := by
    simp [AlgEquiv.autCongr_apply]
  have hres (g : AbsoluteGaloisGroup K) :
      σ.equivFieldRange.autCongr.symm.toMonoidHom (AlgEquiv.restrictNormalHom σ.fieldRange g) =
        σ.restrictNormalHom g := by
    ext x
    refine σ.injective ?_
    have h := congrArg Subtype.val (hf (AlgEquiv.restrictNormalHom σ.fieldRange g) x)
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
      AlgHom.equivFieldRange_apply_coe, AlgHom.equivFieldRange_apply_coe] at h
    exact h.trans (σ.restrictNormalHom_commutes g x).symm
  -- Read `c` on the image of `L` in the separable closure, and compare the inflated cocycles.
  rw [← BrauerGroup.crossedProductClass_comap σ.equivFieldRange.autCongr.symm.toMonoidHom
      σ.equivFieldRange.toAlgHom hf c,
    brauerGroupEquivBr_apply, brauerExplicitH2Equiv_crossedProductClass, TwoCocycle.inflateH2_def,
    TwoCocycle.cohomologyClass_def, relBrInfl_H2π]
  refine congrArg (unitsRepH2Equiv K) (congrArg (H2pi _ _) (Subtype.ext (funext ?_)))
  rintro ⟨g, h⟩
  rw [TwoCocycle.coe_inflateZ2, relBrCocycle_apply, embeddedUnitsEquivInvariants_apply]
  refine Additive.toMul.injective ?_
  rw [toMul_coe_embeddedUnitsInvariants, toMul_ofMul, TwoCocycle.inflate_toFun,
    TwoCocycle.comap_toFun, hres, hres,
    TwoCocycle.coe_toCocycles₂]
  -- Both sides are now the image of the same value of `c`. The carrier of the coefficient
  -- representation is `Additive Lˣ` only up to unfolding `Rep.ofMulDistribMulAction`, so
  -- `toMul_ofMul` does not fire on the right.
  exact Units.ext (σ.equivFieldRange_apply_coe _)

end CrossedProduct

end TauCeti.ClassFieldTheory
