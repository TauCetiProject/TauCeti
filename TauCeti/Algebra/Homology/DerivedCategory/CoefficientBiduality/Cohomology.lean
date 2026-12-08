/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic
public import TauCeti.Algebra.Module.Injective.Bidual

import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Homology.LinearHomComplex.Biduality

/-!
# Cohomology and bounds of the derived coefficient dual

Over a self-injective commutative ring, the cohomology of the derived coefficient dual
in degree `n` is the linear dual of cohomology in degree `-n`. In particular, duality
reverses cohomological bounds. Over a Noetherian self-injective ring it also preserves
finite generation of cohomology. Thus the coefficient dual preserves bounded complexes
with finite cohomology, even when their cohomology modules are not projective.

`derivedCoefficientDualHomologyEquiv` transports the Kronecker equivalence on a cochain
model to the derived category. The bound equivalences for objects with reflexive cohomology
use the existing derived biduality map; no finite Tor dimension is required.

## References

* SGA 4½, [Dualité], 1.1–1.4, for the coefficient calculation in constructible biduality.
-/

public section

open CategoryTheory Opposite

noncomputable section

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [Module.Injective R R]
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

local notation "C" => ModuleCat R
local notation "D" => DerivedCategory C
local notation "G" => derivedCoefficientDual R
local notation "H" => DerivedCategory.homologyFunctor C

/-- Cohomology of the derived coefficient dual is the dual of cohomology in the
opposite degree. The equivalence is transported from a cochain representative. -/
def derivedCoefficientDualHomologyEquiv (X : D) (n : ℤ) :
    (H n).obj ((G).obj (op X)) ≃ₗ[R] Module.Dual R ((H (-n)).obj X) := by
  let K := (DerivedCategory.Q : CochainComplex C ℤ ⥤ D).objPreimage X
  let e := (DerivedCategory.Q : CochainComplex C ℤ ⥤ D).objObjPreimageIso X
  let eh := (DerivedCategory.quotientCompQhIso C).app K ≪≫ e
  let ed := (G).mapIso eh.op ≪≫ derivedCoefficientDualQhObjIso R K ≪≫
    (DerivedCategory.quotientCompQhIso C).app (CochainComplex.linearDual R K)
  let hd := (H n).mapIso ed ≪≫
    (DerivedCategory.homologyFunctorFactors C n).app (CochainComplex.linearDual R K)
  let hx := (H (-n)).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors C (-n)).app K
  exact hd.toLinearEquiv.trans
    ((CochainComplex.linearDualHomologyEquiv K (-n) n (neg_add_cancel n)).trans
      hx.toLinearEquiv.dualMap)

/-- The derived coefficient dual sends a lower cohomological bound to the opposite
upper bound, without any finiteness assumption on cohomology. -/
theorem isLE_derivedCoefficientDual (X : D) (n : ℤ) [X.IsGE n] :
    ((G).obj (op X)).IsLE (-n) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have := ModuleCat.subsingleton_of_isZero (DerivedCategory.isZero_of_isGE X n (-i) (by omega))
  have := (derivedCoefficientDualHomologyEquiv R X i).toEquiv.subsingleton_congr.mpr
    inferInstance
  exact ModuleCat.isZero_of_subsingleton _

/-- The derived coefficient dual sends an upper cohomological bound to the opposite
lower bound, without any finiteness assumption on cohomology. -/
theorem isGE_derivedCoefficientDual (X : D) (n : ℤ) [X.IsLE n] :
    ((G).obj (op X)).IsGE (-n) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  have := ModuleCat.subsingleton_of_isZero (DerivedCategory.isZero_of_isLE X n (-i) (by omega))
  have := (derivedCoefficientDualHomologyEquiv R X i).toEquiv.subsingleton_congr.mpr
    inferInstance
  exact ModuleCat.isZero_of_subsingleton _

/-- The coefficient dual restricts to a contravariant functor on the bounded derived
category of modules over a self-injective ring. -/
abbrev derivedCoefficientDualBounded :
    (DerivedCategory.Bounded C)ᵒᵖ ⥤ DerivedCategory.Bounded C :=
  DerivedCategory.TStructure.t.bounded.lift
    (DerivedCategory.Bounded.ι.op ⋙ G) fun X ↦ by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.unop.property
      exact ⟨⟨-b, isGE_derivedCoefficientDual R X.unop.obj b⟩,
        ⟨-a, isLE_derivedCoefficientDual R X.unop.obj a⟩⟩

/-- On underlying objects, bounded coefficient duality is the derived coefficient dual. -/
@[simp]
theorem derivedCoefficientDualBounded_obj (X : (DerivedCategory.Bounded C)ᵒᵖ) :
    ((derivedCoefficientDualBounded R).obj X).obj = (G).obj (op X.unop.obj) :=
  (rfl)

/-- On underlying morphisms, bounded coefficient duality is the derived coefficient dual. -/
@[simp]
theorem derivedCoefficientDualBounded_map {X Y : (DerivedCategory.Bounded C)ᵒᵖ}
    (f : X ⟶ Y) :
    ((derivedCoefficientDualBounded R).map f).hom = (G).map f.unop.hom.op :=
  (rfl)

/-- For an object with reflexive cohomology, an upper bound on its coefficient dual is
equivalent to the opposite lower bound on the original object. -/
theorem isLE_derivedCoefficientDual_iff (X : D) (n : ℤ)
    [∀ i : ℤ, Module.IsReflexive R ((H i).obj X)] :
    ((G).obj (op X)).IsLE (-n) ↔ X.IsGE n := by
  constructor
  · intro h
    let : IsIso ((derivedCoefficientBidual R).app X) :=
      (isIso_derivedCoefficientBidual_app_iff R X).2 fun _ ↦ inferInstance
    have : (((G).rightOp ⋙ G).obj X).IsGE n := by
      simpa only [Functor.comp_obj, Functor.rightOp_obj, neg_neg] using
        isGE_derivedCoefficientDual R ((G).obj (op X)) (-n)
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (asIso ((derivedCoefficientBidual R).app X)).symm n
  · intro h
    exact isLE_derivedCoefficientDual R X n

/-- For an object with reflexive cohomology, a lower bound on its coefficient dual is
equivalent to the opposite upper bound on the original object. -/
theorem isGE_derivedCoefficientDual_iff (X : D) (n : ℤ)
    [∀ i : ℤ, Module.IsReflexive R ((H i).obj X)] :
    ((G).obj (op X)).IsGE (-n) ↔ X.IsLE n := by
  constructor
  · intro h
    let : IsIso ((derivedCoefficientBidual R).app X) :=
      (isIso_derivedCoefficientBidual_app_iff R X).2 fun _ ↦ inferInstance
    have : (((G).rightOp ⋙ G).obj X).IsLE n := by
      simpa only [Functor.comp_obj, Functor.rightOp_obj, neg_neg] using
        isLE_derivedCoefficientDual R ((G).obj (op X)) (-n)
    exact DerivedCategory.TStructure.t.isLE_of_iso
      (asIso ((derivedCoefficientBidual R).app X)).symm n
  · intro h
    exact isGE_derivedCoefficientDual R X n

variable [IsNoetherianRing R]

/-- Over a Noetherian self-injective ring, finite generation in degree `-n` implies
finite generation of the derived dual's cohomology in degree `n`. -/
instance finite_homology_derivedCoefficientDual (X : D) (n : ℤ)
    [Module.Finite R ((H (-n)).obj X)] :
    Module.Finite R ((H n).obj ((G).obj (op X))) :=
  Module.Finite.equiv (derivedCoefficientDualHomologyEquiv R X n).symm

end TauCeti
