/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The category of finite-dimensional type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ`. A
`U_k`-module is *type-1* if it has a grading by the weights `X` satisfying the weight laws
(`IsTypeOne`). Such a grading is unique (`SatisfiesWeightLaws.unique`), so being type-1 is a
property of the module, and every `U_k`-linear map between type-1 modules is graded
(`SatisfiesWeightLaws.isHomogeneous`). Hence the category `Rep_q(G)` of finite-dimensional type-1
modules and graded `U_k`-linear maps is the full subcategory `TypeOneModuleCat D k` of the category
of finite-dimensional `U_k`-modules.

Zero modules and finite products of type-1 modules are type-1, so `TypeOneModuleCat D k` has a zero
object and finite products.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.isTypeOne`: the property `IsTypeOne` for objects of the category of
  finite-dimensional `U_k`-modules.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat`: the category `Rep_q(G)`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.grading`: the weight grading of an object.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.eq_grading`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.isHomogeneous_hom`: the weight grading of an
  object is unique, and morphisms are graded.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.nonempty_iso_iff`: two objects are isomorphic
  exactly when they are isomorphic as `U_k`-modules.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

noncomputable section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] (D : CartanDatum ι X Y) (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- The property of a finite-dimensional `U_k`-module of being type-1. -/
abbrev _root_.TauCeti.FiniteHopfModuleCat.isTypeOne :
    ObjectProperty (FiniteHopfModuleCat k (IntegralFormBaseChange D k)) :=
  fun M => IsTypeOne D k M

/-- Being type-1 is invariant under isomorphisms. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_linearEquiv (FiniteHopfModuleCat.isoToLinearEquiv e)

/-- The zero module is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).ContainsZero where
  exists_zero := ⟨FiniteHopfModuleCat.of PUnit, FiniteHopfModuleCat.isZero_of_subsingleton _,
    IsTypeOne.of_subsingleton⟩

/-- The product of two type-1 modules is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN =>
    (hM.prod hN).of_linearEquiv
      (FiniteHopfModuleCat.isoToLinearEquiv (FiniteHopfModuleCat.biprodIsoProd M N)).symm

/-- Finite products of type-1 modules are type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderFiniteProducts :=
  have : HasFiniteProducts (FiniteHopfModuleCat k (IntegralFormBaseChange D k)) :=
    hasFiniteProducts_of_has_binary_and_terminal
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The category `Rep_q(G)` of finite-dimensional type-1 `U_k`-modules: the full subcategory of the
finite-dimensional `U_k`-modules that have a grading satisfying the weight laws. By
`SatisfiesWeightLaws.isHomogeneous` its morphisms are the graded `U_k`-linear maps. -/
abbrev TypeOneModuleCat := (FiniteHopfModuleCat.isTypeOne D k).FullSubcategory

namespace TypeOneModuleCat

/-- The category `Rep_q(G)` has finite products. -/
instance : HasFiniteProducts (TypeOneModuleCat D k) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- The spaces of morphisms in `Rep_q(G)` are finite-dimensional. -/
instance (M N : TypeOneModuleCat D k) : Module.Finite k (M ⟶ N) :=
  FiniteDimensional.of_injective ((FiniteHopfModuleCat.isTypeOne D k).ι.mapLinearMap k)
    (Functor.map_injective (FiniteHopfModuleCat.isTypeOne D k).ι)

variable {D k}

/-- The weight grading of an object of `Rep_q(G)`. -/
def grading (M : TypeOneModuleCat D k) : InternalGrading k M.obj X :=
  (isTypeOne_iff.1 M.property).choose

/-- The weight grading satisfies the weight laws. -/
theorem satisfiesWeightLaws_grading (M : TypeOneModuleCat D k) :
    SatisfiesWeightLaws D M.obj M.grading.piece :=
  (isTypeOne_iff.1 M.property).choose_spec

/-- Any grading satisfying the weight laws is the weight grading. -/
theorem eq_grading (M : TypeOneModuleCat D k) {G : InternalGrading k M.obj X}
    (hG : SatisfiesWeightLaws D M.obj G.piece) : G = M.grading :=
  hG.unique M.satisfiesWeightLaws_grading

/-- Morphisms of `Rep_q(G)` are graded. -/
theorem isHomogeneous_hom {M N : TypeOneModuleCat D k} (f : M ⟶ N) :
    LinearMap.IsHomogeneous (f.hom.hom.hom.restrictScalars k) M.grading.piece N.grading.piece 0 :=
  M.satisfiesWeightLaws_grading.isHomogeneous N.satisfiesWeightLaws_grading _

/-- Two objects of `Rep_q(G)` are isomorphic exactly when they are isomorphic as `U_k`-modules. -/
theorem nonempty_iso_iff (M N : TypeOneModuleCat D k) :
    Nonempty (M ≅ N) ↔ Nonempty (M.obj ≃ₗ[IntegralFormBaseChange D k] N.obj) :=
  (FiniteHopfModuleCat.isTypeOne D k).fullyFaithfulι.nonempty_iso_obj_iff.symm.trans
    (FiniteHopfModuleCat.nonempty_iso_iff _ _)

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
