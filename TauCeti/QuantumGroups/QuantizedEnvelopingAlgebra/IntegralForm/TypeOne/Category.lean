/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded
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

Submodules and quotients of type-1 modules are type-1, because every `U_k`-submodule of a type-1
module is homogeneous (`SatisfiesWeightLaws.isHomogeneous_submodule`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne`: a `U_k`-module is type-1.
* `TauCeti.FiniteHopfModuleCat.isTypeOne`: the same property for objects of the category of
  finite-dimensional `U_k`-modules.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat`: the category `Rep_q(G)`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.grading`: the weight grading of an object.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.quotient`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.prod`: submodules, quotients and products of type-1
  modules are type-1.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.eq_grading`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.isHomogeneous_hom`: the weight grading of an
  object is unique, and morphisms are graded.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section IsTypeOne

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  (D : CartanDatum ι X Y) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- A `U_k`-module is type-1 if it has a grading by `X` satisfying the weight laws. -/
def IsTypeOne (M : Type*) [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
    [IsScalarTower k (IntegralFormBaseChange D k) M] : Prop :=
  ∃ G : InternalGrading k M X, SatisfiesWeightLaws D M G.piece

variable {D k} {L M N : Type*} [AddCommGroup L] [Module k L] [Module (IntegralFormBaseChange D k) L]
  [IsScalarTower k (IntegralFormBaseChange D k) L]
  [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N]

/-- A module is type-1 exactly when it has a grading satisfying the weight laws. -/
theorem isTypeOne_iff :
    IsTypeOne D k M ↔ ∃ G : InternalGrading k M X, SatisfiesWeightLaws D M G.piece :=
  Iff.rfl

/-- A module with a grading satisfying the weight laws is type-1. -/
theorem SatisfiesWeightLaws.isTypeOne {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) : IsTypeOne D k M :=
  ⟨G, h⟩

/-- Being type-1 is invariant under `U_k`-linear equivalences. -/
theorem IsTypeOne.of_linearEquiv (h : IsTypeOne D k M)
    (e : M ≃ₗ[IntegralFormBaseChange D k] N) : IsTypeOne D k N := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G.map (e.restrictScalars k), ?_⟩
  rw [funext (InternalGrading.map_piece G (e.restrictScalars k))]
  exact hG.map e.toLinearMap

/-- A zero module is type-1. -/
theorem IsTypeOne.of_subsingleton [Subsingleton M] : IsTypeOne D k M := by
  have hG : DirectSum.IsInternal fun _ : X => (⊥ : Submodule k M) :=
    ⟨Function.injective_of_subsingleton _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
  refine ⟨⟨_, hG⟩, ?_⟩
  constructor
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => (Submodule.mem_bot k).mpr (Subsingleton.elim _ _)
  · exact fun _ _ _ => (Submodule.mem_bot k).mpr (Subsingleton.elim _ _)

/-- A `U_k`-submodule of a type-1 module is type-1. -/
theorem IsTypeOne.submodule (h : IsTypeOne D k M)
    (N : Submodule (IntegralFormBaseChange D k) M) : IsTypeOne D k N := by
  obtain ⟨G, hG⟩ := h
  exact ⟨_, hG.submodule N (hG.isHomogeneous_submodule N)⟩

/-- A quotient of a type-1 module by a `U_k`-submodule is type-1. -/
theorem IsTypeOne.quotient (h : IsTypeOne D k M)
    (N : Submodule (IntegralFormBaseChange D k) M) : IsTypeOne D k (M ⧸ N) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨_, hG.quotient N (hG.isHomogeneous_submodule N)⟩

/-- A module with an injective `U_k`-linear map to a type-1 module is type-1. -/
theorem IsTypeOne.of_injective (h : IsTypeOne D k M)
    (g : L →ₗ[IntegralFormBaseChange D k] M) (hg : Function.Injective g) :
    IsTypeOne D k L :=
  (h.submodule (LinearMap.range g)).of_linearEquiv (LinearEquiv.ofInjective g hg).symm

/-- A module with a surjective `U_k`-linear map from a type-1 module is type-1. -/
theorem IsTypeOne.of_surjective (h : IsTypeOne D k M)
    (g : M →ₗ[IntegralFormBaseChange D k] N) (hg : Function.Surjective g) :
    IsTypeOne D k N :=
  (h.quotient (LinearMap.ker g)).of_linearEquiv (g.quotKerEquivOfSurjective hg)

/-- The product of two type-1 modules is type-1. -/
theorem IsTypeOne.prod (hM : IsTypeOne D k M) (hN : IsTypeOne D k N) :
    IsTypeOne D k (M × N) := by
  obtain ⟨G, hG⟩ := hM
  obtain ⟨H, hH⟩ := hN
  exact ⟨_, hG.prod hH⟩

end IsTypeOne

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

/-- The spaces of morphisms in `Rep_q(G)` are finite-dimensional. -/
instance (M N : TypeOneModuleCat D k) : Module.Finite k (M ⟶ N) :=
  FiniteDimensional.of_injective ((FiniteHopfModuleCat.isTypeOne D k).ι.mapLinearMap k)
    (Functor.map_injective (FiniteHopfModuleCat.isTypeOne D k).ι)

variable {D k}

/-- The weight grading of an object of `Rep_q(G)`. -/
def grading (M : TypeOneModuleCat D k) : InternalGrading k M.obj X :=
  M.property.choose

/-- The weight grading satisfies the weight laws. -/
theorem satisfiesWeightLaws_grading (M : TypeOneModuleCat D k) :
    SatisfiesWeightLaws D M.obj M.grading.piece :=
  M.property.choose_spec

/-- Any grading satisfying the weight laws is the weight grading. -/
theorem eq_grading (M : TypeOneModuleCat D k) {G : InternalGrading k M.obj X}
    (hG : SatisfiesWeightLaws D M.obj G.piece) : G = M.grading :=
  hG.unique M.satisfiesWeightLaws_grading

/-- Morphisms of `Rep_q(G)` are graded. -/
theorem isHomogeneous_hom {M N : TypeOneModuleCat D k} (f : M ⟶ N) :
    LinearMap.IsHomogeneous (f.hom.hom.hom.restrictScalars k) M.grading.piece N.grading.piece 0 :=
  M.satisfiesWeightLaws_grading.isHomogeneous N.satisfiesWeightLaws_grading _

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
