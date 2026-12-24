/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Abelian
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Category
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# The category of finite-dimensional type-1 modules is abelian

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ`. Every
`U_k`-submodule of a type-1 module is graded by the weight spaces, so submodules and quotients of
type-1 modules are type-1. Hence the full subcategory `TypeOneModuleCat D k` of the category of
finite-dimensional `U_k`-modules is closed under subobjects and quotients. It is an abelian
category, and its inclusion is exact: kernels, cokernels and finite direct sums of type-1 modules
are computed in the category of finite-dimensional `U_k`-modules.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.instAbelian`: the category `Rep_q(G)` is
  abelian.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.mono_iff_injective`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.epi_iff_surjective`: in `Rep_q(G)`, the
  monomorphisms are the injective maps and the epimorphisms are the surjective maps.
-/

public section

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] (D : CartanDatum ι X Y) (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- A subobject of a type-1 module is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderSubobjects where
  prop_of_mono f _ hN :=
    hN.of_injective f.hom.hom ((FiniteHopfModuleCat.mono_iff_injective f).mp inferInstance)

/-- A quotient of a type-1 module is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).IsClosedUnderQuotients where
  prop_of_epi f _ hM :=
    hM.of_surjective f.hom.hom ((FiniteHopfModuleCat.epi_iff_surjective f).mp inferInstance)

namespace TypeOneModuleCat

/-- The category `Rep_q(G)` of finite-dimensional type-1 modules is abelian. -/
noncomputable instance instAbelian : Abelian (TypeOneModuleCat D k) := inferInstance

/-- Finite limits of type-1 modules are computed in all finite-dimensional `U_k`-modules. -/
instance : PreservesFiniteLimits (FiniteHopfModuleCat.isTypeOne D k).ι := inferInstance

/-- Finite colimits of type-1 modules are computed in all finite-dimensional `U_k`-modules. -/
instance : PreservesFiniteColimits (FiniteHopfModuleCat.isTypeOne D k).ι := inferInstance

variable {D k} {M N : TypeOneModuleCat D k}

/-- A morphism of `Rep_q(G)` is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ Function.Injective f.hom.hom.hom :=
  ((FiniteHopfModuleCat.isTypeOne D k).ι.mono_map_iff_mono f).symm.trans
    (FiniteHopfModuleCat.mono_iff_injective _)

/-- A morphism of `Rep_q(G)` is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective (f : M ⟶ N) : Epi f ↔ Function.Surjective f.hom.hom.hom :=
  ((FiniteHopfModuleCat.isTypeOne D k).ι.epi_map_iff_epi f).symm.trans
    (FiniteHopfModuleCat.epi_iff_surjective _)

end TypeOneModuleCat

end QuantizedEnvelopingAlgebra

end TauCeti
