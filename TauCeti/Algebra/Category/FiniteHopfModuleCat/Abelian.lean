/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Exact
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Subobject.FullSubcategory

/-!
# The abelian category of finite-dimensional algebra modules

Let `H` be an algebra over a field `k`. Submodules, quotients and finite products of
finite-dimensional `H`-modules are finite-dimensional, so `FiniteHopfModuleCat k H` is an abelian
category and its inclusion into all `H`-modules is exact. No finiteness of `H` is needed; in
particular, finitely generated `H`-modules need not form an abelian category.

## Main results

* `TauCeti.FiniteHopfModuleCat.instAbelian`: `FiniteHopfModuleCat k H` is abelian.
* `TauCeti.FiniteHopfModuleCat.mono_iff_injective`,
  `TauCeti.FiniteHopfModuleCat.epi_iff_surjective`: monomorphisms are the injective maps and
  epimorphisms are the surjective maps.
* `TauCeti.FiniteHopfModuleCat.simple_iff_isSimpleModule`: the simple objects are the simple
  `H`-modules.
* `TauCeti.FiniteHopfModuleCat.exactStructure_conflation_iff_shortExact`: the conflations of
  `exactStructure k H` are the short exact sequences of the abelian category.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FiniteHopfModuleCat

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Algebra k H]

/-- A submodule of a finite-dimensional module is finite-dimensional. -/
instance : (HopfModuleCat.isFinite k H).IsClosedUnderSubobjects :=
  inferInstanceAs (((ModuleCat.isFG k).inverseImage
    (HopfModuleCat.forgetToModule k H)).IsClosedUnderSubobjects)

/-- A quotient of a finite-dimensional module is finite-dimensional. -/
instance : (HopfModuleCat.isFinite k H).IsClosedUnderQuotients :=
  inferInstanceAs (((ModuleCat.isFG k).inverseImage
    (HopfModuleCat.forgetToModule k H)).IsClosedUnderQuotients)

/-- A finite product of finite-dimensional modules is finite-dimensional. -/
instance : (HopfModuleCat.isFinite k H).IsClosedUnderFiniteProducts :=
  inferInstanceAs (((ModuleCat.isFG k).inverseImage
    (HopfModuleCat.forgetToModule k H)).IsClosedUnderFiniteProducts)

/-- Finite-dimensional modules over an algebra form an abelian category. -/
instance instAbelian : Abelian (FiniteHopfModuleCat k H) :=
  inferInstanceAs (Abelian (HopfModuleCat.isFinite k H).FullSubcategory)

/-- Finite limits of finite-dimensional modules are computed in all modules. -/
instance : PreservesFiniteLimits (toHopfModuleCat k H) :=
  inferInstanceAs (PreservesFiniteLimits (HopfModuleCat.isFinite k H).ι)

/-- Finite colimits of finite-dimensional modules are computed in all modules. -/
instance : PreservesFiniteColimits (toHopfModuleCat k H) :=
  inferInstanceAs (PreservesFiniteColimits (HopfModuleCat.isFinite k H).ι)

variable {k H}

/-- A morphism of finite-dimensional modules is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    Mono f ↔ Function.Injective f.hom.hom :=
  ((toHopfModuleCat k H).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)

/-- A morphism of finite-dimensional modules is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.hom.hom :=
  ((toHopfModuleCat k H).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)

/-- An object of `FiniteHopfModuleCat k H` is simple exactly when it is a simple `H`-module. -/
theorem simple_iff_isSimpleModule (M : FiniteHopfModuleCat k H) :
    Simple M ↔ IsSimpleModule H M :=
  (ObjectProperty.simple_obj_iff (P := HopfModuleCat.isFinite k H) M).symm.trans
    (simple_iff_isSimpleModule' _)

variable (k H) in
/-- The conflations of `exactStructure k H` are the short exact sequences of the abelian category
of finite-dimensional modules. -/
theorem exactStructure_conflation_iff_shortExact (S : ShortComplex (FiniteHopfModuleCat k H)) :
    (exactStructure k H).Conflation S ↔ S.ShortExact :=
  (exactStructure_conflation_iff k H S).trans
    (CategoryTheory.ShortExact.shortExact_map_iff (toHopfModuleCat k H))

end TauCeti.FiniteHopfModuleCat
