/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

/-!
# The functor of comodule invariants

The fixed submodule of a right comodule is functorial in comodule morphisms.
`TauCeti.ComoduleCat.fixedFunctor` bundles this construction as an additive functor to
`R`-modules; its action on vectors is restriction of the original comodule morphism.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

/-- The invariants `M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` of right `H`-comodules, as a functor to
`R`-modules. A comodule morphism acts by restriction. -/
-- Exposed so that its value on a comodule unfolds to the module of invariants in the statements of
-- downstream files.
@[expose, simps obj]
noncomputable def fixedFunctor : ComoduleCat.{u, v, w} R H ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (Comodule.fixedSubcomodule R H M)
  map f := ModuleCat.ofHom (Comodule.Hom.fixedMap f)
  map_id _ := ModuleCat.hom_ext (Comodule.Hom.fixedMap_id)
  map_comp f g := ModuleCat.hom_ext (Comodule.Hom.fixedMap_comp g f)

/-- On invariant vectors, the functor of invariants acts by the original morphism. -/
@[simp]
theorem coe_fixedFunctor_map_hom_apply {M N : ComoduleCat.{u, v, w} R H} (f : M ⟶ N)
    (m : (fixedFunctor R H).obj M) :
    Subtype.val (((fixedFunctor R H).map f).hom m) = f (Subtype.val m) :=
  -- `(fixedFunctor R H).map f` is `ModuleCat.ofHom f.fixedMap` by definition.
  Comodule.Hom.fixedMap_apply f m

/-- The functor of invariants is additive. -/
instance : (fixedFunctor.{u, v, w} R H).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (by
    rw [coe_fixedFunctor_map_hom_apply, ModuleCat.hom_add, LinearMap.add_apply]
    -- Addition of invariant vectors is addition in the comodule.
    exact (ComoduleCat.add_apply R H f g x.val).trans (congrArg₂ (· + ·)
      (coe_fixedFunctor_map_hom_apply R H f x).symm (coe_fixedFunctor_map_hom_apply R H g x).symm)))

end TauCeti.ComoduleCat
