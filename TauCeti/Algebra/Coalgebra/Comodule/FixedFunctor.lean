/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive

/-!
# The invariants functor on comodules

The invariant vectors of comodules over a coalgebra with a distinguished element `1` form an
additive functor to modules over the base ring.
-/

public section

open CategoryTheory

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [One C]

/-- The invariants `M ↦ Mᴴ = {m | ρ m = m ⊗ 1}` of comodules, as a functor to modules. A comodule
morphism acts on invariants by restriction. -/
-- Exposed so that the value on a comodule `M` is, by definition, the module of invariants of `M`.
@[expose, simps obj]
noncomputable def fixedFunctor : ComoduleCat.{u, v, w} R C ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (Comodule.fixedSubcomodule R C M)
  map f := ModuleCat.ofHom (Comodule.Hom.fixedMap f)
  map_id M := ModuleCat.hom_ext (Comodule.Hom.fixedMap_id (R := R) (C := C) (M := M))
  map_comp f g := ModuleCat.hom_ext (Comodule.Hom.fixedMap_comp g f)

/-- The invariants functor acts on morphisms by restriction to invariants. -/
@[simp]
theorem fixedFunctor_map_hom {M N : ComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    ((fixedFunctor R C).map f).hom = Comodule.Hom.fixedMap f :=
  (rfl)

/-- The invariants functor is additive. -/
instance : (fixedFunctor.{u, v, w} R C).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (Comodule.Hom.fixedMap_add f g)

end TauCeti.ComoduleCat
