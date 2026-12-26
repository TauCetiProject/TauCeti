/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Exactness of tensor products of finite comodules

Let `H` be a bialgebra over a commutative ring `R`. Tensoring with a finitely generated
`H`-comodule, on the left or on the right, preserves finite colimits. If `R` is Noetherian and `H`
is flat over `R`, then tensoring with a comodule which is flat over `R`, for example with one which
is projective over `R`, also preserves finite limits, so it is exact. Neither commutativity of `H`
nor an antipode is needed.

The proof compares with the tensor product of `R`-modules along the forgetful functor.

## Main results

* `PreservesFiniteColimits (tensorLeft X)` and `PreservesFiniteColimits (tensorRight X)` for every
  finitely generated comodule `X`.
* `PreservesFiniteLimits (tensorLeft X)` and `PreservesFiniteLimits (tensorRight X)` if `X` is flat
  over `R`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.2.7.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.FGComoduleCat

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  (X : FGComoduleCat.{u, v, u} R H)

/-- Tensoring comodules on the left and then forgetting to modules is forgetting to modules and
then tensoring on the left. -/
private noncomputable def tensorLeftCompForget₂Iso :
    tensorLeft X ⋙ forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R) ≅
      forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R) ⋙
        tensorLeft ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X) :=
  -- Both sides have the same carrier, scalar multiplication and maps, by definition.
  NatIso.ofComponents (fun Y ↦ (LinearEquiv.refl R (TensorProduct R X Y)).toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Tensoring comodules on the right and then forgetting to modules is forgetting to modules and
then tensoring on the right. -/
private noncomputable def tensorRightCompForget₂Iso :
    tensorRight X ⋙ forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R) ≅
      forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R) ⋙
        tensorRight ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X) :=
  -- Both sides have the same carrier, scalar multiplication and maps, by definition.
  NatIso.ofComponents (fun Y ↦ (LinearEquiv.refl R (TensorProduct R Y X)).toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

section Colimits

/-- Tensoring on the left with a finitely generated comodule preserves finite colimits. -/
instance preservesFiniteColimits_tensorLeft : PreservesFiniteColimits (tensorLeft X) :=
  have := preservesFiniteColimits_of_natIso (tensorLeftCompForget₂Iso X).symm
  preservesFiniteColimits_of_reflects_of_preserves (tensorLeft X)
    (forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R))

/-- Tensoring on the right with a finitely generated comodule preserves finite colimits. -/
instance preservesFiniteColimits_tensorRight : PreservesFiniteColimits (tensorRight X) :=
  have := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight
    ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X))
  have := preservesFiniteColimits_of_natIso (tensorRightCompForget₂Iso X).symm
  preservesFiniteColimits_of_reflects_of_preserves (tensorRight X)
    (forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R))

end Colimits

section Limits

variable [IsNoetherianRing R] [Module.Flat R H] [Module.Flat R X]

/-- Tensoring on the left with a finitely generated comodule which is flat over `R` preserves finite
limits. -/
instance preservesFiniteLimits_tensorLeft : PreservesFiniteLimits (tensorLeft X) :=
  -- The module underlying the image of `X` in modules is `X`, by definition.
  have : Module.Flat R ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X) :=
    ‹Module.Flat R X›
  have := preservesFiniteLimits_of_natIso (tensorLeftCompForget₂Iso X).symm
  preservesFiniteLimits_of_reflects_of_preserves (tensorLeft X)
    (forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R))

/-- Tensoring on the right with a finitely generated comodule which is flat over `R` preserves
finite limits. -/
instance preservesFiniteLimits_tensorRight : PreservesFiniteLimits (tensorRight X) :=
  -- The module underlying the image of `X` in modules is `X`, by definition.
  have : Module.Flat R ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X) :=
    ‹Module.Flat R X›
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight
    ((forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R)).obj X))
  have := preservesFiniteLimits_of_natIso (tensorRightCompForget₂Iso X).symm
  preservesFiniteLimits_of_reflects_of_preserves (tensorRight X)
    (forget₂ (FGComoduleCat.{u, v, u} R H) (ModuleCat.{u} R))

end Limits

end TauCeti.FGComoduleCat
