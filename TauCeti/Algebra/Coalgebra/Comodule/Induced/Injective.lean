/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Mono
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Induction preserves injective comodules
-/

public section

open CategoryTheory TauCeti TauCeti.ComoduleCat

universe u v w y

namespace CoalgHom

/-- Induction preserves injectives by adjunction to corestriction. -/
theorem injective_inducedFunctor_obj {R : Type u} [CommRing R]
    {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
    {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) (V : ComoduleCat.{u, w, max v y} R D) [Injective V] :
    Injective ((inducedFunctor f).obj V) :=
  Injective.injective_of_adjoint (inducedAdjunction f) V

end CoalgHom
