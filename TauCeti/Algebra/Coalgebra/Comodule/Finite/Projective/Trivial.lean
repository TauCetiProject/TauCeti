/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

/-!
# Finite projective comodules over the base ring

The coordinate ring of the trivial group over `R` is `R`. Each linear map between comodules over `R`
is a morphism of comodules (`TauCeti.FGComoduleCat.ofLinearMap`).
-/

public section

open CategoryTheory

universe u w

namespace TauCeti.FGComoduleCat

variable {R : Type u} [CommSemiring R] {V W : (isProjective.{u, u, w} R R).FullSubcategory}

/-- A linear map between finite projective comodules over the base ring, as a morphism. -/
noncomputable def ofLinearMap (a : V.obj →ₗ[R] W.obj) : V ⟶ W :=
  ObjectProperty.homMk <| FGComoduleCat.ofHom <|
    Comodule.Hom.ofFixed (Comodule.fixedSubcomodule_self_eq_top R _) a fun _ ↦
      Comodule.mem_fixedSubcomodule.mpr <|
        Comodule.fixedSubcomodule_eq_top_iff.mp (Comodule.fixedSubcomodule_self_eq_top R _) _

/-- The linear map under `ofLinearMap a` is `a`. -/
@[simp]
theorem ofLinearMap_hom_toLinearMap (a : V.obj →ₗ[R] W.obj) :
    (ofLinearMap a).hom.hom.toLinearMap = a :=
  Comodule.Hom.ofFixed_toLinearMap _ _ _

end TauCeti.FGComoduleCat
