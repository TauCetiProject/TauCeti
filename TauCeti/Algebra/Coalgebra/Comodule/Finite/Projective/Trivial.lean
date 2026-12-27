/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# Morphisms of finite projective comodules from trivial coactions

An invariant element `m` of a finite projective comodule `V`, that is, an element with the coaction
`m ⊗ 1`, is the image of `1` under a morphism from the unit to `V`
(`TauCeti.FGComoduleCat.ofInvariant`).

The coordinate ring of the trivial group over `R` is `R`. Each linear map between comodules over `R`
is a morphism of comodules (`TauCeti.FGComoduleCat.ofLinearMap`).
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v w

namespace TauCeti.FGComoduleCat

section Invariant

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C]
  {V : (isProjective.{u, v, u} R C).FullSubcategory} (m : V.obj)
  (hm : Comodule.coact (R := R) (C := C) m = m ⊗ₜ[R] 1)

/-- The morphism from the unit that sends `1` to the invariant element `m`. -/
noncomputable def ofInvariant : 𝟙_ _ ⟶ V :=
  ObjectProperty.homMk <| ofFixed fixedSubcomodule_tensorUnit_eq_top
    (LinearMap.toSpanSingleton R V.obj m) fun r ↦
      SMulMemClass.smul_mem (s := Comodule.fixedSubcomodule R C V.obj) r
        (Comodule.mem_fixedSubcomodule.mpr hm)

/-- The morphism `ofInvariant m hm` sends `1` to `m`. -/
-- Not `simp`: `simp` first rewrites the application of `toLinearMap`.
theorem ofInvariant_apply_one : (ofInvariant m hm).hom.hom.toLinearMap (1 : R) = m :=
  (LinearMap.congr_fun (ofFixed_hom_toLinearMap _ _ _) _).trans
    (LinearMap.toSpanSingleton_apply_one R V.obj m)

end Invariant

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
