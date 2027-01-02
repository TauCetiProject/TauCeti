/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex
import TauCeti.CategoryTheory.Adjunction.Restrict

/-!
# Induction of finitely generated comodules from a subgroup of finite index

Let `H → G` be a homomorphism of affine group schemes over a commutative ring `R`, dual to
`f : C → D`, where the coordinate ring `C` of `G` is flat over `R`. Let finitely many `R`-points of
`G` be a right transversal of `H` (`BialgHom.IsRightTransversal`). Then the representation of `G`
induced from a finitely generated representation `M` of `H` is finitely generated, since as a module
it is a finite sum of copies of `M`. So induction is a functor between the categories of finitely
generated representations, and it is right adjoint to restriction. This functor is exact, and it
preserves the exact sequences which are split as sequences of modules.

## Main definitions

* `TauCeti.FGComoduleCat.inducedFunctor`: induction as a functor on finitely generated comodules.
* `TauCeti.FGComoduleCat.inducedAdjunction`: it is right adjoint to corestriction.

## Main results

* `TauCeti.FGComoduleCat.additive_inducedFunctor`: induction is additive.
* `TauCeti.FGComoduleCat.isProjective_inducedFunctor_obj`: induction preserves comodules whose
  underlying module is projective.
* `TauCeti.FGComoduleCat.exact_inducedFunctor_map`: induction preserves exact sequences.
* `TauCeti.FGComoduleCat.IsLinearlySplitExact.induced`: induction preserves linearly split exact
  sequences.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and I.5.
-/

public section

open CategoryTheory TauCeti.Comodule

namespace TauCeti.FGComoduleCat

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C]
  {D : Type w} [CommSemiring D] [Bialgebra R D] {ι : Type*} [Finite ι] {f : C →ₐc[R] D}
  {s : ι → WithConv (C →ₐ[R] R)} (hs : f.IsRightTransversal s)

/-- **Induction of finitely generated comodules** from a subgroup of finite index. On objects and
morphisms it is `TauCeti.ComoduleCat.inducedFunctor`. -/
@[expose]
noncomputable def inducedFunctor :
    FGComoduleCat.{u, w, x} R D ⥤ FGComoduleCat.{u, v, max v x} R C :=
  (ComoduleCat.isFG (R := R) (C := C)).lift
    (incl (R := R) (C := D) ⋙ ComoduleCat.inducedFunctor f.toCoalgHom)
    fun M ↦ Module.Finite.equiv (inducedEquivPi M hs).symm

/-- The comodule underlying an induced finitely generated comodule. -/
@[simp]
theorem inducedFunctor_obj_obj (M : FGComoduleCat.{u, w, x} R D) :
    ((inducedFunctor hs).obj M).obj = (ComoduleCat.inducedFunctor f.toCoalgHom).obj M.obj :=
  rfl

/-- The coaction of an induced finitely generated comodule is the one of `induced`. -/
@[simp]
theorem inducedFunctor_obj_coact (M : FGComoduleCat.{u, w, x} R D) :
    coact (R := R) (C := C) (M := (inducedFunctor hs).obj M) =
      coact (R := R) (C := C) (M := induced f.toCoalgHom M) :=
  rfl

/-- The morphism underlying an induced morphism of finitely generated comodules. -/
@[simp]
theorem inducedFunctor_map_hom {M N : FGComoduleCat.{u, w, x} R D} (φ : M ⟶ N) :
    ((inducedFunctor hs).map φ).hom = (ComoduleCat.inducedFunctor f.toCoalgHom).map φ.hom :=
  rfl

/-- Induction of finitely generated comodules is an additive functor. -/
instance additive_inducedFunctor : (inducedFunctor.{u, v, w, x} hs).Additive where
  map_add {_ _ φ ψ} := ObjectProperty.hom_ext _ <|
    (ComoduleCat.inducedFunctor f.toCoalgHom).map_add (f := φ.hom) (g := ψ.hom)

/-- Corestriction of finitely generated comodules is left adjoint to induction from a subgroup of
finite index. On underlying comodules this is `TauCeti.ComoduleCat.inducedAdjunction`. -/
noncomputable def inducedAdjunction :
    corestrict f.toCoalgHom ⊣ inducedFunctor.{u, v, w, max v x} hs :=
  -- Both functors are by definition the lifts of the functors on all comodules.
  (ComoduleCat.inducedAdjunction f.toCoalgHom).fullSubcategory _ _

/-- The comodule morphism underlying the unit of `inducedAdjunction`. -/
@[simp]
theorem inducedAdjunction_unit_app_hom (M : FGComoduleCat.{u, v, max v x} R C) :
    ((inducedAdjunction hs).unit.app M).hom =
      (ComoduleCat.inducedAdjunction f.toCoalgHom).unit.app M.obj :=
  Adjunction.fullSubcategory_unit_app_hom ..

/-- The comodule morphism underlying the counit of `inducedAdjunction`. -/
@[simp]
theorem inducedAdjunction_counit_app_hom (M : FGComoduleCat.{u, w, max v x} R D) :
    ((inducedAdjunction hs).counit.app M).hom =
      (ComoduleCat.inducedAdjunction f.toCoalgHom).counit.app M.obj :=
  Adjunction.fullSubcategory_counit_app_hom ..

/-- Induction from a subgroup of finite index is a right adjoint, so it preserves limits. -/
instance isRightAdjoint_inducedFunctor : (inducedFunctor.{u, v, w, max v x} hs).IsRightAdjoint :=
  (inducedAdjunction hs).isRightAdjoint

/-- In terms of values at the points `s i`, the functor `inducedFunctor` applies a morphism to each
component. -/
theorem inducedFunctor_map_toLinearMap {M N : FGComoduleCat.{u, w, x} R D} (φ : M ⟶ N) :
    ((inducedFunctor hs).map φ).hom.toLinearMap =
      (inducedEquivPi N hs).symm.toLinearMap ∘ₗ φ.hom.toLinearMap.compLeft ι ∘ₗ
        (inducedEquivPi M hs).toLinearMap := by
  -- The module underlying `(inducedFunctor hs).obj M` is by definition `induced f.toCoalgHom M`.
  rw [inducedFunctor_map_hom, ComoduleCat.inducedFunctor_map]
  exact LinearMap.ext fun F ↦ (LinearEquiv.eq_symm_apply _).mpr <| funext fun i ↦
    inducedEquivPi_inducedMap hs φ.hom F i

/-- Induction from a subgroup of finite index preserves comodules whose underlying module is
projective. -/
theorem isProjective_inducedFunctor_obj {M : FGComoduleCat.{u, w, x} R D}
    (hM : isProjective R D M) : isProjective R C ((inducedFunctor hs).obj M) :=
  have : Module.Projective R M := (isProjective_iff M).mp hM
  -- The module underlying `(inducedFunctor hs).obj M` is by definition `induced f.toCoalgHom M`.
  (isProjective_iff _).mpr (.of_equiv (inducedEquivPi M hs).symm)

/-- **Induction from a subgroup of finite index is exact.** -/
theorem exact_inducedFunctor_map {X Y Z : FGComoduleCat.{u, w, x} R D} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : Function.Exact a b) :
    Function.Exact ((inducedFunctor hs).map a) ((inducedFunctor hs).map b) := by
  have h' := exact_toLinearMap_iff.mpr h
  rw [Comodule.Hom.coe_toLinearMap, Comodule.Hom.coe_toLinearMap] at h'
  have key := exact_inducedMap hs h'
  rw [← Comodule.Hom.coe_toLinearMap, ← Comodule.Hom.coe_toLinearMap] at key
  rw [← exact_toLinearMap_iff, inducedFunctor_map_hom, inducedFunctor_map_hom,
    ComoduleCat.inducedFunctor_map, ComoduleCat.inducedFunctor_map]
  -- The module underlying `(inducedFunctor hs).obj M` is by definition `induced f.toCoalgHom M`.
  exact key

/-- Induction from a subgroup of finite index preserves linearly split exact sequences. -/
theorem IsLinearlySplitExact.induced {X Y Z : FGComoduleCat.{u, w, x} R D} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : IsLinearlySplitExact a b) :
    IsLinearlySplitExact ((inducedFunctor hs).map a) ((inducedFunctor hs).map b) := by
  -- The module underlying `(inducedFunctor hs).obj M` is by definition `induced f.toCoalgHom M`.
  let e (M : FGComoduleCat.{u, w, x} R D) : (inducedFunctor hs).obj M ≃ₗ[R] (ι → M) :=
    inducedEquivPi M hs
  refine h.map (inducedFunctor hs)
    (fun {M N} φ ↦ (e N).symm.toLinearMap ∘ₗ φ.compLeft ι ∘ₗ (e M).toLinearMap)
    (inducedFunctor_map_toLinearMap hs) (fun b a ↦ LinearMap.ext fun F ↦ ?_) ?_
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    refine congrArg (e _).symm (funext fun i ↦ ?_)
    simp only [LinearMap.compLeft_apply, LinearMap.comp_apply, Function.comp_apply]
  · have h' := exact_toLinearMap_iff.mpr (exact_inducedFunctor_map hs h.exact)
    rw [inducedFunctor_map_toLinearMap, inducedFunctor_map_toLinearMap] at h'
    exact h'

end TauCeti.FGComoduleCat
