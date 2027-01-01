/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex
import TauCeti.Algebra.Exact.Pi

/-!
# Induction of finitely generated comodules from a subgroup of finite index

Let `H → G` be a homomorphism of affine group schemes over a commutative ring `R`, dual to
`f : C → D`, and let finitely many `R`-points of `G` be a right transversal of `H`
(`BialgHom.IsRightTransversal`). Then the representation of `G` induced from a finitely generated
representation `M` of `H` is finitely generated, since as a module it is a finite sum of copies of
`M`. So induction is a functor between the categories of finitely generated representations. This
functor is exact, and it preserves the exact sequences which are split as sequences of modules.

## Main definitions

* `TauCeti.FGComoduleCat.inducedFunctor`: induction as a functor on finitely generated comodules.

## Main results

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

/-- The morphism underlying an induced morphism of finitely generated comodules. -/
@[simp]
theorem inducedFunctor_map_hom {M N : FGComoduleCat.{u, w, x} R D} (φ : M ⟶ N) :
    ((inducedFunctor hs).map φ).hom = (ComoduleCat.inducedFunctor f.toCoalgHom).map φ.hom :=
  rfl

/-- In terms of values at the points `s i`, the functor `inducedFunctor` applies a morphism to each
component. -/
theorem inducedFunctor_map_toLinearMap {M N : FGComoduleCat.{u, w, x} R D} (φ : M ⟶ N) :
    ((inducedFunctor hs).map φ).hom.toLinearMap =
      (inducedEquivPi N hs).symm.toLinearMap ∘ₗ φ.hom.toLinearMap.compLeft ι ∘ₗ
        (inducedEquivPi M hs).toLinearMap := by
  rw [inducedFunctor_map_hom, ComoduleCat.inducedFunctor_map]
  exact LinearMap.ext fun F ↦ (LinearEquiv.eq_symm_apply _).mpr <| funext fun i ↦
    inducedEquivPi_inducedMap hs φ.hom F i

/-- Induction from a subgroup of finite index preserves comodules whose underlying module is
projective. -/
theorem isProjective_inducedFunctor_obj {M : FGComoduleCat.{u, w, x} R D}
    (hM : isProjective R D M) : isProjective R C ((inducedFunctor hs).obj M) :=
  have : Module.Projective R M := (isProjective_iff M).mp hM
  (isProjective_iff _).mpr (.of_equiv (inducedEquivPi M hs).symm)

/-- **Induction from a subgroup of finite index is exact.** -/
theorem exact_inducedFunctor_map {X Y Z : FGComoduleCat.{u, w, x} R D} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : Function.Exact a b) :
    Function.Exact ((inducedFunctor hs).map a) ((inducedFunctor hs).map b) := by
  -- Induction applies linear maps to the values at the points `s i`.
  let e (M : FGComoduleCat.{u, w, x} R D) : (inducedFunctor hs).obj M ≃ₗ[R] (ι → M) :=
    inducedEquivPi M hs
  have key : Function.Exact
      ((e Y).symm.toLinearMap ∘ₗ a.hom.toLinearMap.compLeft ι ∘ₗ (e X).toLinearMap)
      ((e Z).symm.toLinearMap ∘ₗ b.hom.toLinearMap.compLeft ι ∘ₗ (e Y).toLinearMap) := by
    refine .of_ladder_linearEquiv_of_exact (e₁ := (e X).symm) (e₂ := (e Y).symm) (e₃ := (e Z).symm)
      (f₁₂ := a.hom.toLinearMap.compLeft ι) (f₂₃ := b.hom.toLinearMap.compLeft ι)
      (LinearMap.ext fun F ↦ ?_) (LinearMap.ext fun F ↦ ?_)
      (Function.Exact.piMap fun _ ↦ exact_toLinearMap_iff.mpr h)
    all_goals
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [← exact_toLinearMap_iff, inducedFunctor_map_toLinearMap, inducedFunctor_map_toLinearMap]
  exact key

/-- Induction from a subgroup of finite index preserves linearly split exact sequences. -/
theorem IsLinearlySplitExact.induced {X Y Z : FGComoduleCat.{u, w, x} R D} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : IsLinearlySplitExact a b) :
    IsLinearlySplitExact ((inducedFunctor hs).map a) ((inducedFunctor hs).map b) := by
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
