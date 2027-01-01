/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Formal unramifiedness of a group scheme homomorphism

A group scheme homomorphism is formally unramified precisely when its scheme-theoretic
kernel is formally unramified over the base. The difference of two lifts with the same image
is a point of the kernel. Its reduction is the unit, so uniqueness of the lift in the kernel
forces the original lifts to be equal.
For a commutative group scheme this identifies formal unramifiedness of integer
multiplication with formal unramifiedness of the corresponding torsion scheme over the base.

A group scheme locally of finite type is formally unramified over its base precisely when its unit
section is an open immersion, since the diagonal is a base change of the unit section
(`TauCeti.GroupScheme.formallyUnramified_hom_iff_isOpenImmersion_one`).

A homomorphism from a connected group scheme to a separated unramified group scheme, locally of
finite type over the base, is trivial
(`CategoryTheory.Grp.eq_zero_of_preconnectedSpace_of_formallyUnramified`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory

universe u

namespace TauCeti.GroupScheme

/-- A group scheme locally of finite type is formally unramified over its base if and only if its
unit section is an open immersion. -/
theorem formallyUnramified_hom_iff_isOpenImmersion_one {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [LocallyOfFiniteType G.hom] : FormallyUnramified G.hom ↔ IsOpenImmersion η[G].left := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have : TauCeti.AlgebraicGeometry.Unramified G.hom := ⟨⟩
    exact η[G].left.isOpenImmersion_of_comp_eq_id ((Over.w η[G]).trans Over.tensorUnit_hom)
  · -- The diagonal is the inverse image of the unit section under `(x, y) ↦ y⁻¹x`.
    have : IsOpenImmersion (pullback.diagonal G.hom) :=
      MorphismProperty.of_isPullback (isPullback_diagonal_one G).flip h
    infer_instance

end TauCeti.GroupScheme

namespace CategoryTheory.Grp

open TauCeti.AlgebraicGeometry (IsFirstOrderThickening)

variable {S : Scheme.{u}} {G H : Grp (Over S)}

/-- A homomorphism from a group scheme with preconnected underlying space to a separated and
unramified group scheme, locally of finite type over the same base, is trivial. -/
theorem eq_zero_of_preconnectedSpace_of_formallyUnramified [PreconnectedSpace G.X.left]
    [IsSeparated H.X.hom] [FormallyUnramified H.X.hom] [LocallyOfFiniteType H.X.hom] (f : G ⟶ H) :
    f = 0 := by
  refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
  rcases isEmpty_or_nonempty G.X.left with _ | hG
  · exact (isInitialOfIsEmpty (X := G.X.left)).hom_ext _ _
  have : Nonempty (𝟙_ (Over S)).left := by
    rw [Over.tensorUnit_left]
    exact hG.map G.X.hom
  -- The homomorphism agrees with the trivial one on the unit section, and two morphisms into a
  -- separated unramified scheme agree on an open and closed subset.
  refine TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified
    H.X.hom ((Over.w _).trans (Over.w _).symm) η[G.X].left ?_
  rw [← Over.comp_left, ← Over.comp_left, IsMonHom.one_hom, IsMonHom.one_hom]

/-- Formal unramifiedness of a group scheme homomorphism is equivalent to formal
unramifiedness of its kernel over the base. -/
theorem formallyUnramified_iff_formallyUnramified_kernel (f : G ⟶ H) :
    FormallyUnramified f.hom.hom.left ↔ FormallyUnramified (kernel f).X.hom := by
  constructor
  · exact MorphismProperty.of_isPullback (P := @FormallyUnramified)
      (TauCeti.GroupScheme.isPullback_kernel_left f)
  · intro h
    refine FormallyUnramified.of_hom_ext _ fun R R₀ φ hφ hker x y hxy hcomp ↦ ?_
    let i := Spec.map φ
    have : IsFirstOrderThickening i := (IsFirstOrderThickening.SpecMap_iff φ hφ).2
      (by rwa [← pow_two])
    let t := y ≫ G.X.hom
    let X := Over.mk t
    let x' : X ⟶ G.X := Over.homMk x (by
      simp only [X, Over.mk_hom, t]
      calc
        x ≫ G.X.hom = (x ≫ f.hom.hom.left) ≫ H.X.hom := by rw [Category.assoc, Over.w]
        _ = y ≫ G.X.hom := by rw [hcomp, Category.assoc, Over.w])
    let y' : X ⟶ G.X := Over.homMk y rfl
    have hf : x' ≫ f.hom.hom = y' ≫ f.hom.hom := Over.OverMorphism.ext hcomp
    let k := TauCeti.GroupScheme.kernelLift (x' / y')
      (by rw [GrpObj.div_comp, hf, div_self'])
    let e : X ⟶ (kernel f).X := 1
    let a : Over.mk (i ≫ t) ⟶ X := Over.homMk i rfl
    have har : a ≫ x' = a ≫ y' := Over.OverMorphism.ext hxy
    have hk : a ≫ k = a ≫ e := by
      apply TauCeti.GroupScheme.kernel_hom_ext
      rw [Category.assoc, TauCeti.GroupScheme.kernelLift_ι,
        Category.assoc, MonObj.one_comp, GrpObj.comp_div, har, div_self', MonObj.comp_one]
    have hke : k = e := Over.OverMorphism.ext
      (FormallyUnramified.hom_ext i (IsFirstOrderThickening.isNilpotent_ker i) (kernel f).X.hom
        (congrArg Over.Hom.left hk) ((Over.w k).trans (Over.w e).symm))
    have hd : x' / y' = 1 := by
      calc
        x' / y' = k ≫ (kernel.ι f).hom.hom := (TauCeti.GroupScheme.kernelLift_ι _ _).symm
        _ = 1 := by rw [hke, MonObj.one_comp]
    exact congrArg Over.Hom.left (div_eq_one.mp hd)

end CategoryTheory.Grp

namespace TauCeti.GroupScheme

open scoped CategoryTheory.MonObj

/-- Multiplication by an integer on a commutative group scheme is formally unramified
exactly when its torsion scheme is formally unramified over the base. -/
theorem formallyUnramified_zpow_iff_formallyUnramified_torsion_hom
    {S : Scheme.{u}} (G : CommGrp (Over S)) (n : ℤ) :
    FormallyUnramified (𝟙 G.X ^ n).left ↔ FormallyUnramified (torsion G n).X.hom := by
  have h := Grp.formallyUnramified_iff_formallyUnramified_kernel
    ((CommGrp.forget₂Grp (Over S)).map (n : End G).asHom)
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom] at h
  rw [torsion_eq_kernel]
  exact h

end TauCeti.GroupScheme
