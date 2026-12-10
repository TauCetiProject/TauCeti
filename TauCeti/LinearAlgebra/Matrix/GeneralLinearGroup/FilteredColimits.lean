/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Functor

/-!
# Descent of invertible matrices through filtered colimits

An invertible matrix over a filtered colimit of semirings descends at its original size.
Both the matrix and its inverse descend to a common stage, and the two inverse identities
hold at a later stage. Equality of two invertible matrices is likewise detected at a later
stage. These are the finite-matrix descent statements used to compare stable general linear
groups with filtered colimits of rings; neither injectivity of the transition maps nor
commutativity is required. Consequently the general linear group functor preserves filtered
colimits. This follows by applying Mathlib's `Types.FilteredColimit.isColimitOf'` to the
underlying cocone of groups and reflecting its universal property with `forget GrpCat`.

The finite-rank descent argument is adapted from the closed Tau Ceti PR #55719,
<https://github.com/TauCetiProject/TauCeti/pull/55719>.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace Matrix

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{max v u}} {c : Cocone F}

namespace GeneralLinearGroup

/-- An invertible matrix over a filtered colimit of semirings lifts to an invertible matrix of the
same size at some stage. -/
theorem exists_lift_of_isColimit (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : GL ι c.pt) :
    ∃ (i : J) (y : GL ι (F.obj i)), Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y = x := by
  obtain ⟨i, M, hM⟩ := exists_lift_family_of_isColimit hc
    (fun b : Bool ↦ if b then (↑x : Matrix ι ι c.pt) else ↑x⁻¹)
  have hval : (c.ι.app i).hom.mapMatrix (M true) = (x : Matrix ι ι c.pt) := by
    simpa using hM true
  have hinv : (c.ι.app i).hom.mapMatrix (M false) = (↑x⁻¹ : Matrix ι ι c.pt) := by
    simpa using hM false
  have hmul (b : Bool) :
      (c.ι.app i).hom.mapMatrix (M b * M (!b)) = (c.ι.app i).hom.mapMatrix 1 := by
    rw [map_mul, map_one]
    cases b
    · simpa only [Bool.not_false, hval, hinv] using x.inv_mul
    · simpa only [Bool.not_true, hval, hinv] using x.mul_inv
  obtain ⟨j, f, hf⟩ := exists_map_family_eq_of_isColimit hc hmul
  let g : Matrix ι ι (F.obj i) →+* Matrix ι ι (F.obj j) := (F.map f).hom.mapMatrix
  have hprod (b : Bool) : g (M b) * g (M (!b)) = 1 := by
    rw [← map_mul, ← map_one g]
    exact hf b
  refine ⟨j, ⟨g (M true), g (M false), hprod true, hprod false⟩, Units.ext ?_⟩
  have hcomp := congrArg (fun k : F.obj i ⟶ c.pt ↦
    (k.hom.mapMatrix : Matrix ι ι (F.obj i) →+* Matrix ι ι c.pt)) (c.w f)
  exact (DFunLike.congr_fun hcomp (M true)).trans hval

/-- Two invertible matrices at the same stage that agree over the colimit already agree
after mapping to a later stage. -/
theorem exists_map_eq_of_isColimit (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : J} {x y : GL ι (F.obj i)}
    (h : Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom x =
      Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y) :
    ∃ (j : J) (f : i ⟶ j),
      Units.map (F.map f).hom.mapMatrix.toMonoidHom x =
        Units.map (F.map f).hom.mapMatrix.toMonoidHom y := by
  have hmat := congrArg (Units.val : GL ι c.pt → Matrix ι ι c.pt) h
  obtain ⟨j, f, hf⟩ := exists_map_family_eq_of_isColimit hc (fun _ : Unit ↦ hmat)
  exact ⟨j, f, Units.ext (hf ())⟩

end GeneralLinearGroup
end Matrix

namespace TauCeti

/-- Finite general linear groups preserve filtered colimits of semirings. In particular,
invertibility and equality of invertible matrices can both be witnessed at a finite stage. -/
instance preservesFilteredColimits_generalLinearGroupFunctor
    (ι : Type w) [Fintype ι] [DecidableEq ι] :
    PreservesFilteredColimitsOfSize.{u, u} (generalLinearGroupFunctor.{w, u} ι) where
  preserves_filtered_colimits _ _ _ := by
    constructor
    intro F
    constructor
    intro c hc
    let G := forget GrpCat.{max w u}
    let : PreservesFilteredColimitsOfSize.{u, u} G :=
      preservesFilteredColimitsOfSize_shrink _
    have : HasColimit (F ⋙ generalLinearGroupFunctor ι) :=
      ⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit _⟩
    have := reflectsColimit_of_reflectsIsomorphisms (F ⋙ generalLinearGroupFunctor ι) G
    refine ⟨isColimitOfReflects G ?_⟩
    refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
    · intro x
      obtain ⟨i, y, hy⟩ := Matrix.GeneralLinearGroup.exists_lift_of_isColimit hc
        ((generalLinearGroupFunctorObjIso ι c.pt).hom x)
      refine ⟨i, (generalLinearGroupFunctorObjIso ι (F.obj i)).inv y, ?_⟩
      apply ((generalLinearGroupFunctorObjIso ι c.pt).groupIsoToMulEquiv).injective
      exact hy.symm.trans ((congrArg (Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom)
        ((generalLinearGroupFunctorObjIso ι (F.obj i)).inv_hom_id_apply y).symm).trans
          (generalLinearGroupFunctor_map_objIso_hom ι (c.ι.app i) _).symm)
    · intro i x y h
      have h₀ : (generalLinearGroupFunctor ι).map (c.ι.app i) x =
          (generalLinearGroupFunctor ι).map (c.ι.app i) y := h
      have h' := (generalLinearGroupFunctor_map_objIso_hom ι (c.ι.app i) x).symm.trans
        ((congrArg (generalLinearGroupFunctorObjIso ι c.pt).hom h₀).trans
          (generalLinearGroupFunctor_map_objIso_hom ι (c.ι.app i) y))
      obtain ⟨j, f, hf⟩ := Matrix.GeneralLinearGroup.exists_map_eq_of_isColimit hc h'
      refine ⟨j, f, ?_⟩
      apply ((generalLinearGroupFunctorObjIso ι (F.obj j)).groupIsoToMulEquiv).injective
      exact (generalLinearGroupFunctor_map_objIso_hom ι (F.map f) x).trans
        (hf.trans (generalLinearGroupFunctor_map_objIso_hom ι (F.map f) y).symm)

end TauCeti
