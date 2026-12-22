/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.Ring.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Functor

/-!
# Descent of invertible matrices through filtered colimits

An invertible matrix over a filtered colimit of semirings descends at its original size.
Both the matrix and its inverse descend to a common stage, and the two inverse identities
hold at a later stage. Equality of two invertible matrices is likewise detected at a later
stage. Over a filtered colimit of rings, a product of elementary matrices `1 + a Eᵢⱼ` with
`i ≠ j` lifts to such a product of the same size. These are the finite-matrix descent statements
used to compare stable general linear groups with filtered colimits of rings; neither injectivity
of the transition maps nor commutativity is required. Consequently the general linear group
functor preserves filtered colimits.

The finite-rank descent argument is adapted from the closed Tau Ceti PR #55719,
<https://github.com/TauCetiProject/TauCeti/pull/55719>.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti

universe w v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{max v u}} {c : Cocone F}

/-- An invertible matrix over a filtered colimit of semirings lifts to an invertible matrix of the
same size at some stage. -/
theorem exists_generalLinearGroup_lift (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : GL ι c.pt) :
    ∃ (i : J) (y : GL ι (F.obj i)), Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y = x := by
  obtain ⟨i, M, hM⟩ := exists_matrix_lift_family hc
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
  obtain ⟨j, f, hf⟩ := exists_matrix_map_family_eq hc hmul
  let g : Matrix ι ι (F.obj i) →+* Matrix ι ι (F.obj j) := (F.map f).hom.mapMatrix
  have hprod (b : Bool) : g (M b) * g (M (!b)) = 1 := by
    rw [← map_mul, ← map_one g]
    exact hf b
  refine ⟨j, ⟨g (M true), g (M false), hprod true, hprod false⟩, Units.ext ?_⟩
  have hcomp : (c.ι.app j).hom.mapMatrix.comp g = (c.ι.app i).hom.mapMatrix := by
    dsimp only [g]
    rw [RingHom.mapMatrix_comp, ← SemiRingCat.hom_comp, c.w f]
  simpa using (DFunLike.congr_fun hcomp (M true)).trans hval

/-- Two invertible matrices at the same stage that agree over the colimit already agree
after mapping to a later stage. -/
theorem exists_generalLinearGroup_map_eq (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : J} {x y : GL ι (F.obj i)}
    (h : Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom x =
      Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y) :
    ∃ (j : J) (f : i ⟶ j),
      Units.map (F.map f).hom.mapMatrix.toMonoidHom x =
        Units.map (F.map f).hom.mapMatrix.toMonoidHom y := by
  have hmat := congrArg (Units.val : GL ι c.pt → Matrix ι ι c.pt) h
  obtain ⟨j, f, hf⟩ := exists_matrix_map_family_eq hc (fun _ : Unit ↦ hmat)
  exact ⟨j, f, Units.ext (hf ())⟩

/-- An elementary matrix over a filtered colimit of rings lifts to an elementary matrix of the
same size at some stage. -/
theorem exists_elementarySubgroup_lift {F : J ⥤ RingCat.{max v u}} {c : Cocone F}
    (hc : IsColimit c) {ι : Type*} [Fintype ι] [DecidableEq ι] {x : GL ι c.pt}
    (hx : x ∈ elementarySubgroup ι c.pt) :
    ∃ (i : J), ∃ y ∈ elementarySubgroup ι (F.obj i),
      Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y = x := by
  let : PreservesFilteredColimitsOfSize.{v, v} (forget RingCat.{max v u}) :=
    preservesFilteredColimitsOfSize_shrink _
  -- An elementary matrix at one stage moves to every later stage without changing its image.
  have hmove {i k : J} (f : i ⟶ k) {y : GL ι (F.obj i)} (hy : y ∈ elementarySubgroup ι (F.obj i)) :
      ∃ z ∈ elementarySubgroup ι (F.obj k), Units.map (c.ι.app k).hom.mapMatrix.toMonoidHom z =
        Units.map (c.ι.app i).hom.mapMatrix.toMonoidHom y := by
    have hcomp : (c.ι.app k).hom.mapMatrix.comp (F.map f).hom.mapMatrix =
        ((c.ι.app i).hom.mapMatrix : Matrix ι ι (F.obj i) →+* _) := by
      rw [RingHom.mapMatrix_comp, ← RingCat.hom_comp, c.w f]
    exact ⟨_, (F.map f).hom.map_elementarySubgroup_le ⟨y, hy, rfl⟩,
      Units.ext (DFunLike.congr_fun hcomp (y : Matrix ι ι (F.obj i)))⟩
  rw [elementarySubgroup_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, q, hpq, a, rfl⟩ := hx
    obtain ⟨i, b, rfl⟩ := Concrete.isColimit_exists_rep F hc a
    exact ⟨i, transvectionUnit hpq b, transvectionUnit_mem_elementarySubgroup hpq b,
      (c.ι.app i).hom.unitsMap_mapMatrix_transvectionUnit hpq b⟩
  | one => exact ⟨IsFiltered.nonempty.some, 1, one_mem _, map_one _⟩
  | inv x _ ih =>
    obtain ⟨i, y, hy, rfl⟩ := ih
    exact ⟨i, y⁻¹, inv_mem hy, map_inv _ y⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨i, x, hx, rfl⟩ := ihx
    obtain ⟨j, y, hy, rfl⟩ := ihy
    obtain ⟨x', hx', hxx'⟩ := hmove (IsFiltered.leftToMax i j) hx
    obtain ⟨y', hy', hyy'⟩ := hmove (IsFiltered.rightToMax i j) hy
    exact ⟨_, x' * y', mul_mem hx' hy', by rw [map_mul, hxx', hyy']⟩

end CategoryTheory.Limits.IsColimit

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
    refine ⟨GrpCat.isColimitOfJointlySurjective _ ?_ ?_⟩
    · intro x
      obtain ⟨i, y, hy⟩ := hc.exists_generalLinearGroup_lift
        ((generalLinearGroupFunctorObjIso ι c.pt).hom x)
      refine ⟨i, (generalLinearGroupFunctorObjIso ι (F.obj i)).inv y, ?_⟩
      rw [Functor.mapCocone_ι_app, generalLinearGroupFunctor_map_objIso_inv, hy,
        Iso.hom_inv_id_apply]
    · intro i x y h
      rw [Functor.mapCocone_ι_app] at h
      have h' := congrArg (generalLinearGroupFunctorObjIso ι c.pt).hom h
      rw [generalLinearGroupFunctor_map_objIso_hom, generalLinearGroupFunctor_map_objIso_hom] at h'
      obtain ⟨j, f, hf⟩ := hc.exists_generalLinearGroup_map_eq h'
      refine ⟨j, f, ?_⟩
      rw [Functor.comp_map, ← Iso.hom_inv_id_apply (generalLinearGroupFunctorObjIso ι (F.obj i)) x,
        ← Iso.hom_inv_id_apply (generalLinearGroupFunctorObjIso ι (F.obj i)) y,
        generalLinearGroupFunctor_map_objIso_inv, generalLinearGroupFunctor_map_objIso_inv, hf]

end TauCeti
