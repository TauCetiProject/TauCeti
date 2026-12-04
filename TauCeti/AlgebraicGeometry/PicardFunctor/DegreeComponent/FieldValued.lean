/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.DegreeComponent
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.FiniteExtension
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering

/-!
# Degree of field-valued Picard sheaf sections

A field-valued section of the relative Picard fppf sheaf has a single degree,
computed on a line-bundle representative over a finite extension.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- If a field-valued Picard section is represented by a line bundle after a finite field
extension, its degree membership is equivalent to the Euler degree of that line bundle. -/
theorem mem_relativePicardDegreeFppfSubfunctor_obj_iff_eulerDegree_eq_of_isFinite
    [QuasiCompact f] [QuasiSeparated f] {L K : Type u} [Field L] [Field K]
    (g : Spec (.of L) ⟶ S) (e : Spec (.of K) ⟶ Spec (.of L)) [IsFinite e] {d : ℤ}
    (s : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))
    (a : LineBundleClass (pullback (e ≫ g) f))
    (ha : (relativePicardToFppfSheaf f).app (op (Over.mk (e ≫ g)))
        (relativePicardAddPresheafMk f _ a) =
      (relativePicardFppfSheaf f).obj.map (Over.homMk e : Over.mk (e ≫ g) ⟶ Over.mk g).op s) :
    s ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) ↔
      letI : (pullback (e ≫ g) f).Over (Spec (.of K)) := ⟨pullback.fst (e ≫ g) f⟩
      a.eulerDegree K = d := by
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst (e ≫ g) f)
  let j : Over.mk (e ≫ g) ⟶ Over.mk g := Over.homMk e
  rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff_of_cover f j
    (Scheme.generate_singleton_mem_fppfTopology_over_of_isFinite e) s, ← ha]
  exact relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    f (e ≫ g) a

/-- A field-valued section of the relative Picard fppf sheaf has constant degree on its
geometric points. -/
theorem exists_mem_relativePicardDegreeFppfSubfunctor_obj_of_field
    [QuasiCompact f] [QuasiSeparated f]
    {L : Type u} [Field L] (g : Spec (.of L) ⟶ S)
    (s : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :
    ∃ d : ℤ, s ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) := by
  obtain ⟨K, _, e, _, a, ha⟩ := exists_isFinite_relativePicardToFppfSheaf_app_eq f g s
  let _ : (pullback (e ≫ g) f).Over (Spec (.of K)) := ⟨pullback.fst (e ≫ g) f⟩
  exact ⟨a.eulerDegree K,
    (mem_relativePicardDegreeFppfSubfunctor_obj_iff_eulerDegree_eq_of_isFinite f g e s a ha).2 rfl⟩

end TauCeti.AlgebraicGeometry
