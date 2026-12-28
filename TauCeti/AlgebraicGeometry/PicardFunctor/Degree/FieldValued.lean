/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering

/-!
# Degree of field-valued Picard sheaf sections

A field-valued section of the relative Picard fppf sheaf has a single degree,
computed on a line-bundle representative over a finite extension.

The ground-field degree `groundFieldFiberDegree` is the fibre degree at an
algebraic closure. For quasi-compact quasi-separated maps,
`groundFieldFiberDegree_eq_iff` characterizes membership in each degree component.
For smooth proper geometrically connected curves, `groundFieldFiberDegreeHom`
packages this degree as an additive homomorphism.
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
    (Scheme.generate_singleton_mem_fppfTopology_over_homMk_of_isFinite e (b := g) rfl) s, ← ha]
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

section GroundField

variable {k : Type u} [Field k] (g : X ⟶ Spec (.of k))

local notation "S₀" => Spec (CommRingCat.of k)
local notation "ξ₀" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- The degree of a ground-field Picard sheaf point, evaluated at an algebraic
closure of the base field. -/
noncomputable def groundFieldFiberDegree : picardSheafPoints g → ℤ :=
  relativePicardFppfSheafFiberDegree g (T := op (Over.mk (𝟙 S₀))) ξ₀

/-- Ground-field degree is fibre degree over the algebraic closure. -/
theorem groundFieldFiberDegree_def (a : picardSheafPoints g) :
    groundFieldFiberDegree g a =
      relativePicardFppfSheafFiberDegree g (T := op (Over.mk (𝟙 S₀))) ξ₀ a :=
  (rfl)

/-- The ground-field degree of an ordinary line-bundle point is its Euler degree. -/
@[simp]
theorem groundFieldFiberDegree_ofLineBundleClass [X.Over (Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [QuasiSeparated (X ↘ Spec (.of k))]
    (a : LineBundleClass X) :
    groundFieldFiberDegree (X ↘ Spec (.of k))
        (picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (Additive.ofMul a)) =
      a.eulerDegree k :=
  relativePicardFppfSheafFiberDegree_ofLineBundleClass ξ₀ a

/-- A ground-field Picard sheaf point has degree `d` exactly when it belongs to the
degree-`d` component. -/
theorem groundFieldFiberDegree_eq_iff [QuasiCompact g] [QuasiSeparated g]
    (a : picardSheafPoints g) (d : ℤ) :
    groundFieldFiberDegree g a = d ↔
      a ∈ (relativePicardDegreeFppfSubfunctor g d).obj (op (Over.mk (𝟙 S₀))) := by
  have eval {n : ℤ}
      (hn : a ∈ (relativePicardDegreeFppfSubfunctor g n).obj (op (Over.mk (𝟙 S₀)))) :
      groundFieldFiberDegree g a = n :=
    (groundFieldFiberDegree_def g a).trans
      ((mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1 hn _ ξ₀)
  refine ⟨fun h ↦ ?_, eval⟩
  obtain ⟨n, hn⟩ := exists_mem_relativePicardDegreeFppfSubfunctor_obj_of_field g (𝟙 S₀) a
  exact ((eval hn).symm.trans h) ▸ hn

variable [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]

/-- Ground-field degree is additive for a smooth proper geometrically connected curve. -/
noncomputable def groundFieldFiberDegreeHom : picardSheafPoints g →+ ℤ where
  toFun := groundFieldFiberDegree g
  map_zero' := relativePicardFppfSheafFiberDegree_zero g (T := op (Over.mk (𝟙 S₀))) ξ₀
  map_add' := relativePicardFppfSheafFiberDegree_add g (T := op (Over.mk (𝟙 S₀))) ξ₀

/-- The additive degree homomorphism evaluates the ground-field degree. -/
@[simp]
theorem coe_groundFieldFiberDegreeHom :
    ⇑(groundFieldFiberDegreeHom g) = groundFieldFiberDegree g :=
  (rfl)

/-- The additive degree homomorphism gives the ground-field degree of each point. -/
@[simp]
theorem groundFieldFiberDegreeHom_apply (a : picardSheafPoints g) :
    groundFieldFiberDegreeHom g a = groundFieldFiberDegree g a :=
  congrFun (coe_groundFieldFiberDegreeHom g) a

end GroundField

end TauCeti.AlgebraicGeometry
