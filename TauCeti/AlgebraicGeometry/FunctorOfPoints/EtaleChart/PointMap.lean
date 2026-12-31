/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic

/-!
# The map of an étale chart on commutative algebras

Let `X` be a presheaf on the affine site of a commutative ring `k` and `c` an étale chart of `X`
with algebra `R`. By the Yoneda lemma, the point of `c` is a map `Spec R ⟶ X`. This file records it
as a map of functors on commutative `k`-algebras, `TauCeti.FunctorOfPoints.EtaleChart.pointMap`,
the form in which cohomology classes of `X` are restricted to the chart. It is a monomorphism, its
range is the locus of the chart (`TauCeti.FunctorOfPoints.EtaleChart.range_pointMap`), and it is
compatible with maps between charts (`TauCeti.FunctorOfPoints.EtaleChart.map_comp_pointMap`).
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints.EtaleChart

variable {k : Type u} [CommRing k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
  (c : EtaleChart X d)

/-- The map `Spec R ⟶ X` of a chart, on commutative `k`-algebras. -/
def pointMap : uliftCoyoneda.{0}.obj (op c.R) ⟶ opOp _ ⋙ X :=
  uliftCoyonedaEquiv.{0}.symm c.pt

/-- `pointMap` corresponds to the point of the chart under the Yoneda lemma. -/
lemma pointMap_def :
    c.pointMap = (uliftCoyonedaEquiv.{0} (X := op c.R) (F := opOp _ ⋙ X)).symm c.pt :=
  (rfl)

/-- The map of a chart sends `φ : R ⟶ A` to the image of the point of the chart under `φ`. Not a
`simp` lemma: `simp` first rewrites the functors in the type of the left-hand side, and the simpNF
linter rejects it. -/
lemma pointMap_app_up {A : _root_.CommAlgCat.{u} k} (φ : c.R ⟶ A) :
    c.pointMap.app A ⟨φ⟩ = X.map φ.op.op c.pt :=
  (rfl)

instance : Mono c.pointMap :=
  have (A : _root_.CommAlgCat.{u} k) : Mono (c.pointMap.app A) :=
    (mono_iff_injective _).2 fun ⟨_⟩ ⟨_⟩ h ↦ by
      rw [pointMap_app_up, pointMap_app_up] at h
      exact congrArg ULift.up (c.map_injective h)
  NatTrans.mono_of_mono_app _

/-- The range of the map of a chart is the locus of the chart. -/
lemma range_pointMap : Subfunctor.range c.pointMap = c.locus.whiskerLeft (opOp _) := by
  ext A x
  rw [Subfunctor.mem_whiskerLeft_obj_iff, mem_locus_obj_iff, Subfunctor.range_obj, Set.mem_range]
  refine ⟨fun ⟨⟨φ⟩, h⟩ ↦ ⟨φ, ?_⟩, fun ⟨φ, h⟩ ↦ ⟨⟨φ⟩, ?_⟩⟩
  · rwa [pointMap_app_up] at h
  · rwa [pointMap_app_up]

/-- If `β` carries the point of `c` to that of `c'`, then the map of `c'` factors through the map of
`c` along `β`. -/
lemma map_comp_pointMap {c c' : EtaleChart X d} (β : c.R ⟶ c'.R)
    (hβ : X.map β.op.op c.pt = c'.pt) :
    uliftCoyoneda.{0}.map β.op ≫ c.pointMap = c'.pointMap := by
  rw [pointMap_def, pointMap_def, ← hβ]
  exact (uliftCoyonedaEquiv_symm_map (F := opOp _ ⋙ X) β c.pt).symm

end TauCeti.FunctorOfPoints.EtaleChart
