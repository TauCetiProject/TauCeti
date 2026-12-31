/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Sheaf
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf

/-!
# Loop group actions on the Grassmannian

Bundle the loop action and its restriction to positive loops as actions of fpqc group
sheaves. The local fibre criterion expresses equality in the quotient by positive loops
in terms of the inclusion of these sheaves.
-/

public section

open CategoryTheory

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

open Sheaf Sheaf.MulActionSheaf

/-- The Grassmannian with its left action by the loop sheaf. -/
abbrev loopGrassmannianAction : MulActionSheaf (loopGroupSheaf k H) where
  sheaf := loopGrassmannian k H
  mulAction _ := ULift.mulAction
  map_smul _ _ f g x := loopGrassmannian_map_smul k H f g.down x

/-- The Grassmannian with its action restricted to positive loops. -/
abbrev positiveLoopGrassmannianAction : MulActionSheaf (positiveLoopGroupSheaf k H) :=
  (compHomFunctor (positiveLoopToLoopSheaf k H)).obj (loopGrassmannianAction k H)

/-- A positive loop acts on the Grassmannian through its image in the loop group. -/
lemma positiveLoopGrassmannianAction_smul {A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}
    (h : (positiveLoopGroupSheaf k H).obj.obj A)
    (x : (positiveLoopGrassmannianAction k H).sheaf.obj.obj A) :
    -- Restriction leaves the underlying sheaf definitionally unchanged. Both `show`
    -- ascriptions give `x` its Grassmannian section type to select the original loop action.
    h • x = (positiveLoopToLoop k H).app A.unop.unop h.down •
      (show (loopGrassmannian k H).obj.obj A from x) :=
  (compHomFunctor_obj_smul (positiveLoopToLoopSheaf k H) (loopGrassmannianAction k H) h x).trans
    (ULift.smul_def (ULift.up.{u + 1} ((positiveLoopToLoop k H).app A.unop.unop h.down))
      (show (loopGrassmannian k H).obj.obj A from x))

/-- Two loops have equal Grassmannian classes precisely when their difference is locally
a positive loop. -/
theorem loopGrassmannianProjection_app_eq_iff_locally (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (g g' : (loopGroupSheaf k H).obj.obj A) :
    (loopGrassmannianProjection k H).app A g = (loopGrassmannianProjection k H).app A g' ↔
      Presheaf.imageSieve (positiveLoopToLoopSheaf k H).hom (g⁻¹ * g') ∈
        CommAlgCat.fpqcTopology k A.unop :=
  CategoryTheory.cosetSheaf.π_app_eq_iff_imageSieve_mem.{u + 1, max u v}
    (CommAlgCat.fpqcTopology k) (positiveLoopToLoopPresheaf k H) A g.down g'.down

end

end TauCeti.HopfAlgebra
