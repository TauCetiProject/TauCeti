/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Group-sheaf isomorphisms on sections

Evaluation of a group-sheaf isomorphism gives a multiplicative equivalence on sections.
-/

public section

namespace CategoryTheory.Sheaf

universe w

/-- The inverse of a group-sheaf isomorphism evaluated on sections. -/
def isoInvMulEquivApp {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ) :
    H.obj.obj U ≃* G.obj.obj U :=
  (((evaluation Cᵒᵖ GrpCat).obj U).mapIso
    ((sheafToPresheaf J GrpCat).mapIso e.symm)).groupIsoToMulEquiv

/-- The evaluated inverse acts by the inverse coefficient morphism. -/
@[simp]
theorem isoInvMulEquivApp_apply {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ)
    (a : H.obj.obj U) : isoInvMulEquivApp e U a = e.inv.hom.app U a := (rfl)

/-- The inverse equivalence acts by the forward coefficient morphism. -/
@[simp]
theorem isoInvMulEquivApp_symm_apply {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {G H : Sheaf J GrpCat.{w}} (e : G ≅ H) (U : Cᵒᵖ)
    (a : G.obj.obj U) : (isoInvMulEquivApp e U).symm a = e.hom.hom.app U a := (rfl)

end CategoryTheory.Sheaf
