/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Conjugation
public import Mathlib.Algebra.Field.ZMod
import TauCeti.Data.ZMod.Five

/-!
# A diagonal outer automorphism of PSL₂ over the field of five elements
-/

public section

open scoped MatrixGroups
open TauCeti (OuterAut)

namespace Matrix.ProjGenLinGroup

open ProjectiveSpecialLinearGroup

/-- Conjugation by diag(2,1) gives a nontrivial outer class on PSL₂ over the field of five
elements. -/
theorem outerAut_conjPSL_diag_two_ne_one :
    (conjPSL (mk (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime 2 (n := 5) (by decide), 1])) :
      OuterAut (PSL(2, ZMod 5))) ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ne, outerAut_conjPSL_eq_one_iff, range_toPGL, mk_diagGL_mem_range_toPGL_iff]
  rw [← Units.isSquare_coe_iff, ZMod.coe_unitOfCoprime, ZMod.isSquare_natCast_iff_mod_five]
  decide

end Matrix.ProjGenLinGroup
