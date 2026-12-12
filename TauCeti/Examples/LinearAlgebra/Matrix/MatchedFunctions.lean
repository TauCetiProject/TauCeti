/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions

/-!
# A single column without a matrix partner

For one column and one complementary row over the field of three elements, negation changes
the standard column frame. This gives the single-frame counterexample in §3.11(c) of
*Determinants of Theta Lift Chains*.
-/

open Matrix Subring
open scoped MatrixGroups

/-- Over the field of three elements, the indicator of the standard first column has no row
partner, even for the trivial character. -/
example :
    let O : Subring (ZMod 3) := ⊤
    let k : GL (Unit ⊕ Unit) O := 1
    ¬ ∃ Φ, O.AreMatrixPartners (1 : MulChar O (ZMod 3)) Φ
      (Pi.single (k.val.toCols₁.map Subtype.val) 1) := by
  dsimp only
  rintro ⟨Φ, h⟩
  have hu := (existsUnique_areMatrixPartners_single_iff (⊤ : Subring (ZMod 3))
    (1 : MulChar _ (ZMod 3)) (1 : GL (Unit ⊕ Unit) _) 1).mp
    ⟨Φ, h, fun _ h' ↦ h'.row_eq h⟩
  rcases hu with hz | hu
  · exact one_ne_zero hz
  · have he := congrArg (fun u : GL Unit (⊤ : Subring (ZMod 3)) ↦
        (u.val () () : ZMod 3)) (hu.elim (-1) 1)
    exact (by decide : (-1 : ZMod 3) ≠ 1) (by simpa [Matrix.one_apply] using he)
