/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FunctorOfLattices

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Checks for the functor of Witt vector lattices

The prime field `𝔽_p` and the zero ring are coefficient rings of the Witt vector lattice functor,
while `ℤ ⧸ p²`, in which `p ≠ 0`, is not. In rank zero the functor has exactly one point over
every coefficient ring, and the standard lattice lies in the bounded subfunctor of bound `0`.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian.WittLatticeExamples

variable (p : ℕ) [hp : Fact p.Prime]

/-- `𝔽_p` is reduced and `p = 0` in it. -/
example : IsReducedFpAlgebra p (CommRingCat.of (ZMod p)) :=
  isReducedFpAlgebra_iff.mpr ⟨inferInstanceAs (IsReduced (ZMod p)), ZMod.natCast_self p⟩

/-- The zero ring is a coefficient ring, although it does not have characteristic `p`. -/
example : IsReducedFpAlgebra p (CommRingCat.of PUnit) :=
  isReducedFpAlgebra_iff.mpr ⟨inferInstanceAs (IsReduced PUnit), Subsingleton.elim _ _⟩

/-- In `ℤ ⧸ p²` the element `p` is not zero. -/
example : ¬IsReducedFpAlgebra p (CommRingCat.of (ZMod (p ^ 2))) := by
  rintro hA
  obtain ⟨-, h⟩ := isReducedFpAlgebra_iff.mp hA
  have h' : ((p : ℕ) : ZMod (p ^ 2)) = 0 := h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd hp.out.pos h') (by
    have := hp.out.two_le
    nlinarith)

/-- In rank zero there is exactly one Witt vector lattice over each coefficient ring. -/
example (A : (IsReducedFpAlgebra p).FullSubcategory) :
    Nonempty (Unique ((wittLatticeFunctor p 0).obj A)) :=
  ⟨inferInstance⟩

/-- The standard lattice lies in the bounded subfunctor of bound `0` (it is bounded by
`p ^ 0 = 1`). -/
example (n : ℕ) (A : (IsReducedFpAlgebra p).FullSubcategory) :
    (wittLatticeFunctorStandard p n).app A PUnit.unit ∈
      (boundedWittLatticeSubfunctor p n 0).obj A :=
  mem_boundedWittLatticeSubfunctor_zero_iff.mpr (wittLatticeFunctorStandard_app p n A _)

end TauCeti.AffineGrassmannian.WittLatticeExamples
