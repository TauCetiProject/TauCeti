/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.Basic
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Powers of unipotent matrices in prime characteristic

Over a reduced ring of prime characteristic `p`, a unipotent matrix has order dividing
any power of `p` at least as large as its size.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n]

/-- In dimension at most `p ^ r`, the `p ^ r`-th power of a unipotent matrix over a
reduced ring of prime characteristic `p` is the identity. -/
theorem pow_eq_one_of_isNilpotent_sub_one [DecidableEq n] {R : Type*} [CommRing R]
    [IsReduced R] {p r : ℕ} [Fact p.Prime] [CharP R p] {g : GL n R}
    (hg : IsNilpotent (g.val - 1)) (hn : Fintype.card n ≤ p ^ r) : g ^ p ^ r = 1 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have h := Matrix.pow_eq_zero_of_charpoly_eq_X_pow
    (sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hg).eq_zero)
  have hp := pow_eq_zero_of_le hn h
  rw [sub_pow_char_pow_of_commute p r (Commute.one_right _), one_pow, sub_eq_zero] at hp
  exact Units.ext hp

end Matrix.GeneralLinearGroup
