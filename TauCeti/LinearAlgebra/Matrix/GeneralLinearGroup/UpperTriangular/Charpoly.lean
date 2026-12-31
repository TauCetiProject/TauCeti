/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

/-!
# Irreducible characteristic polynomials and standard parabolic subgroups

An invertible matrix `g` with irreducible characteristic polynomial has no invariant flag. So no
conjugate of `g` lies in a standard parabolic subgroup `P` of `GL m R` with at least two blocks, and
`g` has no fixed point on the partial flag variety `GL m R ⧸ P`. For `GL₂` over a field these are
the elliptic elements.

## Main results

* `TauCeti.conj_notMem_blockTriangularGroup_of_irreducible_charpoly`: no conjugate is block
  triangular.
* `TauCeti.smul_ne_self_of_irreducible_charpoly`: there is no fixed point on `GL m R ⧸ P`.
-/

public section

open Matrix

namespace TauCeti

variable {R m α : Type*} [CommRing R] [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α}
  {i j : m} {g : GL m R}

/-- If the characteristic polynomial of `g ∈ GL m R` is irreducible, then no conjugate of `g` lies
in a standard parabolic subgroup with at least two blocks. -/
theorem conj_notMem_blockTriangularGroup_of_irreducible_charpoly (hij : b i < b j)
    (hg : Irreducible (g : Matrix m m R).charpoly) (y : GL m R) :
    y * g * y⁻¹ ∉ blockTriangularGroup R b := by
  intro hy
  have hc : Irreducible (y * g * y⁻¹ : GL m R).val.charpoly := by
    simpa [Matrix.coe_units_inv] using hg
  obtain ⟨k, l, hk, hl, hkl⟩ := exists_ne_zero_of_irreducible_charpoly hc (p := (b i < b ·))
    ⟨j, hij⟩ ⟨i, lt_irrefl _⟩
  exact hkl (mem_blockTriangularGroup_iff.1 hy ((not_lt.1 hl).trans_lt hk))

/-- **An element with irreducible characteristic polynomial has no fixed point on a partial flag
variety** `GL m R ⧸ P`, for every standard parabolic subgroup `P` with at least two blocks. -/
theorem smul_ne_self_of_irreducible_charpoly (hij : b i < b j)
    (hg : Irreducible (g : Matrix m m R).charpoly) (x : GL m R ⧸ blockTriangularGroup R b) :
    g • x ≠ x := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    intro hx
    refine conj_notMem_blockTriangularGroup_of_irreducible_charpoly hij hg h⁻¹ ?_
    simpa using (smul_quotientGroup_mk_eq_self_iff _ g h).1 hx

end TauCeti
