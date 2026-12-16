/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Gram
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# Unimodular hermitian matrices over `Ô` carried to their part between opposite degrees

Let `E` be a CM field containing a primitive seventh root of unity, let `Ô` be its integral
finite adeles, and give the indices of a square matrix integer weights `w : ι → ℤ`. Let `G` be a
hermitian matrix over `Ô` with unit determinant whose entries vanish when `w i + w j > 0` and
whose inverse has entries vanishing when `w i + w j < 0`. Then the part `G₀` of `G` on the entries
with `w i + w j = 0` is congruent to `G` by an invertible matrix `n` over `Ô` with `n - 1` raising
the weights: `nᴴ * G * n = G₀`.

This is the case of `Ô` of
`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one`, which
holds over any commutative star ring containing an element `a` with `a + star a = 1`. Here `a` is
the Gauss period `-(ζ + ζ ^ 2 + ζ ^ 4)` of a primitive seventh root of unity `ζ`.

## Main results

* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_isPrimitiveRoot`: the
  congruence `nᴴ * G * n = G₀` over `Ô` with `n - 1` raising the weights by at least `1`.

## Attribution

The statement is adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Periods/GradedLattice.lean`, declaration `New.exists_gram_eq_degreeZeroPart`.
There the Gram matrix is given as `kᴴ * k` for `k` in `GL(Ô)`; here it is any unimodular
hermitian matrix over `Ô`.
-/

public section

open IsDedekindDomain NumberField

namespace Matrix.IsHermitian

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **A unimodular hermitian matrix over `Ô` is congruent to its part between opposite weights,
by a unipotent matrix.** Let `E` contain a primitive seventh root of unity and let `G` be a
hermitian matrix over the integral finite adeles `Ô` with unit determinant. Let `w : ι → ℤ` be
weights with `G i j = 0` when `w i + w j > 0` and `G⁻¹ i j = 0` when `w i + w j < 0`. Then some
invertible `n` over `Ô` with `n - 1` raising the weights by at least `1` carries `G` to its part
on the entries with `w i + w j = 0`. -/
theorem exists_conjTranspose_mul_mul_eq_degreeComponent_of_isPrimitiveRoot
    {G : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)} (hG : G.IsHermitian)
    (hdet : IsUnit G.det) {ζ : E} (hζ : IsPrimitiveRoot ζ 7)
    {w : ι → ℤ} (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    ∃ n, IsUnit n ∧ RaisesDegree w 1 (n - 1) ∧ nᴴ * G * n = G.degreeComponent w (-w) 0 := by
  -- the Gauss period `a = -(ζ + ζ ^ 2 + ζ ^ 4)` has `a + conj a = 1`
  have ha := congrArg (algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (IsCMField.add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven hζ.toInteger_isPrimitiveRoot).1
  rw [map_add, map_one, ← IsCMField.star_algebraMap_integralAdeles] at ha
  exact exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one ha hG hdet hG_zero
    hG_inv_zero

end Matrix.IsHermitian
