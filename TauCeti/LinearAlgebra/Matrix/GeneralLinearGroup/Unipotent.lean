/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Unipotent matrix automorphisms

This file relates unipotence of the natural linear action of an invertible matrix to nilpotence
of the matrix obtained by subtracting the identity.

Over a field of characteristic `p`, an `n × n` matrix `M` with `M ^ p ^ k = 1` is unipotent:
`(M - 1) ^ p ^ k = M ^ p ^ k - 1 = 0` by the Frobenius identity, and a nilpotent `n × n` matrix
over a field has characteristic polynomial `X ^ n`, so `(M - 1) ^ n = 0` by Cayley–Hamilton. In
size two, a matrix `M` with `(M - 1) ^ 2 = 0` fixing the basis vector `eᵢ` is the transvection
`1 + c • E_{ij}` at the other index. Together these say that an element of order `p` of
`GL₂(K)` is conjugate to `!![1, c; 0, 1]` with `c ≠ 0`, which is how elements of order `p` are
recognised in Serre's analysis of the subgroups of `GL₂(𝔽_p)`.

## Main declarations

* `LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff` — a matrix acts unipotently exactly when
  subtracting the identity from the matrix gives a nilpotent matrix.
* `Matrix.sub_one_pow_card_eq_zero_of_pow_eq_one` — over a field of characteristic `p`, a matrix
  whose `p ^ k`-th power is the identity is unipotent.
* `Matrix.eq_transvection_of_sub_one_sq_eq_zero` — a `2 × 2` unipotent matrix fixing `eᵢ` is the
  transvection at `(i, j)` given by its `(i, j)` entry.
-/

public section

namespace LinearMap.GeneralLinearGroup

universe u

/-- An element of the general linear group is unipotent in its natural representation exactly
when subtracting the identity from its underlying matrix gives a nilpotent matrix. -/
theorem isUnipotent_toLin_iff
    (m : Type*) [Fintype m] [DecidableEq m] (R : Type u) [CommRing R] (g : GL m R) :
    IsUnipotent (Matrix.GeneralLinearGroup.toLin g) ↔
      _root_.IsNilpotent ((g : Matrix m m R) - 1) := by
  rw [isUnipotent_def, ← Matrix.isNilpotent_mulVecLin_iff]
  congr! 1
  ext v
  simp [Matrix.GeneralLinearGroup.coe_toLin]

end LinearMap.GeneralLinearGroup

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Over a field of characteristic `p`, a square matrix `M` with `M ^ p ^ k = 1` is unipotent:
`(M - 1) ^ n = 0`, where `n` is the size of `M`. -/
theorem sub_one_pow_card_eq_zero_of_pow_eq_one (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ}
    {M : Matrix n n K} (hM : M ^ p ^ k = 1) : (M - 1) ^ Fintype.card n = 0 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hnil : IsNilpotent (M - 1) :=
    ⟨p ^ k, by rw [sub_pow_char_pow_of_commute p k (Commute.one_right M), hM, one_pow,
      sub_self]⟩
  have hchar : (M - 1).charpoly = Polynomial.X ^ Fintype.card n :=
    sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h := aeval_self_charpoly (M - 1)
  rwa [hchar, map_pow, Polynomial.aeval_X] at h

/-- A `2 × 2` matrix `M` over a field with `(M - 1) ^ 2 = 0` that fixes the basis vector `eᵢ` is
the transvection `1 + c • E_{ij}` at the other index `j`, where `c` is the `(i, j)` entry of
`M`. -/
theorem eq_transvection_of_sub_one_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) K}
    (hM : (M - 1) ^ 2 = 0) {i j : Fin 2} (hij : i ≠ j)
    (hi : M *ᵥ Pi.single i 1 = Pi.single i 1) : M = transvection i j (M i j) := by
  have hcol (k : Fin 2) : M k i = (Pi.single i (1 : K) : Fin 2 → K) k := by
    simpa using congrFun hi k
  have h00 : (M 0 0 - 1) * (M 0 0 - 1) + M 0 1 * M 1 0 = 0 := by
    have h := congrArg (fun A ↦ A 0 0) hM
    simp only [sq] at h
    rw [Matrix.mul_apply] at h
    simpa [Fin.sum_univ_two] using h
  have h11 : M 1 0 * M 0 1 + (M 1 1 - 1) * (M 1 1 - 1) = 0 := by
    have h := congrArg (fun A ↦ A 1 1) hM
    simp only [sq] at h
    rw [Matrix.mul_apply] at h
    simpa [Fin.sum_univ_two] using h
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have ha := hcol 0
    have hc := hcol 1
    simp at ha hc
    simp only [hc, zero_mul, zero_add, mul_self_eq_zero, sub_eq_zero] at h11
    ext a b
    fin_cases a <;> fin_cases b <;> simp [transvection, ha, hc, h11]
  · have hb := hcol 0
    have hd := hcol 1
    simp at hb hd
    simp only [hb, zero_mul, add_zero, mul_self_eq_zero, sub_eq_zero] at h00
    ext a b
    fin_cases a <;> fin_cases b <;> simp [transvection, hb, hd, h00]
  · exact absurd rfl hij

end Matrix
