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
import TauCeti.Algebra.CharP.Unipotent

/-!
# Unipotent matrix automorphisms

This file relates unipotence of the natural linear action of an invertible matrix to nilpotence
of the matrix obtained by subtracting the identity.

Over a field of exponential characteristic `p`, an `n × n` matrix `M` with `M ^ p ^ k = 1` is
unipotent: `(M - 1) ^ p ^ k = M ^ p ^ k - 1 = 0` by the Frobenius identity, and a nilpotent
`n × n` matrix over a field has characteristic polynomial `X ^ n`, so `(M - 1) ^ n = 0` by
Cayley–Hamilton. In
size two, a matrix `M` with `(M - 1) ^ 2 = 0` fixing the basis vector `eᵢ` is the transvection
`1 + c • E_{ij}` at the other index. Together these say that an element of order `p` of
`GL₂(K)` is conjugate to `!![1, c; 0, 1]` with `c ≠ 0`, which is how elements of order `p` are
recognised in Serre's analysis of the subgroups of `GL₂(𝔽_p)`.

## Main declarations

* `LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff` — a matrix acts unipotently exactly when
  subtracting the identity from the matrix gives a nilpotent matrix.
* `Matrix.sub_one_pow_card_eq_zero_of_pow_eq_one` — over a field of exponential characteristic
  `p`, a matrix whose `p ^ k`-th power is the identity is unipotent.
* `Matrix.GeneralLinearGroup.sub_one_pow_card_eq_zero_of_orderOf_eq` — over a field of
  exponential characteristic `p`, an invertible matrix of order `p` is unipotent.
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

/-- Over a field of exponential characteristic `p`, a square matrix `M` with `M ^ p ^ k = 1` is
unipotent: `(M - 1) ^ n = 0`, where `n` is the size of `M`. -/
theorem sub_one_pow_card_eq_zero_of_pow_eq_one (p : ℕ) [ExpChar K p] {k : ℕ}
    {M : Matrix n n K} (hM : M ^ p ^ k = 1) : (M - 1) ^ Fintype.card n = 0 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hchar : (M - 1).charpoly = Polynomial.X ^ Fintype.card n :=
    sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent
      (TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one hM)).eq_zero
  have h := aeval_self_charpoly (M - 1)
  rwa [hchar, map_pow, Polynomial.aeval_X] at h

/-- Over a field of exponential characteristic `p`, an invertible matrix `g` of order `p` is
unipotent: `(g - 1) ^ n = 0`, where `n` is the size of `g`. -/
theorem GeneralLinearGroup.sub_one_pow_card_eq_zero_of_orderOf_eq {p : ℕ} [ExpChar K p]
    {g : GL n K} (hg : orderOf g = p) : ((g : Matrix n n K) - 1) ^ Fintype.card n = 0 :=
  sub_one_pow_card_eq_zero_of_pow_eq_one p (k := 1) <| by
    rw [pow_one, ← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]

/-- A `2 × 2` matrix `M` over a field with `(M - 1) ^ 2 = 0` that fixes the basis vector `eᵢ` is
the transvection `1 + c • E_{ij}` at the other index `j`, where `c` is the `(i, j)` entry of
`M`. -/
theorem eq_transvection_of_sub_one_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) K}
    (hM : (M - 1) ^ 2 = 0) {i j : Fin 2} (hij : i ≠ j)
    (hi : M *ᵥ Pi.single i 1 = Pi.single i 1) : M = transvection i j (M i j) := by
  have hcol (k : Fin 2) : M k i = (Pi.single i (1 : K) : Fin 2 → K) k := by
    simpa using congrFun hi k
  -- The `(a, b)` entry of `(M - 1) ^ 2 = 0`.
  have hent (a b : Fin 2) : (M - 1) a 0 * (M - 1) 0 b + (M - 1) a 1 * (M - 1) 1 b = 0 := by
    rw [← Fin.sum_univ_two (fun c ↦ (M - 1) a c * (M - 1) c b), ← Matrix.mul_apply, ← sq, hM,
      Matrix.zero_apply]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp_all
  · have ha : M 0 0 = 1 := by rw [hcol 0, Pi.single_eq_same]
    have hc : M 1 0 = 0 := by rw [hcol 1, Pi.single_eq_of_ne one_ne_zero]
    have hd : M 1 1 = 1 := by
      have h := hent 1 1
      rwa [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, hc, one_apply_eq,
        one_apply_ne one_ne_zero, sub_zero, zero_mul, zero_add, mul_self_eq_zero, sub_eq_zero] at h
    ext a b
    fin_cases a <;> fin_cases b <;> simp [transvection, ha, hc, hd]
  · have hb : M 0 1 = 0 := by rw [hcol 0, Pi.single_eq_of_ne zero_ne_one]
    have hd : M 1 1 = 1 := by rw [hcol 1, Pi.single_eq_same]
    have ha : M 0 0 = 1 := by
      have h := hent 0 0
      rwa [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, hb, one_apply_eq,
        one_apply_ne zero_ne_one, sub_zero, zero_mul, add_zero, mul_self_eq_zero, sub_eq_zero] at h
    ext a b
    fin_cases a <;> fin_cases b <;> simp [transvection, ha, hb, hd]

end Matrix
