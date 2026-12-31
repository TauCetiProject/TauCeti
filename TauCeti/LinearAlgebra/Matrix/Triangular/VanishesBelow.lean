/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Matrices vanishing below a superdiagonal

A square matrix `M` indexed by `Fin n` vanishes strictly below its `r`-th superdiagonal when its
entries `M i j` with `j < i + r` are zero. For `r = 0` this says that `M` is upper triangular,
for `r = 1` that `M` is strictly upper triangular, and for `r ≥ n` it forces `M = 0`. These
conditions are closed under sums, differences and scalar multiples, so they cut out the support
submodules `N_r = Matrix.vanishesBelowSubmodule S r` of the matrices. Products add them: if `M`
vanishes below the `r`-th superdiagonal and `N` below the `s`-th, then `M * N` vanishes below the
`(r + s)`-th, so `N_r * N_s ≤ N_(r+s)` and `M ^ k` vanishes below the `(r * k)`-th. This is the
matrix calculation behind the lower central series of the upper-unitriangular groups and behind
the exponents of their superdiagonal subgroups.

The condition is the case of `Matrix.HasWeightShift` in which the index `i` has the weight `-i` and
the allowed shifts are `Set.Ici r`, and the closure properties follow from the general ones.

## Main declarations

* `Matrix.VanishesBelow`: a matrix vanishes strictly below its `r`-th superdiagonal.
* `Matrix.vanishesBelow_iff_hasWeightShift`: the condition as a weight shift.
* `Matrix.vanishesBelow_zero_iff`: vanishing below the `0`-th superdiagonal is being upper
  triangular.
* `Matrix.VanishesBelow.eq_zero`: vanishing below the `r`-th superdiagonal with `n ≤ r` forces
  the matrix to vanish.
* `Matrix.VanishesBelow.mul`: products add the number of forced zero superdiagonals, and
  `Matrix.VanishesBelow.mul_apply_eq_mul`: up to the `(r + s)`-th superdiagonal, an entry of
  the product is a single product of entries.
* `Matrix.VanishesBelow.pow`: the `k`-th power multiplies it by `k`.
* `Matrix.VanishesBelow.mul_isUpperTriangular`: right multiplication by an upper-triangular
  matrix preserves it.
* `Matrix.VanishesBelow.blockDiagonalPart`: the block-diagonal part of a matrix vanishing below
  a superdiagonal vanishes below it.
* `Matrix.vanishesBelowSubmodule`: the support submodule `N_r` of the matrices vanishing below
  the `r`-th superdiagonal, with `Matrix.vanishesBelowSubmodule_mul_le`
  (`N_r * N_s ≤ N_(r+s)`) and `Matrix.vanishesBelowSubmodule_eq_bot` (`N_r = 0` for `n ≤ r`).

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, §4, p. 13,
  for the support submodules.
-/

public section

namespace Matrix

universe u

variable {R : Type u} {n : ℕ}

section Zero

variable [Zero R]

/-- A matrix vanishes strictly below its `r`-th superdiagonal: its entries `M i j` with
`j < i + r` are zero. This is the calculation behind
`TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup`. -/
def VanishesBelow (r : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + r → M i j = 0

/-- Unfolding `VanishesBelow`. -/
theorem vanishesBelow_iff {r : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    VanishesBelow r M ↔ ∀ i j, j.val < i.val + r → M i j = 0 :=
  Iff.rfl

/-- Vanishing below the `r`-th superdiagonal means that the matrix shifts the weight `-i` of the
index `i` by at least `r`. -/
theorem vanishesBelow_iff_hasWeightShift {r : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    VanishesBelow r M ↔ HasWeightShift (fun i : Fin n ↦ -(i : ℤ)) (Set.Ici (r : ℤ)) M := by
  simp only [vanishesBelow_iff, hasWeightShift_iff, Set.mem_Ici]
  refine forall₂_congr fun i j ↦ ⟨fun h h0 ↦ ?_, fun h hj ↦ ?_⟩
  · by_contra hr
    exact h0 (h (by lia))
  · by_contra h0
    have := h h0
    lia

alias ⟨VanishesBelow.hasWeightShift, HasWeightShift.vanishesBelow⟩ :=
  vanishesBelow_iff_hasWeightShift

/-- An entry strictly below the `r`-th superdiagonal of a matrix vanishing there is zero. -/
theorem VanishesBelow.apply_eq_zero {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) {i j : Fin n} (hij : j.val < i.val + r) : M i j = 0 :=
  hM i j hij

/-- The zero matrix vanishes below every superdiagonal. -/
theorem VanishesBelow.zero (r : ℕ) :
    VanishesBelow (R := R) r (0 : Matrix (Fin n) (Fin n) R) :=
  (hasWeightShift_zero _ _).vanishesBelow

/-- Vanishing below the `s`-th superdiagonal implies vanishing below the `r`-th for `r ≤ s`. -/
theorem VanishesBelow.mono {r s : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow s M) (hrs : r ≤ s) : VanishesBelow r M :=
  (hM.hasWeightShift.mono (Set.Ici_subset_Ici.2 (Int.ofNat_le.2 hrs))).vanishesBelow

/-- Vanishing below the `0`-th superdiagonal means being upper triangular. -/
theorem vanishesBelow_zero_iff {M : Matrix (Fin n) (Fin n) R} :
    VanishesBelow 0 M ↔ M.IsUpperTriangular := by
  simp only [vanishesBelow_iff, Nat.add_zero, Matrix.IsUpperTriangular, Matrix.BlockTriangular,
    id, Fin.lt_def]

/-- A matrix vanishing below the `r`-th superdiagonal with `n ≤ r` is zero. -/
theorem VanishesBelow.eq_zero {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hnr : n ≤ r) : M = 0 := by
  ext i j
  exact hM i j (by omega)

/-- Scalar multiples preserve the number of forced zero superdiagonals. -/
theorem VanishesBelow.smul {S : Type*} [SMulZeroClass S R] {r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : VanishesBelow r M) (c : S) :
    VanishesBelow r (c • M) :=
  (hM.hasWeightShift.smul c).vanishesBelow

/-- The block-diagonal part of a matrix vanishing below a superdiagonal vanishes below it. -/
theorem VanishesBelow.blockDiagonalPart {α : Type*} [DecidableEq α] {r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : VanishesBelow r M) (b : Fin n → α) :
    VanishesBelow r (M.blockDiagonalPart b) := by
  intro i j hij
  simp [hM i j hij]

end Zero

/-- Sums preserve the number of forced zero superdiagonals. -/
theorem VanishesBelow.add [AddZeroClass R] {r : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow r N) :
    VanishesBelow r (M + N) :=
  (hM.hasWeightShift.add hN.hasWeightShift).vanishesBelow

/-- Negation preserves the number of forced zero superdiagonals. -/
theorem VanishesBelow.neg [NegZeroClass R] {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) : VanishesBelow r (-M) :=
  hM.hasWeightShift.neg.vanishesBelow

/-- Differences preserve the number of forced zero superdiagonals. -/
theorem VanishesBelow.sub [SubNegZeroMonoid R] {r : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow r N) :
    VanishesBelow r (M - N) :=
  (hM.hasWeightShift.sub hN.hasWeightShift).vanishesBelow

/-- Products add the number of forced zero superdiagonals. -/
theorem VanishesBelow.mul [NonUnitalNonAssocSemiring R] {r s : ℕ}
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow s N) :
    VanishesBelow (r + s) (M * N) :=
  ((hM.hasWeightShift.mul hN.hasWeightShift).mono
    (Nat.cast_add (R := ℤ) r s ▸ Set.Ici_add_Ici_subset _ _)).vanishesBelow

/-- If `M` vanishes below the `r`-th superdiagonal and `N` below the `s`-th, then up to the
`(r + s)`-th superdiagonal only the term of `(M * N) i j` through `k = i + r` can be nonzero. -/
theorem VanishesBelow.mul_apply_eq_mul [NonUnitalNonAssocSemiring R] {r s : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (hM : VanishesBelow r M) (hN : VanishesBelow s N)
    {i j k : Fin n} (hk : (k : ℕ) = i + r) (hj : (j : ℕ) ≤ i + r + s) :
    (M * N) i j = M i k * N k j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k]
  intro k' hk'
  have := Fin.val_ne_of_ne hk'
  by_cases hik : k'.val < i.val + r
  · rw [hM i k' hik, zero_mul]
  · rw [hN k' j (by omega), mul_zero]

/-- The identity matrix vanishes below the `0`-th superdiagonal. -/
theorem VanishesBelow.one [Zero R] [One R] :
    VanishesBelow 0 (1 : Matrix (Fin n) (Fin n) R) :=
  vanishesBelow_zero_iff.2 blockTriangular_one

/-- The `k`-th power of a matrix vanishing below the `r`-th superdiagonal vanishes below the
`(r * k)`-th. -/
theorem VanishesBelow.pow [Semiring R] {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (k : ℕ) : VanishesBelow (r * k) (M ^ k) := by
  induction k with
  | zero => simpa using VanishesBelow.one
  | succ k ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hM

/-- A power `M ^ k` of a matrix vanishing below the `r`-th superdiagonal is zero once
`n ≤ r * k`. -/
theorem VanishesBelow.pow_eq_zero [Semiring R] {r k : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hnrk : n ≤ r * k) : M ^ k = 0 :=
  (hM.pow k).eq_zero hnrk

/-- Right multiplication by an upper-triangular matrix preserves the number of forced zero
superdiagonals. -/
theorem VanishesBelow.mul_isUpperTriangular [NonUnitalNonAssocSemiring R] {r : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (hM : VanishesBelow r M)
    (hN : N.IsUpperTriangular) : VanishesBelow r (M * N) :=
  hM.mul (vanishesBelow_zero_iff.2 hN)

section Submodule

variable (S : Type*) [Semiring S] [AddCommMonoid R] [Module S R]

/-- The support submodule `N_r` of the matrices vanishing strictly below their `r`-th
superdiagonal, that is, of the `M` with `M i j = 0` whenever `j < i + r`. -/
def vanishesBelowSubmodule (r : ℕ) : Submodule S (Matrix (Fin n) (Fin n) R) where
  carrier := {M | VanishesBelow r M}
  add_mem' hM hN := hM.add hN
  zero_mem' := VanishesBelow.zero r
  smul_mem' c _ hM := hM.smul c

variable {S}

/-- Membership in the support submodule `N_r` is vanishing below the `r`-th superdiagonal. -/
@[simp]
theorem mem_vanishesBelowSubmodule {r : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M ∈ vanishesBelowSubmodule S r ↔ VanishesBelow r M :=
  Iff.rfl

/-- The support submodules decrease as more superdiagonals are forced to vanish. -/
theorem vanishesBelowSubmodule_antitone :
    Antitone (vanishesBelowSubmodule (R := R) (n := n) S) :=
  fun _ _ hrs _ hM ↦ VanishesBelow.mono hM hrs

/-- The support submodule `N_r` is zero for `n ≤ r`. -/
theorem vanishesBelowSubmodule_eq_bot {r : ℕ} (hnr : n ≤ r) :
    vanishesBelowSubmodule (R := R) (n := n) S r = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hM ↦ VanishesBelow.eq_zero hM hnr

end Submodule

/-- Products of support submodules add their indices: `N_r * N_s ≤ N_(r+s)`. -/
theorem vanishesBelowSubmodule_mul_le {S : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (r s : ℕ) :
    vanishesBelowSubmodule (R := R) (n := n) S r * vanishesBelowSubmodule S s ≤
      vanishesBelowSubmodule S (r + s) :=
  Submodule.mul_le.2 fun _ hM _ hN ↦ VanishesBelow.mul hM hN

end Matrix
