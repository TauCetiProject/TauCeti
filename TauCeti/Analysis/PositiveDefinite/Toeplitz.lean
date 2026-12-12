/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Toeplitz sections of positive-definite sequences

The Toeplitz section of an integer sequence `φ` has entry `φ (i - j)` for `i, j < n`.
A sequence is positive definite precisely when all its Toeplitz sections are positive
semidefinite. The converse uses translation invariance: every finite set of integer indices
fits, after translation, inside a sufficiently large section.

The leading principal submatrices are smaller sections, and equality of sections is exactly
agreement of the sequences at the indices `|k| < n`. These facts allow finite moment data to
be treated as matrices without choosing an extension of the data outside that interval.
-/

public section

open ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

/-- The `n × n` Toeplitz section of `φ`, with entry `φ (i - j)` in row `i`, column `j`.
The subtraction takes place in `ℤ`, including when `i < j`. -/
def toeplitzSection (φ : ℤ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ φ ((i : ℤ) - (j : ℤ))

/-- The entries of a Toeplitz section. -/
@[simp]
theorem toeplitzSection_apply (φ : ℤ → ℂ) (n : ℕ) (i j : Fin n) :
    toeplitzSection φ n i j = φ ((i : ℤ) - (j : ℤ)) := (rfl)

/-- A Toeplitz section is the principal submatrix of the integer difference kernel
on the first `n` nonnegative integers. -/
theorem toeplitzSection_eq_submatrix (φ : ℤ → ℂ) (n : ℕ) :
    toeplitzSection φ n =
      Matrix.submatrix (fun i j : ℤ ↦ φ (i - j)) (fun i : Fin n ↦ (i : ℤ))
        (fun i : Fin n ↦ (i : ℤ)) := (rfl)

/-- A leading principal submatrix of a Toeplitz section is a smaller section. -/
@[simp]
theorem toeplitzSection_submatrix_castLE (φ : ℤ → ℂ) {m n : ℕ} (h : m ≤ n) :
    (toeplitzSection φ n).submatrix (Fin.castLE h) (Fin.castLE h) =
      toeplitzSection φ m := by
  ext i j
  simp

/-- A Toeplitz section is Hermitian when the sequence is conjugate-symmetric,
`φ (-k) = conj (φ k)`, at the differences `|k| < n` that occur in the section. -/
theorem isHermitian_toeplitzSection {φ : ℤ → ℂ} {n : ℕ}
    (hφ : ∀ k : ℤ, |k| < n → φ (-k) = conj (φ k)) : (toeplitzSection φ n).IsHermitian := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have h := hφ ((j : ℤ) - (i : ℤ)) (abs_lt.mpr ⟨by omega, by omega⟩)
  rw [neg_sub] at h
  simp [h]

/-- Two Toeplitz sections agree exactly when their sequences agree on the differences
that occur in the section. This includes the empty section. -/
theorem toeplitzSection_eq_iff (φ ψ : ℤ → ℂ) (n : ℕ) :
    toeplitzSection φ n = toeplitzSection ψ n ↔
      ∀ k : ℤ, |k| < (n : ℤ) → φ k = ψ k := by
  constructor
  · intro h k hk
    have hbounds := abs_lt.mp hk
    by_cases hnonneg : 0 ≤ k
    · let i : Fin n := ⟨k.toNat, by omega⟩
      have hi : (i : ℤ) = k := Int.toNat_of_nonneg hnonneg
      have h0 : 0 < n := by omega
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i ⟨0, h0⟩) h
      simpa [hi] using he
    · let j : Fin n := ⟨(-k).toNat, by omega⟩
      have hj : (j : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h0 : 0 < n := by omega
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A ⟨0, h0⟩ j) h
      simpa [hj] using he
  · intro h
    ext i j
    exact h _ (abs_lt.mpr (by constructor <;> omega))

/-- Every Toeplitz section of a positive-definite sequence is positive semidefinite. -/
theorem IsPositiveDefiniteSub.posSemidef_toeplitzSection {φ : ℤ → ℂ}
    (hφ : IsPositiveDefiniteSub φ) (n : ℕ) : (toeplitzSection φ n).PosSemidef := by
  rw [toeplitzSection_eq_submatrix]
  exact hφ.posSemidef.submatrix fun i : Fin n ↦ (i : ℤ)

/-- An integer sequence is positive definite if and only if every finite Toeplitz section
is positive semidefinite. No conjugate-symmetry hypothesis is needed. -/
theorem isPositiveDefiniteSub_iff_forall_posSemidef_toeplitzSection (φ : ℤ → ℂ) :
    IsPositiveDefiniteSub φ ↔ ∀ n, (toeplitzSection φ n).PosSemidef := by
  refine ⟨fun hφ ↦ hφ.posSemidef_toeplitzSection, fun h ↦ ?_⟩
  apply isPositiveDefiniteSub_iff_posSemidef.mpr
  apply Matrix.posSemidef_iff_submatrix_finset.mpr
  intro s
  obtain ⟨a, ha⟩ := s.finite_toSet.bddBelow
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  let n := (b - a).toNat + 1
  let f : s → Fin n := fun x ↦ ⟨(x.val - a).toNat, by
    have := ha x.property
    have := hb x.property
    dsimp [n]
    omega⟩
  have hf (x : s) : (f x : ℤ) = x.val - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (ha x.property))
  have heq : (toeplitzSection φ n).submatrix f f =
      Matrix.submatrix (fun i j : ℤ ↦ φ (i - j)) Subtype.val Subtype.val := by
    ext i j
    simp only [Matrix.submatrix_apply, toeplitzSection_apply, hf]
    congr 1
    omega
  exact heq ▸ (h n).submatrix f

end TauCeti
