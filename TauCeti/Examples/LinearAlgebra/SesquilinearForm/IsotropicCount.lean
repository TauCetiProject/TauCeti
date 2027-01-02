/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Antidiagonal
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.IsotropicCount

/-!
# Checks for the antidiagonal hermitian form and its isotropic subspaces

* On the antidiagonal hermitian space, `e i` and `e (N - 1 - i)` form a hyperbolic pair, the middle
  vector of an odd-dimensional space has norm one, and exchanging the arguments conjugates the
  value.
* Over a field with `q²` elements, with the involution `x ↦ x ^ q`: the zero space has one isotropic
  subspace, a hermitian plane has `q + 1` isotropic lines, a hermitian space of dimension three has
  `q³ + 1` isotropic lines, and there is no isotropic subspace above half the dimension.
-/

public section

open Module

namespace TauCeti.IsotropicCountExamples

open SignedHermitianSpace

section Form

variable {K : Type*} [CommRing K] (σ : K →+* K) [RingHomInvPair σ σ]

/-- In dimension two, the basis vectors form a hyperbolic pair: they are isotropic and pair to
`1`. -/
example : (antidiagonal σ 2).form (Pi.single 0 1) (Pi.single 0 1) = 0 ∧
    (antidiagonal σ 2).form (Pi.single 1 1) (Pi.single 1 1) = 0 ∧
    (antidiagonal σ 2).form (Pi.single 0 1) (Pi.single 1 1) = 1 := by
  simp

/-- In dimension `2 k + 1`, the middle basis vector has norm one. -/
example (k : ℕ) : (antidiagonal σ (2 * k + 1)).form (Pi.single ⟨k, by omega⟩ 1)
    (Pi.single ⟨k, by omega⟩ 1) = 1 := by
  rw [antidiagonal_form_single_single, map_one, one_mul, ite_eq_left]
  ext
  simp only [Fin.val_rev]
  omega

/-- Exchanging the arguments conjugates the value. -/
example (N : ℕ) (x y : Fin N → K) :
    (antidiagonal σ N).form y x = σ ((antidiagonal σ N).form x y) := by
  rw [(antidiagonal σ N).form_swap x y, one_smul]

end Form

section Count

variable {E : Type*} [Field E] {σ : E →+* E} [RingHomInvPair σ σ] {q : ℕ}
  (hE : Nat.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q)

include hE hσ

/-- The zero space has one isotropic subspace. -/
example : Nat.card {W : Submodule E (Fin 0 → E) // finrank E W = 0 ∧
    W ≤ W.orthogonalBilin (antidiagonal σ 0).form} = 1 :=
  (antidiagonal σ 0).natCard_isotropic_of_finrank_eq_two_mul hE hσ (k := 0) (by simp)

/-- A hermitian plane has `q + 1` isotropic lines. -/
example : Nat.card {W : Submodule E (Fin 2 → E) // finrank E W = 1 ∧
    W ≤ W.orthogonalBilin (antidiagonal σ 2).form} = q + 1 := by
  simpa using (antidiagonal σ 2).natCard_isotropic_of_finrank_eq_two_mul hE hσ (k := 1) (by simp)

/-- A hermitian space of dimension three has `q³ + 1` isotropic lines. -/
example : Nat.card {W : Submodule E (Fin 3 → E) // finrank E W = 1 ∧
    W ≤ W.orthogonalBilin (antidiagonal σ 3).form} = q ^ 3 + 1 := by
  simpa using (antidiagonal σ 3).natCard_isotropic_of_finrank_eq_two_mul_add_one hE hσ (k := 1)
    (by simp)

omit hE hσ in
/-- There is no isotropic plane in dimension three. -/
example : Nat.card {W : Submodule E (Fin 3 → E) // finrank E W = 2 ∧
    W ≤ W.orthogonalBilin (antidiagonal σ 3).form} = 0 := by
  refine Nat.card_eq_zero.2 (.inl ⟨fun W ↦ ?_⟩)
  have h := (antidiagonal σ 3).two_mul_finrank_le_of_le_orthogonalBilin W.property.2
  simp [W.property.1] at h

end Count

end TauCeti.IsotropicCountExamples
