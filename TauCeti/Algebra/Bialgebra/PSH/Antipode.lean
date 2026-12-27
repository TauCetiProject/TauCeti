/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.CanonicalSequence
public import TauCeti.Algebra.Bialgebra.PSH.Grading
public import TauCeti.Algebra.HopfAlgebra.ConnectedGraded

/-!
# The antipode of a PSH-algebra

A PSH-algebra `H` is a connected graded bialgebra for the grading by degree
(`TauCeti.PSHAlgebra.grading`). Hence the identity of `H` is invertible for the
convolution product, and `H` is a Hopf algebra whose antipode is that convolution inverse. As for
any bialgebra, an antipode is unique when it exists
(`HopfAlgebra.eq_antipode_of_convMul_id_eq_one`), so this is *the* Hopf algebra structure on `H`.

The antipode preserves degree. On the two canonical sequences `x` and `y` over a primitive basis
element it is `S xₙ = (-1)ⁿ yₙ`: both sides solve the triangular system `∑ᵢ₊ⱼ₌ₙ xᵢ wⱼ = ε(xₙ)`,
the antipode by the antipode axiom applied to `Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`, and `(-1)ⁿ yₙ` by the
alternating relation `∑ₖ (-1)ᵏ xₖ yₙ₋ₖ = 0`. For the symmetric functions this is the familiar
`S hₙ = (-1)ⁿ eₙ`.

## Main declarations

* `TauCeti.PSHAlgebra.hopfAlgebra`: the Hopf algebra structure on a PSH-algebra.
* `TauCeti.PSHAlgebra.antipode_mem_grading_piece`: the antipode preserves degree.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.antipode_basis_apply`: the antipode on the canonical
  sequences.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Definition 3.0.1
  Proposition 1.4.16 (connected graded bialgebras are Hopf algebras), and §2.4 (the antipode of
  the symmetric functions).
-/

public section

open Finset

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- `TauCeti.PSHAlgebra.isHomogeneous_comul`, in the form taken by the connected graded criteria of
`TauCeti.Algebra.HopfAlgebra.ConnectedGraded`. -/
private theorem isHomogeneous_comul_ofDecomposition :
    LinearMap.IsHomogeneous (Coalgebra.comul (R := ℤ) (A := H)) P.grading.piece
      ((InternalGrading.ofDecomposition P.grading.piece).tensorProduct
        (InternalGrading.ofDecomposition P.grading.piece)).piece 0 := by
  rw [InternalGrading.ofDecomposition_piece_eq]
  exact P.isHomogeneous_comul

/-- **A PSH-algebra is a Hopf algebra**, as any connected graded bialgebra is: its antipode is the
convolution inverse of the identity. An antipode is unique when it exists
(`HopfAlgebra.eq_antipode_of_convMul_id_eq_one`), so this is the only Hopf algebra structure on
the underlying bialgebra. -/
noncomputable abbrev hopfAlgebra : HopfAlgebra ℤ H :=
  -- The connected graded construction is stated over a ring; a semiring that is a `ℤ`-algebra is
  -- one.
  letI : Ring H := Algebra.semiringToRing ℤ
  -- An exposed body may refer to the private lemma only inside a proof.
  TauCeti.HopfAlgebra.ofConnectedGraded (by exact P.isHomogeneous_comul_ofDecomposition)
    P.algebraMap_grading_piece_zero_surjective

end PSHAlgebra

/-! ### PSH-algebras with a Hopf algebra structure -/

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [HopfAlgebra ℤ H] (P : PSHAlgebra H Ω)

/-- **The antipode of a PSH-algebra preserves degree.** -/
theorem antipode_mem_grading_piece {n : ℕ} {x : H} (hx : x ∈ P.grading.piece n) :
    HopfAlgebra.antipode ℤ x ∈ P.grading.piece n := by
  let : Ring H := Algebra.semiringToRing ℤ
  exact HopfAlgebra.antipode_mem P.isHomogeneous_comul_ofDecomposition
    P.algebraMap_grading_piece_zero_surjective hx

/-! ### The antipode on canonical sequences -/

namespace IsCanonicalSequence

variable {P} {ρ : Ω} {x y : ℕ → Ω}

/-- A sequence `w` in `H` is determined by its convolutions `∑ᵢ₊ⱼ₌ₙ xᵢ wⱼ` with a canonical
sequence `x`, since `x₀ = 1`. -/
private theorem eq_of_sum_antidiagonal_mul_eq (hx : P.IsCanonicalSequence ρ x) {w w' : ℕ → H}
    (h : ∀ n, ∑ p ∈ antidiagonal n, P.basis (x p.1) * w p.2 =
      ∑ p ∈ antidiagonal n, P.basis (x p.1) * w' p.2) (n : ℕ) : w n = w' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [hx.apply_zero, P.basis_one] using h 0
    | succ n =>
      -- Splitting off the term `x₀ wₙ₊₁ = wₙ₊₁`, the remaining terms agree by induction.
      have hn := h (n + 1)
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ,
        sum_congr rfl fun p hp => by rw [ih p.2 (by have := mem_antidiagonal.1 hp; omega)]]
        at hn
      simp only [hx.apply_zero, P.basis_one, one_mul] at hn
      let : Ring H := Algebra.semiringToRing ℤ
      exact add_right_cancel hn

/-- **The antipode on the canonical sequences**: if `x` and `y` are the two canonical sequences
over a primitive basis element, the antipode sends `xₙ` to `(-1)ⁿ yₙ`. -/
theorem antipode_basis_apply (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) (n : ℕ) :
    HopfAlgebra.antipode ℤ (P.basis (x n)) = (-1 : ℤ) ^ n • P.basis (y n) := by
  refine hx.eq_of_sum_antidiagonal_mul_eq (w := fun n => HopfAlgebra.antipode ℤ (P.basis (x n)))
    (w' := fun n => (-1 : ℤ) ^ n • P.basis (y n)) (fun n => ?_) n
  -- Both sums are `ε(xₙ)`: for the antipode by the antipode axiom applied to
  -- `Δ xₙ = ∑ᵢ₊ⱼ₌ₙ xᵢ ⊗ xⱼ`, and for `(-1)ʲ yⱼ` by the alternating relation.
  have hS := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℤ) (P.basis (x n))
  simp only [hx.comul_basis_apply hρ n, map_sum, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply] at hS
  rw [hS]
  obtain rfl | hn := eq_or_ne n 0
  · simp [hx.apply_zero, hy.apply_zero, P.basis_one]
  · -- `xₙ` has positive degree `n * deg ρ`, so `ε(xₙ) = 0`.
    have hdeg : 0 < P.deg (x n) := by
      rw [hx.deg_apply]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hn) (P.isPrimitiveElem_basis_iff.1 hρ).1
    have halt := congrArg ((-1 : ℤ) ^ n • ·)
      (hx.sum_antidiagonal_neg_one_pow_smul_mul_eq_zero hρ hy hxy hn)
    simp only [smul_zero, smul_sum] at halt
    rw [P.counit_basis_of_ne (P.deg_pos_iff.1 hdeg), map_zero, ← halt]
    refine sum_congr rfl fun p hp => ?_
    -- The signs combine as `(-1)ⁿ (-1)ⁱ = (-1)ʲ` for `i + j = n`.
    have hsign : (-1 : ℤ) ^ n * (-1) ^ p.1 = (-1) ^ p.2 := by
      rw [← mem_antidiagonal.1 hp, pow_add, mul_right_comm, ← pow_add,
        Even.neg_one_pow ⟨p.1, rfl⟩, one_mul]
    rw [mul_smul_comm, smul_smul, hsign]

end IsCanonicalSequence

end PSHAlgebra

end TauCeti
