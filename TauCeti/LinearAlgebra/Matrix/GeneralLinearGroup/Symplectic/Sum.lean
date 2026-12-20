/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.LinearAlgebra.SymplecticGroup.Sum

/-!
# Direct sums in `TauCeti.GLSymplectic` and unitary/positive compatibility

The symplectic direct sum `Matrix.symplecticSum` of a matrix indexed by `n ⊕ n` and a matrix
indexed by `m ⊕ m` is defined in `TauCeti.LinearAlgebra.SymplecticGroup.Sum`, together with its
multiplicativity, trace, determinant, and membership in `Matrix.symplecticGroup`.

This file records the further structures needed by polar decompositions and the Maslov index:
`Matrix.symplecticSum` preserves unitary matrices (`Matrix.symplecticSum_mem_unitaryGroup`) and
positive semidefinite matrices (`Matrix.PosSemidef.symplecticSum`), intertwines complex
realification with block-diagonal matrices (`Matrix.realify_fromBlocks_zero`), and induces the
group homomorphism `TauCeti.GLSymplectic.sum : Sp(2n, R) × Sp(2m, R) →* Sp(2(n + m), R)`.

## Main definitions

* `TauCeti.GLSymplectic.sum`: the direct sum `Sp(2n, R) × Sp(2m, R) →* Sp(2(n + m), R)`.

## Main results

* `Matrix.symplecticSum_mem_unitaryGroup` and `Matrix.PosSemidef.symplecticSum`: the direct sum
  preserves unitary and positive semidefinite matrices.
* `Matrix.realify_fromBlocks_zero`: realification turns block-diagonal complex matrices into
  symplectic direct sums.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (the direct sum of
  symplectic matrices in Theorem 2.2.12).
-/

public section

namespace Matrix

variable {n m R : Type*}

/-- The direct sum of two unitary matrices is unitary. -/
theorem symplecticSum_mem_unitaryGroup [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing R] [StarRing R] {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R}
    (hA : A ∈ unitaryGroup (n ⊕ n) R) (hB : B ∈ unitaryGroup (m ⊕ m) R) :
    symplecticSum A B ∈ unitaryGroup ((n ⊕ m) ⊕ (n ⊕ m)) R := by
  rw [mem_unitaryGroup_iff] at hA hB ⊢
  rw [star_eq_conjTranspose, symplecticSum_conjTranspose, ← symplecticSum_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hA, hB, symplecticSum_one]

/-- The direct sum of two positive semidefinite matrices is positive semidefinite. -/
theorem PosSemidef.symplecticSum [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix (n ⊕ n) (n ⊕ n) R}
    {B : Matrix (m ⊕ m) (m ⊕ m) R} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.symplecticSum A B).PosSemidef := by
  rw [Matrix.symplecticSum_def, posSemidef_submatrix_equiv]
  refine ⟨hA.1.fromBlocks (by simp) hB.1, fun x ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ (a : (n ⊕ n) →₀ R) (b : (m ⊕ m) →₀ R), x = Finsupp.sumElim a b :=
    ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain x).symm⟩
  simpa [Finsupp.sum_sumElim, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Function.comp_def] using add_nonneg (hA.2 a) (hB.2 b)

/-- Realification turns a block-diagonal complex matrix into the symplectic direct sum of the
realifications of its blocks. -/
theorem realify_fromBlocks_zero {𝕜 : Type*} [RCLike 𝕜] (U : Matrix n n 𝕜) (V : Matrix m m 𝕜) :
    (fromBlocks U 0 0 V).realify = symplecticSum U.realify V.realify := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum_def, Equiv.sumSumSumComm]

end Matrix

namespace TauCeti.GLSymplectic

open Matrix

variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- The direct sum `Sp(2n, R) × Sp(2m, R) →* Sp(2(n + m), R)` of symplectic matrices, by
`Matrix.symplecticSum`. -/
def sum : GLSymplectic n R × GLSymplectic m R →* GLSymplectic (n ⊕ m) R where
  toFun p :=
    ⟨⟨symplecticSum (p.1 : GL (n ⊕ n) R) (p.2 : GL (m ⊕ m) R),
      symplecticSum ((p.1 : GL (n ⊕ n) R)⁻¹ : GL (n ⊕ n) R) ((p.2 : GL (m ⊕ m) R)⁻¹ : GL _ R),
      by rw [← symplecticSum_mul, Units.mul_inv, Units.mul_inv, symplecticSum_one],
      by rw [← symplecticSum_mul, Units.inv_mul, Units.inv_mul, symplecticSum_one]⟩,
      mem_iff_mem_symplecticGroup.2 (symplecticSum_mem_symplecticGroup_iff.2
        ⟨mem_iff_mem_symplecticGroup.1 p.1.property, mem_iff_mem_symplecticGroup.1 p.2.property⟩)⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' p q := Subtype.ext (Units.ext (by simp))

/-- The direct sum of symplectic matrices is their symplectic direct sum as matrices. -/
@[simp]
theorem coe_sum (A : GLSymplectic n R) (B : GLSymplectic m R) :
    ((sum (A, B) : GL ((n ⊕ m) ⊕ (n ⊕ m)) R) : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) _ R) =
      symplecticSum (A : GL (n ⊕ n) R) (B : GL (m ⊕ m) R) :=
  (rfl)

end TauCeti.GLSymplectic
