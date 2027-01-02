/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Manin matrices

A matrix `M` over a noncommutative ring is a **Manin matrix** (`Matrix.IsManin`) if the entries of
each column commute and the cross commutators of every `2 × 2` submatrix agree:
`[Mᵢⱼ, Mₖₗ] = [Mₖⱼ, Mᵢₗ]`. These are the matrices of the linear coactions on the polynomial ring:
if `x₁, …, xₙ` are commuting variables which commute with the entries of `M`, then the elements
`∑ⱼ Mᵢⱼ xⱼ` commute with each other. Every matrix over a commutative ring is a Manin matrix.

The powers of a Manin matrix are not Manin matrices in general. But the sums over `a + b = N` of
the commutators of the entries of `M ^ a` and `M ^ b` satisfy the relations of a Manin matrix
(`Matrix.IsManin.sum_antidiagonal_pow_apply_mul_sub_mul`). In terms of a central variable `u`,
these are the coefficients of the relations for the inverse `∑ₐ uᵃ M ^ a` of the Manin matrix
`1 - u M`. The traces of the powers therefore satisfy
`∑ [(M ^ a)ᵢⱼ, tr M ^ b] = ∑ ∑ₚ [(M ^ a)ₚⱼ, (M ^ b)ᵢₚ]`
(`Matrix.IsManin.sum_antidiagonal_pow_apply_mul_trace_sub`), where the outer sums are over
`a + b = N`.

## Main definitions

* `Matrix.IsManin`: the predicate of being a Manin matrix.

## Main results

* `Matrix.IsManin.updateCol`, `Matrix.IsManin.scalar_add`: replacing a column by elements that
  commute with each other and with the other columns, or adding a scalar matrix that commutes with
  the entries, gives a Manin matrix.
* `Matrix.IsManin.isSymm_mul_transpose_mul`: a Manin matrix preserves symmetric tensors, that is
  `∑ⱼₗ Mᵢⱼ Mₖₗ sₗⱼ` is symmetric in `i, k` for every symmetric matrix `s`.
* `Matrix.IsManin.isSymm_sum_antidiagonal`: the sums over `a + b = N` of `M ^ a * (M ^ b * s)ᵀ`
  are symmetric for every symmetric matrix `s`.
* `Matrix.IsManin.sum_antidiagonal_pow_apply_mul_sub_mul`: the Manin relations for the sums over
  `a + b = N`.
* `Matrix.IsManin.sum_antidiagonal_pow_apply_mul_trace_sub`: the resulting relation for the traces
  of the powers.

## References

* A. Chervov, G. Falqui, *Manin matrices and Talalaev's formula*, J. Phys. A 41 (2008), 194006,
  for the definition and basic properties.
* A. Chervov, G. Falqui, V. Rubtsov, *Algebraic properties of Manin matrices 1*,
  Adv. in Appl. Math. 43 (2009), 239–315, for inverses of Manin matrices and Newton identities.
-/

public section

open Finset

namespace Matrix

variable {l m n o R S : Type*}

/-- A matrix `M` over a ring is a **Manin matrix** if the entries of each column commute with each
other and the cross commutators `[Mᵢⱼ, Mₖₗ]` and `[Mₖⱼ, Mᵢₗ]` agree. -/
structure IsManin [Ring R] (M : Matrix m n R) : Prop where
  /-- Entries in the same column commute. -/
  commute_col : ∀ i k j, Commute (M i j) (M k j)
  /-- The cross commutators of each `2 × 2` submatrix agree. -/
  cross : ∀ i j k l, M i j * M k l - M k l * M i j = M k j * M i l - M i l * M k j

/-- A matrix with pairwise-commuting entries is a Manin matrix. -/
theorem isManin_of_forall_commute [Ring R] {M : Matrix m n R}
    (hM : ∀ i j k l, Commute (M i j) (M k l)) : M.IsManin where
  commute_col i k j := hM i j k j
  cross i j k l := by rw [(hM i j k l).eq, (hM k j i l).eq, sub_self, sub_self]

/-- A matrix over a commutative ring is a Manin matrix. -/
theorem isManin_of_commRing [CommRing R] (M : Matrix m n R) : M.IsManin :=
  isManin_of_forall_commute fun _ _ _ _ ↦ Commute.all _ _

section Ring

variable [Ring R] {M : Matrix m n R}

/-- The image of a Manin matrix under a ring homomorphism is a Manin matrix. -/
theorem IsManin.map [Ring S] (hM : M.IsManin) (f : R →+* S) : (M.map f).IsManin where
  commute_col i k j := (hM.commute_col i k j).map f
  cross i j k l := by simpa using congrArg f (hM.cross i j k l)

/-- A submatrix of a Manin matrix, possibly with repeated rows and columns, is a Manin matrix. -/
theorem IsManin.submatrix (hM : M.IsManin) (f : l → m) (g : o → n) :
    (M.submatrix f g).IsManin where
  commute_col i k j := hM.commute_col (f i) (f k) (g j)
  cross i j k l := hM.cross (f i) (g j) (f k) (g l)

/-- Replacing a column of a Manin matrix by elements that commute with each other and with the
entries of the other columns gives a Manin matrix. -/
theorem IsManin.updateCol [DecidableEq n] (hM : M.IsManin) (j : n) {v : m → R}
    (hv : ∀ i i', Commute (v i) (v i')) (hvM : ∀ i i', ∀ l ≠ j, Commute (v i) (M i' l)) :
    (M.updateCol j v).IsManin where
  commute_col i i' l := by
    simp only [updateCol_apply]
    split_ifs
    exacts [hv _ _, hM.commute_col i i' l]
  cross i l i' l' := by
    simp only [updateCol_apply]
    split_ifs with hl hl' hl'
    · rw [(hv i i').eq, sub_self]
    · rw [(hvM i i' l' hl').eq, (hvM i' i l' hl').eq, sub_self, sub_self]
    · rw [(hvM i' i l hl).eq, (hvM i i' l hl).eq, sub_self, sub_self]
    · exact hM.cross i l i' l'

/-- Adding an element to the diagonal of a matrix does not change the commutator of two entries that
commute with this element. -/
theorem diagonal_const_add_apply_mul_sub_mul [DecidableEq n] {M : Matrix n n R} {c : R}
    {i j k l : n} (hij : Commute c (M i j)) (hkl : Commute c (M k l)) :
    letI N : Matrix n n R := diagonal (fun _ ↦ c) + M
    N i j * N k l - N k l * N i j = M i j * M k l - M k l * M i j := by
  have hd (i j : n) {x : R} (hx : Commute c x) : Commute (diagonal (fun _ ↦ c) i j) x := by
    rw [diagonal_apply]
    split_ifs
    exacts [hx, Commute.zero_left x]
  simp only [Matrix.add_apply, add_mul, mul_add, (hd i j hkl).eq, (hd k l hij).eq,
    (hd i j (hd k l (Commute.refl c)).symm).eq]
  abel

variable [Fintype n]

/-- Adding the scalar matrix of an element that commutes with the entries of a Manin matrix gives a
Manin matrix. -/
theorem IsManin.scalar_add [DecidableEq n] {M : Matrix n n R} (hM : M.IsManin) {c : R}
    (hc : ∀ i j, Commute c (M i j)) : (scalar n c + M).IsManin := by
  rw [scalar_apply]
  have hcomm (i j i' j' : n) := diagonal_const_add_apply_mul_sub_mul (hc i j) (hc i' j')
  exact ⟨fun i i' j ↦
      sub_eq_zero.1 ((hcomm i j i' j).trans (sub_eq_zero.2 (hM.commute_col i i' j))),
    fun i j i' j' ↦ by rw [hcomm, hcomm, hM.cross i j i' j']⟩

/-- A Manin matrix preserves symmetric tensors: if `s` is symmetric, then `∑ⱼₗ Mᵢⱼ Mₖₗ sₗⱼ` is
symmetric in `i` and `k`. -/
theorem IsManin.isSymm_mul_transpose_mul (hM : M.IsManin) {s : Matrix n n R} (hs : s.IsSymm) :
    (M * (M * s)ᵀ).IsSymm := by
  ext i k
  rw [transpose_apply, ← sub_eq_zero]
  have hentry (i k : m) : (M * (M * s)ᵀ) i k = ∑ p : n × n, M i p.1 * M k p.2 * s p.2 p.1 := by
    simp [Matrix.mul_apply, mul_sum, Fintype.sum_prod_type, mul_assoc]
  -- The difference pairs a tensor which is antisymmetric in the columns with the symmetric `s`.
  have hswap : (M * (M * s)ᵀ) k i = ∑ p : n × n, M k p.2 * M i p.1 * s p.2 p.1 := by
    rw [hentry, ← (Equiv.prodComm n n).sum_comp]
    exact sum_congr rfl fun p _ ↦ by simp [hs.apply p.2 p.1]
  rw [hswap, hentry, ← sum_sub_distrib]
  refine sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp h ↦ hp ?_)
    (fun _ _ ↦ mem_univ _) fun p _ ↦ p.swap_swap
  · have h := hM.cross i p.1 k p.2
    simp only [Prod.fst_swap, Prod.snd_swap, hs.apply p.2 p.1, ← sub_mul, ← add_mul]
    rw [show M k p.2 * M i p.1 - M i p.1 * M k p.2 +
        (M k p.1 * M i p.2 - M i p.2 * M k p.1) = 0 by rw [← h]; abel, zero_mul]
  · have h' : p.2 = p.1 := congrArg Prod.fst h
    rw [h', (hM.commute_col i k p.1).eq, sub_self]

end Ring

section Pow

variable [Ring R] [Fintype n] [DecidableEq n] {M : Matrix n n R}

/-- The complete homogeneous sums `∑_{a + b = N} M₁ᵃ M₂ᵇ` of a Manin matrix, where `M₁` and `M₂` act
on the two factors of a tensor, preserve symmetric tensors: if `s` is symmetric, then so is
`∑_{a + b = N} Mᵃ (Mᵇ s)ᵀ`. -/
theorem IsManin.isSymm_sum_antidiagonal (hM : M.IsManin) {s : Matrix n n R}
    (hs : s.IsSymm) (N : ℕ) :
    (∑ p ∈ antidiagonal N, M ^ p.1 * (M ^ p.2 * s)ᵀ).IsSymm := by
  set H : ℕ → Matrix n n R := fun N ↦ ∑ p ∈ antidiagonal N, M ^ p.1 * (M ^ p.2 * s)ᵀ with hH
  have hsucc (N : ℕ) : H (N + 1) = (M ^ (N + 1) * s)ᵀ + M * H N := by
    simp [hH, Nat.sum_antidiagonal_succ, pow_succ', mul_sum, Matrix.mul_assoc]
  -- With `x = M₁` and `y = M₂`, the sums satisfy `h_{N+2} = (x + y) h_{N+1} - y x h_N`.
  have hrec (N : ℕ) (h : (H (N + 1)).IsSymm) :
      H (N + 2) = M * H (N + 1) + (M * H (N + 1))ᵀ - (M * (M * H N)ᵀ)ᵀ := by
    have h1 : M * H (N + 1) = M ^ (N + 2) * s + M * (M * H N)ᵀ := by
      conv_lhs => rw [← h.eq, hsucc N]
      rw [transpose_add, transpose_transpose, Matrix.mul_add, ← Matrix.mul_assoc, ← pow_succ']
    rw [hsucc (N + 1)]
    nth_rw 3 [h1]
    rw [transpose_add]
    abel
  suffices h : (H N).IsSymm ∧ (H (N + 1)).IsSymm from h.1
  induction N with
  | zero =>
    have h0 : H 0 = s := by simp [hH, hs.eq]
    refine ⟨h0 ▸ hs, ?_⟩
    rw [hsucc, h0, zero_add, pow_one]
    exact isSymm_transpose_add_self _
  | succ N ih =>
    refine ⟨ih.2, ?_⟩
    rw [hrec N ih.2]
    exact (isSymm_add_transpose_self _).sub (hM.isSymm_mul_transpose_mul ih.1).transpose

/-- **The powers of a Manin matrix satisfy the Manin relations on average**: for each `N`, the sum
over `a + b = N` of the commutators `[(M ^ a)ᵢⱼ, (M ^ b)ₖₗ]` is symmetric in `i` and `k`. -/
theorem IsManin.sum_antidiagonal_pow_apply_mul_sub_mul (hM : M.IsManin) (N : ℕ) (i j k l : n) :
    ∑ p ∈ antidiagonal N, ((M ^ p.1) i j * (M ^ p.2) k l - (M ^ p.2) k l * (M ^ p.1) i j) =
      ∑ p ∈ antidiagonal N, ((M ^ p.1) k j * (M ^ p.2) i l - (M ^ p.2) i l * (M ^ p.1) k j) := by
  have hs : (single j l (1 : R) + single l j 1).IsSymm := by
    simpa using isSymm_add_transpose_self (single j l (1 : R))
  have h := (hM.isSymm_sum_antidiagonal hs N).apply i k
  have hentry (x y : Matrix n n R) (i k : n) :
      (x * (y * (single j l 1 + single l j 1))ᵀ : Matrix n n R) i k =
      x i l * y k j + x i j * y k l := by
    simp [Matrix.mul_apply, single_apply, mul_add, sum_add_distrib, ite_and]
  -- The commutators in question are the differences of the two sides of `h`, up to exchanging the
  -- two exponents.
  have hflip (i j k l : n) : ∑ p ∈ antidiagonal N, (M ^ p.2) k l * (M ^ p.1) i j =
      ∑ p ∈ antidiagonal N, (M ^ p.1) k l * (M ^ p.2) i j :=
    Nat.sum_antidiagonal_swap (f := fun p ↦ (M ^ p.1) k l * (M ^ p.2) i j)
  simp only [Matrix.sum_apply, hentry, sum_add_distrib] at h
  rw [sum_sub_distrib, sum_sub_distrib, hflip, hflip]
  linear_combination (norm := abel) -h

/-- The sum over `a + b = N` of the commutators `[(M ^ a)ᵢⱼ, (M ^ b)ₖⱼ]` of the powers of a Manin
matrix in a fixed column vanishes. -/
theorem IsManin.sum_antidiagonal_pow_apply_mul_sub_mul_eq_zero (hM : M.IsManin) (N : ℕ)
    (i j k : n) :
    ∑ p ∈ antidiagonal N, ((M ^ p.1) i j * (M ^ p.2) k j - (M ^ p.2) k j * (M ^ p.1) i j) = 0 := by
  have h := (hM.isSymm_sum_antidiagonal (isSymm_diagonal (Pi.single j 1)) N).apply k i
  have hentry (x y : Matrix n n R) (i k : n) :
      (x * (y * diagonal (Pi.single j 1))ᵀ : Matrix n n R) i k =
      x i j * y k j := by
    simp [Matrix.mul_apply, diagonal_apply, Pi.single_apply]
  simp only [Matrix.sum_apply, hentry] at h
  rw [sum_sub_distrib, sub_eq_zero, h]
  exact Nat.sum_antidiagonal_swap (f := fun p ↦ (M ^ p.2) k j * (M ^ p.1) i j)

/-- **Commutators with the traces of the powers of a Manin matrix**: summed over `a + b = N`, the
commutators `[(M ^ a)ᵢⱼ, tr (M ^ b)]` are the differences `∑ₖ (M ^ a)ₖⱼ (M ^ b)ᵢₖ - (M ^ N)ᵢⱼ`, that
is `∑ₖ [(M ^ a)ₖⱼ, (M ^ b)ᵢₖ]`. -/
theorem IsManin.sum_antidiagonal_pow_apply_mul_trace_sub (hM : M.IsManin) (N : ℕ) (i j : n) :
    ∑ p ∈ antidiagonal N, ((M ^ p.1) i j * trace (M ^ p.2) - trace (M ^ p.2) * (M ^ p.1) i j) =
      ∑ p ∈ antidiagonal N, (∑ k, (M ^ p.1) k j * (M ^ p.2) i k - (M ^ N) i j) := by
  have h := sum_congr rfl fun k (_ : k ∈ univ) ↦ hM.sum_antidiagonal_pow_apply_mul_sub_mul N i j k k
  rw [sum_comm, sum_comm (s := univ)] at h
  refine Eq.trans (sum_congr rfl fun p _ ↦ ?_) (h.trans (sum_congr rfl fun p hp ↦ ?_))
  · simp [trace, mul_sum, sum_mul]
  · rw [sum_sub_distrib, ← Matrix.mul_apply, ← pow_add, add_comm, mem_antidiagonal.1 hp]

end Pow

end Matrix
