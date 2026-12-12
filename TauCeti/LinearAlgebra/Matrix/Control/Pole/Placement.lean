/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.FiniteType

/-!
# Ackermann's formula and single-input pole placement

Let `A : Matrix n n R` be a state matrix and `b : n → R` an input vector over a commutative ring
`R`, and write `N = Fintype.card n`. A state feedback `u = f ⬝ᵥ x` changes the system matrix to
`A + vecMulVec b f`. Let `q : n → R` satisfy `q ⬝ᵥ A ^ j b = 0` for `j + 1 < N` and
`q ⬝ᵥ A ^ (N - 1) b = 1`. Ackermann's formula says that for every monic `χ` of degree `N` the
row `f = -(q ᵥ* χ(A))` gives `charpoly (A + vecMulVec b f) = χ`.

The proof needs no inverse. Under this hypothesis on `q`, for every row `f`, the rows
`q ᵥ* (A + vecMulVec b f) ^ j` and `q ᵥ* A ^ j` agree for `j < N`, and differ by `f` for `j = N`.
So for a polynomial `p` of degree at most `N`, the row `q ᵥ* p(A + vecMulVec b f)` is
`q ᵥ* p(A) + p.coeff N • f`. The rows `q ᵥ* A ^ j`, `j < N`, are linearly independent: a
nonzero `p` of degree less than `N` has `q ⬝ᵥ (p(A) A ^ (N - 1 - deg p) b)` equal to the
leading coefficient of `p`. With the Cayley-Hamilton theorem this identifies the characteristic
polynomial. The comparison lemmas for powers hold over a semiring, their column forms (comparing
`(A + vecMulVec b q) ^ j *ᵥ x` with `A ^ j *ᵥ x`, as used for Heymann's lemma) and those for
polynomials over a commutative semiring, and the statements about characteristic polynomials and
controllability over a commutative ring.

When the pair `(A, b)` is controllable, the vectors `A ^ j b`, `j < N`, form a basis of `n → R`,
and the last vector of the dual basis is such a `q`. This gives single-input pole placement: every
monic polynomial of degree `N` is the characteristic polynomial of `A + vecMulVec b f` for exactly
one row `f`.

## Main statements

* `Matrix.add_vecMulVec_pow_mulVec`, `Matrix.add_vecMulVec_pow_succ_mulVec`: if
  `q ⬝ᵥ A ^ i x = 0` for `i < j`, then `(A + vecMulVec b q) ^ j *ᵥ x = A ^ j *ᵥ x`, and the next
  power differs by `(q ⬝ᵥ A ^ j x) • b`.
* `Matrix.vecMul_aeval_add_vecMulVec`: `q ᵥ* p(A + vecMulVec b f)` in terms of `q ᵥ* p(A)`.
* `Matrix.eq_zero_of_vecMul_aeval_eq_zero`: if `q ⬝ᵥ A ^ i b = 0` for `i < d` and
  `q ⬝ᵥ A ^ d b` is right regular, the rows `q ᵥ* A ^ j`, `j ≤ d`, are linearly independent.
* `Matrix.vecMul_aeval_charpoly_add_vecMulVec`: `q ᵥ* χ(A) = -f` for the characteristic
  polynomial `χ` of `A + vecMulVec b f`.
* `Matrix.charpoly_add_vecMulVec_neg_vecMul_aeval`: Ackermann's formula.
* `Matrix.charpoly_add_vecMulVec_eq_iff`: under the same hypothesis on `q`, the row
  `-(q ᵥ* χ(A))` is the only row that gives the characteristic polynomial `χ`.
* `Matrix.IsControllable.exists_dotProduct_pow_mulVec_eq`: a controllable single-input pair has
  a row `q` as in Ackermann's formula.
* `Matrix.existsUnique_charpoly_add_vecMulVec`: single-input pole placement.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Exercise 5.1.12 (p. 188), Proposition 5.1.7 (p. 185) and the
  proof of Theorem 13 (pp. 186-187).
-/

public section

open Polynomial Module

namespace Matrix

variable {R : Type*} {n : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable [Semiring R] {A : Matrix n n R} {b q f : n → R}

/-- One step of the comparison of `q ᵥ* (A + vecMulVec b f) ^ j` with `q ᵥ* A ^ j`. -/
private theorem vecMul_add_vecMulVec_pow_succ_of_eq {j : ℕ}
    (h : q ᵥ* (A + vecMulVec b f) ^ j = q ᵥ* A ^ j) :
    q ᵥ* (A + vecMulVec b f) ^ (j + 1) = q ᵥ* A ^ (j + 1) + (q ⬝ᵥ (A ^ j *ᵥ b)) • f := by
  rw [pow_succ (A + vecMulVec b f), ← vecMul_vecMul, h, vecMul_add, vecMul_vecMulVec,
    vecMul_vecMul, ← pow_succ, dotProduct_mulVec]

/-- If `q ⬝ᵥ A ^ i b = 0` for `i < j`, then the feedback `vecMulVec b f` does not change the row
`q ᵥ* A ^ j`. -/
theorem vecMul_add_vecMulVec_pow {j : ℕ} (h : ∀ i < j, q ⬝ᵥ (A ^ i *ᵥ b) = 0) :
    q ᵥ* (A + vecMulVec b f) ^ j = q ᵥ* A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [vecMul_add_vecMulVec_pow_succ_of_eq (ih fun i hi => h i (by omega)), h j (by omega),
      zero_smul, add_zero]

/-- If `q ⬝ᵥ A ^ i b = 0` for `i < j`, then the feedback `vecMulVec b f` changes the row
`q ᵥ* A ^ (j + 1)` by `(q ⬝ᵥ A ^ j b) • f`. -/
theorem vecMul_add_vecMulVec_pow_succ {j : ℕ} (h : ∀ i < j, q ⬝ᵥ (A ^ i *ᵥ b) = 0) :
    q ᵥ* (A + vecMulVec b f) ^ (j + 1) = q ᵥ* A ^ (j + 1) + (q ⬝ᵥ (A ^ j *ᵥ b)) • f :=
  vecMul_add_vecMulVec_pow_succ_of_eq (vecMul_add_vecMulVec_pow h)

/-- The hypothesis of Ackermann's formula on `q`, for a nonempty state space, in the form that
the lemmas below use. -/
private theorem exists_card_eq_succ_of_dotProduct_pow_mulVec_eq [Nonempty n]
    (hq : ∀ j < Fintype.card n,
      q ⬝ᵥ (A ^ j *ᵥ b) = if j + 1 = Fintype.card n then 1 else 0) :
    ∃ d, Fintype.card n = d + 1 ∧ (∀ i < d, q ⬝ᵥ (A ^ i *ᵥ b) = 0) ∧
      q ⬝ᵥ (A ^ d *ᵥ b) = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := n))
  exact ⟨d, hd, fun i hi => by simpa [hd, show i ≠ d by omega] using hq i (by omega),
    by simpa [hd] using hq d (by omega)⟩

end Semiring

section CommSemiring

variable [CommSemiring R] {A : Matrix n n R} {b q f : n → R}

/-- One step of the comparison of `(A + vecMulVec b q) ^ j *ᵥ x` with `A ^ j *ᵥ x`. -/
private theorem add_vecMulVec_pow_succ_mulVec_of_eq {x : n → R} {j : ℕ}
    (h : (A + vecMulVec b q) ^ j *ᵥ x = A ^ j *ᵥ x) :
    (A + vecMulVec b q) ^ (j + 1) *ᵥ x = A ^ (j + 1) *ᵥ x + (q ⬝ᵥ (A ^ j *ᵥ x)) • b := by
  rw [pow_succ', ← mulVec_mulVec, h, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    mulVec_mulVec, ← pow_succ']

/-- The column form of `Matrix.vecMul_add_vecMulVec_pow`: if `q ⬝ᵥ A ^ i x = 0` for `i < j`, then
the rank-one perturbation `vecMulVec b q` does not change the vector `A ^ j *ᵥ x`. -/
theorem add_vecMulVec_pow_mulVec {x : n → R} {j : ℕ} (h : ∀ i < j, q ⬝ᵥ (A ^ i *ᵥ x) = 0) :
    (A + vecMulVec b q) ^ j *ᵥ x = A ^ j *ᵥ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [add_vecMulVec_pow_succ_mulVec_of_eq (ih fun i hi => h i (by omega)), h j (by omega),
      zero_smul, add_zero]

/-- The column form of `Matrix.vecMul_add_vecMulVec_pow_succ`: if `q ⬝ᵥ A ^ i x = 0` for `i < j`,
then the rank-one perturbation `vecMulVec b q` changes the vector `A ^ (j + 1) *ᵥ x` by
`(q ⬝ᵥ A ^ j x) • b`. -/
theorem add_vecMulVec_pow_succ_mulVec {x : n → R} {j : ℕ}
    (h : ∀ i < j, q ⬝ᵥ (A ^ i *ᵥ x) = 0) :
    (A + vecMulVec b q) ^ (j + 1) *ᵥ x = A ^ (j + 1) *ᵥ x + (q ⬝ᵥ (A ^ j *ᵥ x)) • b :=
  add_vecMulVec_pow_succ_mulVec_of_eq (add_vecMulVec_pow_mulVec h)

/-- If `q ⬝ᵥ A ^ i b = 0` for `i < d`, then for every polynomial `p` of degree at most `d + 1`
the feedback `vecMulVec b f` changes the row `q ᵥ* p(A)` by
`(p.coeff (d + 1) * (q ⬝ᵥ A ^ d b)) • f`. -/
theorem vecMul_aeval_add_vecMulVec {d : ℕ} (h : ∀ i < d, q ⬝ᵥ (A ^ i *ᵥ b) = 0) {p : R[X]}
    (hp : p.natDegree ≤ d + 1) :
    q ᵥ* aeval (A + vecMulVec b f) p =
      q ᵥ* aeval A p + (p.coeff (d + 1) * (q ⬝ᵥ (A ^ d *ᵥ b))) • f := by
  have hlt : p.natDegree < d + 1 + 1 := by omega
  rw [aeval_eq_sum_range' hlt, aeval_eq_sum_range' hlt]
  simp only [Finset.sum_range_succ _ (d + 1), vecMul_add, vecMul_sum, vecMul_smul]
  rw [vecMul_add_vecMulVec_pow_succ h, Finset.sum_congr rfl fun i hi => congrArg (p.coeff i • ·)
      (vecMul_add_vecMulVec_pow (f := f) fun k hk => h k (by rw [Finset.mem_range] at hi; omega)),
    smul_add, smul_smul, add_assoc]

/-- If `q ⬝ᵥ A ^ i b = 0` for `i < d`, then for every polynomial `p` of degree at most `d`,
`q ⬝ᵥ p(A) b = p.coeff d * (q ⬝ᵥ A ^ d b)`. -/
theorem dotProduct_aeval_mulVec {d : ℕ} (h : ∀ i < d, q ⬝ᵥ (A ^ i *ᵥ b) = 0) {p : R[X]}
    (hp : p.natDegree ≤ d) :
    q ⬝ᵥ (aeval A p *ᵥ b) = p.coeff d * (q ⬝ᵥ (A ^ d *ᵥ b)) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), sum_mulVec, dotProduct_sum,
    Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_, zero_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  rw [smul_mulVec, dotProduct_smul, h i (Finset.mem_range.1 hi), smul_zero]

/-- Linear independence of the rows `q ᵥ* A ^ j`, `j ≤ d`, in polynomial form: if
`q ⬝ᵥ A ^ i b = 0` for `i < d` and `q ⬝ᵥ A ^ d b` is right regular, then a polynomial `p` of
degree at most `d` with `q ᵥ* p(A) = 0` is zero. -/
theorem eq_zero_of_vecMul_aeval_eq_zero {d : ℕ} (h : ∀ i < d, q ⬝ᵥ (A ^ i *ᵥ b) = 0)
    (hd : IsRightRegular (q ⬝ᵥ (A ^ d *ᵥ b))) {p : R[X]} (hp : p.natDegree ≤ d)
    (hpq : q ᵥ* aeval A p = 0) : p = 0 := by
  nontriviality R
  by_contra hp0
  -- Pair `q ᵥ* p(A)` with `A ^ (d - deg p) b`: the result is the leading coefficient of `p`.
  have hc : (p * X ^ (d - p.natDegree)).coeff d = p.leadingCoeff := by
    simpa [Nat.add_sub_cancel' hp] using coeff_mul_X_pow p (d - p.natDegree) p.natDegree
  have hpair := dotProduct_aeval_mulVec (b := b) h (p := p * X ^ (d - p.natDegree))
    (by rw [natDegree_mul_X_pow _ hp0]; omega)
  rw [map_mul, map_pow, aeval_X, ← mulVec_mulVec, dotProduct_mulVec, hpq, zero_dotProduct, hc]
    at hpair
  exact hp0 (leadingCoeff_eq_zero.1 (hd.mul_right_eq_zero_iff.1 hpair.symm))

end CommSemiring

section CommRing

variable [CommRing R] {A : Matrix n n R} {b q f : n → R}

/-- Under the hypothesis of Ackermann's formula on `q`, the Cayley-Hamilton theorem for the
closed loop `A + vecMulVec b f` gives `q ᵥ* χ(A) = -f`, where `χ` is the characteristic
polynomial of the closed loop. -/
theorem vecMul_aeval_charpoly_add_vecMulVec
    (hq : ∀ j < Fintype.card n,
      q ⬝ᵥ (A ^ j *ᵥ b) = if j + 1 = Fintype.card n then 1 else 0) :
    q ᵥ* aeval A (A + vecMulVec b f).charpoly = -f := by
  nontriviality R
  cases isEmpty_or_nonempty n with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    obtain ⟨d, hd, hlt, hone⟩ := exists_card_eq_succ_of_dotProduct_pow_mulVec_eq hq
    have hcomp := vecMul_aeval_add_vecMulVec (f := f) hlt (p := (A + vecMulVec b f).charpoly)
      (by rw [charpoly_natDegree_eq_dim, hd])
    rw [aeval_self_charpoly, vecMul_zero, ← hd, ← charpoly_natDegree_eq_dim (A + vecMulVec b f),
      (charpoly_monic _).coeff_natDegree, hone, one_mul, one_smul] at hcomp
    exact eq_neg_of_add_eq_zero_left hcomp.symm

/-- **Ackermann's formula**, without inverses. Let `q ⬝ᵥ A ^ j b = 0` for `j + 1 < N` and
`q ⬝ᵥ A ^ (N - 1) b = 1`, where `N = Fintype.card n`. Then for every monic `χ` of degree `N` the
feedback row `f = -(q ᵥ* χ(A))` gives `charpoly (A + vecMulVec b f) = χ`. -/
theorem charpoly_add_vecMulVec_neg_vecMul_aeval (A : Matrix n n R) (b q : n → R)
    (hq : ∀ j < Fintype.card n,
      q ⬝ᵥ (A ^ j *ᵥ b) = if j + 1 = Fintype.card n then 1 else 0)
    (χ : R[X]) (hχ : χ.Monic) (hdeg : χ.natDegree = Fintype.card n) :
    (A + vecMulVec b (-(q ᵥ* aeval A χ))).charpoly = χ := by
  nontriviality R
  cases isEmpty_or_nonempty n with
  | inl _ => rw [charpoly_isEmpty, eq_one_of_monic_natDegree_zero hχ (by simpa using hdeg)]
  | inr _ =>
    obtain ⟨d, hd, hlt, hone⟩ := exists_card_eq_succ_of_dotProduct_pow_mulVec_eq hq
    have hχ' : (A + vecMulVec b (-(q ᵥ* aeval A χ))).charpoly.IsMonicOfDegree (d + 1) :=
      ⟨by rw [charpoly_natDegree_eq_dim, hd], charpoly_monic _⟩
    -- The difference of the two polynomials has degree at most `d` and is killed by `q`.
    refine sub_eq_zero.1 (eq_zero_of_vecMul_aeval_eq_zero hlt (hone ▸ isRegular_one.right)
      (Nat.lt_succ_iff.1 (hχ'.natDegree_sub_lt (by omega) ⟨hdeg.trans hd, hχ⟩)) ?_)
    rw [map_sub, vecMul_sub, vecMul_aeval_charpoly_add_vecMulVec hq, neg_neg, sub_self]

/-- Under the hypothesis of Ackermann's formula on `q`, the row `-(q ᵥ* χ(A))` is the only row
`f` with `charpoly (A + vecMulVec b f) = χ`. -/
theorem charpoly_add_vecMulVec_eq_iff
    (hq : ∀ j < Fintype.card n,
      q ⬝ᵥ (A ^ j *ᵥ b) = if j + 1 = Fintype.card n then 1 else 0)
    {χ : R[X]} (hχ : χ.Monic) (hdeg : χ.natDegree = Fintype.card n) :
    (A + vecMulVec b f).charpoly = χ ↔ f = -(q ᵥ* aeval A χ) := by
  refine ⟨fun h => ?_, fun h => h ▸ charpoly_add_vecMulVec_neg_vecMul_aeval A b q hq χ hχ hdeg⟩
  rw [← h, vecMul_aeval_charpoly_add_vecMulVec hq, neg_neg]

/-- A controllable single-input pair `(A, b)` has a row `q` with `q ⬝ᵥ A ^ j b = 0` for
`j + 1 < N` and `q ⬝ᵥ A ^ (N - 1) b = 1`, where `N = Fintype.card n`: the last vector of the
basis dual to `b, A b, …, A ^ (N - 1) b`. -/
theorem IsControllable.exists_dotProduct_pow_mulVec_eq
    (hc : IsControllable A (replicateCol Unit b)) :
    ∃ q : n → R, ∀ j < Fintype.card n,
      q ⬝ᵥ (A ^ j *ᵥ b) = if j + 1 = Fintype.card n then 1 else 0 := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  | inr _ =>
    rcases (Fintype.card n).eq_zero_or_pos with h0 | hpos
    · exact ⟨0, fun j hj => absurd hj (by omega)⟩
    have hspan : ⊤ ≤ Submodule.span R
        (Set.range fun j : Fin (Fintype.card n) => A ^ (j : ℕ) *ᵥ b) := by
      rw [← reachableSubspace_replicateCol]
      exact ((isControllable_iff A _).1 hc).ge
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
    refine ⟨(dotProductEquiv R n).symm ((Basis.mk hli hspan).coord
      ⟨Fintype.card n - 1, Nat.sub_lt hpos one_pos⟩), fun j hj => ?_⟩
    have hB : A ^ j *ᵥ b = Basis.mk hli hspan ⟨j, hj⟩ := (Basis.mk_apply hli hspan ⟨j, hj⟩).symm
    rw [hB, ← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
    simp only [Fin.ext_iff]
    exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

/-- **Single-input pole placement.** If the pair `(A, b)` is controllable, then every monic
polynomial of degree `Fintype.card n` is the characteristic polynomial of `A + vecMulVec b f` for
exactly one row `f`. -/
theorem existsUnique_charpoly_add_vecMulVec (A : Matrix n n R) (b : n → R)
    (hc : IsControllable A (replicateCol Unit b)) (χ : R[X]) (hχ : χ.Monic)
    (hdeg : χ.natDegree = Fintype.card n) :
    ∃! f : n → R, (A + vecMulVec b f).charpoly = χ := by
  obtain ⟨q, hq⟩ := hc.exists_dotProduct_pow_mulVec_eq
  exact ⟨_, (charpoly_add_vecMulVec_eq_iff hq hχ hdeg).2 rfl,
    fun f hf => (charpoly_add_vecMulVec_eq_iff hq hχ hdeg).1 hf⟩

end CommRing

end Matrix
