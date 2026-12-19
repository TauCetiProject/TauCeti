/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Cayley–Hamilton identities

By the Cayley–Hamilton theorem a square matrix `y` over a commutative ring `R` is a root of its
characteristic polynomial `P`, so polynomials congruent modulo `P` take the same value at `y`. This
file records the form of this in which the polynomials have coefficients in a commutative
`R`-algebra `A` and are evaluated at the image of `y` over `A`: if `p * q ≡ δ` modulo the image of
`P` in `A[X]`, with `δ` over `R`, then `p(y) * q(y)` is the image of `δ(y)`
(`Matrix.aeval_map_mul_aeval_map_of_dvd`). In particular, when `δ(y)` is invertible so is `q(y)`
(`Matrix.isUnit_aeval_map_of_dvd`): a polynomial in `y` with a polynomial inverse modulo `P` up to
an invertible factor is an invertible frame over `A`.

Over a commutative semiring, splitting the integer coefficients of the universal characteristic
polynomial gives a positive-negative Cayley–Hamilton identity.

## Main results

* `Matrix.exists_pow_card_add_sum_eq_sum`: a positive-negative Cayley–Hamilton identity over a
  commutative semiring.
* `Matrix.aeval_map_mul_aeval_map_of_dvd`: if `p * q ≡ δ` modulo the characteristic polynomial of
  `y`, then `p(y) * q(y) = δ(y)` over `A`.
* `Matrix.isUnit_aeval_map_of_dvd`: then `q(y)` is invertible over `A` when `δ(y)` is.
-/

public section

open Polynomial

namespace Matrix

section Semiring

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Positive-negative Cayley–Hamilton identity over any commutative semiring. The proof uses the
weak transfer principle of Akian, Gaubert and Guterman,
[*Linear independence over tropical semirings and beyond*](https://arxiv.org/abs/0812.3496),
Theorem 3.3 and Example 3.9, starting from Mathlib's `Matrix.charpoly.univ` and
`Matrix.aeval_self_charpoly`. Splitting the integer coefficients gives an identity over natural
coefficients, which can be evaluated at `A`. -/
theorem exists_pow_card_add_sum_eq_sum (A : Matrix n n R) :
    ∃ c₁ c₂ : Fin (Fintype.card n) → R,
      A ^ Fintype.card n + ∑ j : Fin (Fintype.card n), c₁ j • A ^ (j : ℕ) =
        ∑ j : Fin (Fintype.card n), c₂ j • A ^ (j : ℕ) := by
  let ι : MvPolynomial (n × n) ℕ →+* MvPolynomial (n × n) ℤ :=
    MvPolynomial.map (Nat.castRingHom ℤ)
  let M₀ := mvPolynomialX n n ℕ
  let M := mvPolynomialX n n ℤ
  have hM : ι.mapMatrix M₀ = M :=
    Matrix.ext fun i j => by simp [ι, M₀, M, mvPolynomialX_apply]
  choose p₁ p₂ hp using fun j : Fin (Fintype.card n) =>
    MvPolynomial.exists_map_nat_sub_map_nat_eq (M.charpoly.coeff j)
  have hCH : M ^ Fintype.card n + ∑ j : Fin (Fintype.card n), ι (p₁ j) • M ^ (j : ℕ) =
      ∑ j : Fin (Fintype.card n), ι (p₂ j) • M ^ (j : ℕ) := by
    have h0 := M.aeval_self_charpoly
    have hdeg : M.charpoly.natDegree < Fintype.card n + 1 := by
      rw [M.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_self _
    rw [Polynomial.aeval_eq_sum_range' hdeg, Finset.sum_range_succ,
      Matrix.charpoly.univ_coeff_card, one_smul, ← Fin.sum_univ_eq_sum_range] at h0
    have hsub : M ^ Fintype.card n +
        ∑ j : Fin (Fintype.card n), (ι (p₁ j) - ι (p₂ j)) • M ^ (j : ℕ) = 0 := by
      simpa only [ι, hp, add_comm] using h0
    simp only [sub_smul, Finset.sum_sub_distrib, ← add_sub_assoc] at hsub
    exact sub_eq_zero.1 hsub
  have hsmul_ι (a : MvPolynomial (n × n) ℕ) (X : Matrix n n (MvPolynomial (n × n) ℕ)) :
      ι.mapMatrix (a • X) = ι a • ι.mapMatrix X :=
    Matrix.map_smul' ι a X (map_mul ι)
  have hnat : M₀ ^ Fintype.card n + ∑ j : Fin (Fintype.card n), p₁ j • M₀ ^ (j : ℕ) =
      ∑ j : Fin (Fintype.card n), p₂ j • M₀ ^ (j : ℕ) := by
    have hEq :
        ι.mapMatrix (M₀ ^ Fintype.card n +
          ∑ j : Fin (Fintype.card n), p₁ j • M₀ ^ (j : ℕ)) =
          ι.mapMatrix (∑ j : Fin (Fintype.card n), p₂ j • M₀ ^ (j : ℕ)) := by
      simpa only [map_add, map_sum, map_pow, hsmul_ι, hM] using hCH
    exact Matrix.map_injective (MvPolynomial.map_injective _ Nat.cast_injective) hEq
  let ev : MvPolynomial (n × n) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) fun q => A q.1 q.2
  have hsmul_ev (a : MvPolynomial (n × n) ℕ) (X : Matrix n n (MvPolynomial (n × n) ℕ)) :
      ev.mapMatrix (a • X) = ev a • ev.mapMatrix X :=
    Matrix.map_smul' ev a X (map_mul ev)
  refine ⟨fun j => ev (p₁ j), fun j => ev (p₂ j), ?_⟩
  have hev : ev.mapMatrix M₀ = A := mvPolynomialX_map_eval₂ _ A
  simpa only [map_add, map_sum, map_pow, hsmul_ev, hev] using congrArg ev.mapMatrix hnat

end Semiring

variable {n R A : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing A] [Algebra R A]

/-- **Products modulo the characteristic polynomial.** If `p * q ≡ δ` modulo the image in `A[X]` of
the characteristic polynomial of `y`, then `p(y) * q(y)` is the image of `δ(y)` over `A`, by the
Cayley–Hamilton theorem. -/
theorem aeval_map_mul_aeval_map_of_dvd {y : Matrix n n R} {p q : A[X]} {δ : R[X]}
    (h : y.charpoly.map (algebraMap R A) ∣ p * q - δ.map (algebraMap R A)) :
    aeval (y.map (algebraMap R A)) p * aeval (y.map (algebraMap R A)) q =
      (aeval y δ).map (algebraMap R A) := by
  have hY : (y.map (algebraMap R A)).charpoly ∣ p * q - δ.map (algebraMap R A) := by
    rwa [charpoly_map]
  rw [← map_mul, aeval_eq_aeval_of_dvd_sub (aeval_self_charpoly _) hY, aeval_map]

/-- **A polynomial factor of an invertible matrix is invertible.** If `δ(y)` is invertible and
`p * q ≡ δ` modulo the image in `A[X]` of the characteristic polynomial of `y`, then `q(y)` is
invertible over `A`. -/
theorem isUnit_aeval_map_of_dvd {y : Matrix n n R} {δ : R[X]} {p q : A[X]}
    (hδ : IsUnit (aeval y δ))
    (h : y.charpoly.map (algebraMap R A) ∣ p * q - δ.map (algebraMap R A)) :
    IsUnit (aeval (y.map (algebraMap R A)) q) := by
  have hunit : IsUnit (aeval (y.map (algebraMap R A)) p * aeval (y.map (algebraMap R A)) q) := by
    rw [aeval_map_mul_aeval_map_of_dvd h]
    exact hδ.map ((algebraMap R A).mapMatrix (m := n))
  rw [isUnit_iff_isUnit_det, det_mul] at hunit
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hunit)

end Matrix
