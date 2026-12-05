/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import Mathlib.Algebra.CharP.CharAndCard
import TauCeti.RingTheory.LocalRing.Multinomial
import TauCeti.RingTheory.MvPolynomial.JetPairing.Polynomial

/-!
# Integral edge pairings for a Frobenius cycle

On forms of a fixed degree in each letter, substitution by a matrix and its
transpose are adjoint for a diagonal pairing. Multiplying reciprocal multinomial
weights by a common prime power makes them integral. The complementary diagonal
weights then convert the ordinary coordinate pairing into the edge pairing up to
that same prime power, without inverting anything in the coefficient ring.

The normalization is that of `New.FrobeniusCycle.exists_isEdgePairing` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/Edges.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Edges.lean
-/

public section

open Matrix MvPolynomial Finset
open scoped Nat

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n : ℕ}

/-- Diagonal weights making the letter representation of the transpose adjoint to that
of the original matrix. The complementary weights clear the diagonal up to `c`. -/
@[ext]
structure EdgePairing (T : FrobeniusCycle W R N) (k n : ℕ) (c : R) where
  /-- The coefficient of the pairing on each diagonal entry. -/
  weight : Exponent N k n → R
  /-- The multiplier that clears the corresponding diagonal weight up to a common scalar. -/
  dualWeight : Exponent N k n → R
  /-- Transposition of the input matrices is adjoint for the diagonal of weights. -/
  transpose_mul_diagonal (g : GL (Fin k) W) :
    (T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop)ᵀ * diagonal weight =
      diagonal weight * T.letterRep n g
  /-- Each weight times its complement gives the common clearing scalar. -/
  weight_mul_dualWeight (α : Exponent N k n) : weight α * dualWeight α = c

attribute [simp] EdgePairing.weight_mul_dualWeight

variable {T : FrobeniusCycle W R N} {c : R}

/-- Moving a letter action across the diagonal pairing transposes its input matrix. -/
theorem EdgePairing.dotProduct_diagonal_mulVec (B : EdgePairing T k n c)
    (g : GL (Fin k) W) (x y : Exponent N k n → R) :
    y ⬝ᵥ (diagonal B.weight *ᵥ (T.letterRep n g *ᵥ x)) =
      (T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop *ᵥ y) ⬝ᵥ
        (diagonal B.weight *ᵥ x) := by
  rw [mulVec_mulVec, ← B.transpose_mul_diagonal, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm]

/-- Pairing against a vector scaled by the complementary weights gives the coordinate
pairing multiplied by the clearing scalar. -/
theorem EdgePairing.dotProduct_diagonal_dualWeight (B : EdgePairing T k n c)
    (x y : Exponent N k n → R) :
    y ⬝ᵥ (diagonal B.weight *ᵥ (diagonal B.dualWeight *ᵥ x)) = c * (y ⬝ᵥ x) := by
  simp only [mulVec_diagonal, dotProduct, mul_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [← mul_assoc (B.weight α), B.weight_mul_dualWeight]; ac_rfl

-- The product of per-letter multinomials complements the multi-index factorial
-- to a scalar depending only on the common degree and the number of letters.
private theorem factorial_mul_prod_multinomial [NeZero N] (α : Exponent N k n) :
    (α.val.prod fun _ j ↦ (j ! : R)) *
      (∏ s : ZMod N, (Nat.multinomial univ (fun i ↦ α.val (i, s)) : R)) =
        (n ! : R) ^ N := by
  rw [Finsupp.prod_fintype α.val (fun _ j ↦ (j ! : R)) (fun _ ↦ by simp),
    Fintype.prod_prod_type, prod_comm, ← prod_mul_distrib]
  calc
    _ = ∏ _ : ZMod N, (n ! : R) := prod_congr rfl fun s _ ↦ by
      rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec, α.property s]
    _ = _ := by simp [ZMod.card]

-- The block matrix for the transposed element is the transpose of the block matrix.
private theorem factorial_mul_letterRep (g : GL (Fin k) W) (α β : Exponent N k n) :
    (α.val.prod fun _ j ↦ (j ! : R)) * T.letterRep n g α β =
      (β.val.prod fun _ j ↦ (j ! : R)) *
        T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop β α := by
  have := T.neZero
  simp only [T.letterRep_apply, T.twistedAction_apply, polynomialAction_eq_linearSubst_transpose,
    linearSubst_eq_aeval, T.letterMatrix_unop_transposeMulEquiv, ← blockDiagonal_transpose,
    transpose_transpose]
  have hrows (A : Matrix (Fin k × ZMod N) (Fin k × ZMod N) R) :
      A.toMvPolynomial = fun i ↦ ∑ j, C (A i j) * X j :=
    funext fun i ↦ by simp only [toMvPolynomial_eq_sum_smul_X, smul_eq_C_mul]
  simpa only [hrows, transpose_transpose] using
    (blockDiagonal fun s ↦ T.letterMatrix s g)ᵀ.factorial_mul_coeff_aeval_toMvPolynomial α.val β.val

-- Clear the denominators in the source ring, then map them to the target.
private theorem not_isUnit_natCast_p (T : FrobeniusCycle W R N) : ¬ IsUnit (T.p : W) := by
  have := T.neZero
  have : Finite (IsLocalRing.ResidueField W) :=
    Nat.finite_of_card_ne_zero (T.card_residueField_eq_q ▸ (zero_lt_one.trans T.one_lt_q).ne')
  let : Fintype (IsLocalRing.ResidueField W) := Fintype.ofFinite _
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hdvd : T.p ∣ Fintype.card (IsLocalRing.ResidueField W) := by
    rw [← Nat.card_eq_fintype_card, T.card_residueField, ← pow_mul]
    exact dvd_pow_self _ (mul_ne_zero T.e_ne_zero (NeZero.ne N))
  intro h
  exact not_isUnit_prime_of_dvd_card hdvd (by simpa using h.map (IsLocalRing.residue W))

/-- The diagonal pairing with the prescribed prime power as clearing scalar exists over
any characteristic-zero domain when the degree in each letter is at most `T.q`. -/
theorem nonempty_edgePairing (T : FrobeniusCycle W R N) [IsDomain R] [CharZero R]
    (hn : n ≤ T.q) (k : ℕ) :
    Nonempty (EdgePairing T k n ((T.p : R) ^ (N * (k ^ 2 * (T.e * N))))) := by
  have := T.neZero
  classical
  have hlog : Nat.log T.p n ≤ T.e * N := by
    rw [q_def, P_def, ← pow_mul] at hn
    exact (Nat.log_mono_right hn).trans_eq (Nat.log_pow T.prime.one_lt _)
  have hk : k - 1 ≤ k ^ 2 := (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)
  have hb (α : Exponent N k n) (s : ZMod N) :
      ∃ a : R, (Nat.multinomial univ (fun i ↦ α.val (i, s)) : R) * a =
        (T.p : R) ^ (k ^ 2 * (T.e * N)) := by
    obtain ⟨a, ha⟩ := T.prime.exists_multinomial_mul_eq_prime_pow T.not_isUnit_natCast_p univ
      (fun i ↦ α.val (i, s)) (e := k ^ 2 * (T.e * N)) (by
        rw [α.property s, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul hk hlog)
    exact ⟨T.ι 0 a, by simpa using congrArg (T.ι 0) ha⟩
  choose a ha using hb
  let w (α : Exponent N k n) := ∏ s : ZMod N, a α s
  let v (α : Exponent N k n) := ∏ s : ZMod N, (Nat.multinomial univ (fun i ↦ α.val (i, s)) : R)
  let C := (T.p : R) ^ (N * (k ^ 2 * (T.e * N)))
  have hvw (α : Exponent N k n) : w α * v α = C := by
    rw [mul_comm (w α)]
    simp only [w, v, ← prod_mul_distrib, ha, prod_const, card_univ, ZMod.card, ← pow_mul]
    exact congrArg ((T.p : R) ^ ·) (mul_comm _ _)
  -- Compare the integral weights with the factorial weights before cancelling.
  have hscale (α : Exponent N k n) : (n ! : R) ^ N * w α =
      C * (α.val.prod fun _ j ↦ (j ! : R)) := by
    rw [← factorial_mul_prod_multinomial α, ← hvw α]; ac_rfl
  refine ⟨⟨w, v, ?_, hvw⟩⟩
  intro g
  ext α β
  simp only [mul_diagonal, diagonal_mul, transpose_apply]
  apply mul_left_cancel₀ (pow_ne_zero N (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  calc
    _ = C * ((β.val.prod fun _ j ↦ (j ! : R)) *
        T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop β α) := by
      rw [mul_left_comm, hscale]; ac_rfl
    _ = C * ((α.val.prod fun _ j ↦ (j ! : R)) * T.letterRep n g α β) := by
      rw [factorial_mul_letterRep g α β]
    _ = _ := by rw [← mul_assoc C, ← hscale, mul_assoc]

end TauCeti.FrobeniusCycle
