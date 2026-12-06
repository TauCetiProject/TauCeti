/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import TauCeti.RingTheory.MvPolynomial.JetPairing.Multinomial

/-!
# Integral diagonal pairings for Frobenius cycles

The action on forms of fixed degree in each letter is adjoint to the action of the
transposed matrix for a diagonal pairing. A complementary set of diagonal weights
represents any coordinate functional in the pairing after multiplying it by a common
power of the cycle prime. This allows adjunction without inverting that prime in
coefficient calculations for edge operators.

The weights correspond to `New.FrobeniusCycle.exists_isEdgePairing` in
`grh/src/New/UpperBound/ElementaryDivisors/Edges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace TauCeti.FrobeniusCycle

open Matrix MvPolynomial

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n : ℕ}
  (T : FrobeniusCycle W R N)

/-- The factorial-weighted transpose identity on the monomial coefficients of the twisted
representation. It does not require that the factorials be nonzero or invertible in `R`. -/
theorem prod_factorial_mul_letterRep_apply (g : GL (Fin k) W) (a b : Exponent N k n) :
    letI := T.neZero
    (∏ x : Fin k × ZMod N, ((a.val x).factorial : R)) * T.letterRep n g a b =
      (∏ x : Fin k × ZMod N, ((b.val x).factorial : R)) *
        T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop b a := by
  classical
  let := T.neZero
  let A := blockDiagonal fun s ↦ T.letterMatrix s g
  have hAt : blockDiagonal (fun s ↦ T.letterMatrix s
      (GeneralLinearGroup.transposeMulEquiv _ g).unop) = Aᵀ := by simp [A]
  have hsubst (M : Matrix (Fin k × ZMod N) (Fin k × ZMod N) R) :
      polynomialAction M = aeval (R := R) Mᵀ.toMvPolynomial := by
    rw [polynomialAction_eq_linearSubst_transpose]
    ext i
    simp [linearSubst_X, Matrix.toMvPolynomial_eq_sum_smul_X, smul_eq_C_mul]
  simpa only [letterRep_apply, twistedAction_apply, hAt, hsubst, transpose_transpose, A] using
    Aᵀ.prod_factorial_mul_coeff_aeval_toMvPolynomial a.val b.val

/-- The edge pairing has diagonal weights `w` for which the twisted actions of `g` and `gᵀ`
are adjoint, and complementary weights `w'` with `w a * w' a = p^(k²eN²)` at every monomial.
The pairing exists even at degree `q = p^(eN)` in each letter. -/
theorem exists_edge_pairing [IsLocalRing R] [IsDomain R] [CharZero R]
    (hpR : ¬ IsUnit (T.p : R)) (hn : n ≤ T.q) :
    ∃ w w' : Exponent N k n → R,
      (∀ (g : GL (Fin k) W) (a b : Exponent N k n),
        w a * T.letterRep n g a b =
          w b * T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ g).unop b a) ∧
      ∀ a, w a * w' a = (T.p : R) ^ (N * (k ^ 2 * T.e * N)) := by
  classical
  let := T.neZero
  let f := T.e * N
  have hn' : n ≤ T.p ^ f := by simpa [f, q_def, P_def, pow_mul] using hn
  obtain ⟨v, hv, _⟩ := MvPolynomial.exists_multinomial_adjoint_weights (σ := Fin k)
    (R := R) T.prime hpR f
  let block (a : Exponent N k n) (s : ZMod N) : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ a.val (i, s)
  have hb (a : Exponent N k n) (s : ZMod N) (i : Fin k) : block a s i = a.val (i, s) := by
    simp [block]
  have hsum (a : Exponent N k n) (s : ZMod N) : ∑ i, block a s i = n := by
    simpa only [hb] using a.property s
  have hv' (a : Exponent N k n) (s : ZMod N) :
      (Nat.multinomial Finset.univ (block a s) : R) * v (block a s) =
        (T.p : R) ^ (k * f) := by
    have hd : (block a s).degree ≤ T.p ^ f := by
      rw [Finsupp.degree_eq_sum, hsum a s]
      exact hn'
    simpa only [ite_eq_left hd, Fintype.card_fin] using hv (block a s)
  let w : Exponent N k n → R := fun a ↦ ∏ s, v (block a s)
  let w' : Exponent N k n → R := fun a ↦ ∏ s, (Nat.multinomial Finset.univ (block a s) : R)
  have hmul (a : Exponent N k n) : w a * w' a = (T.p : R) ^ (k * f * N) := by
    simp only [w, w', ← Finset.prod_mul_distrib, mul_comm (v (block a _)), hv',
      Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul]
  have hexp : k * f * N ≤ N * (k ^ 2 * T.e * N) := by
    have hk : k ≤ k ^ 2 := by nlinarith
    calc
      _ = N * (k * T.e * N) := by dsimp [f]; ring
      _ ≤ _ := by gcongr
  refine ⟨w, fun a ↦ w' a * (T.p : R) ^ (N * (k ^ 2 * T.e * N) - k * f * N), ?_,
    fun a ↦ ?_⟩
  · have hscale (a : Exponent N k n) : (n.factorial : R) ^ N * w a =
        (T.p : R) ^ (k * f * N) * ∏ x : Fin k × ZMod N, ((a.val x).factorial : R) := by
      have hfac (s : ZMod N) : (∏ i, ((a.val (i, s)).factorial : R)) *
          (Nat.multinomial Finset.univ (block a s) : R) = (n.factorial : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.multinomial_spec Finset.univ (block a s))
        push_cast at h
        rw [hsum a s] at h
        simpa only [hb] using h
      calc
        _ = w a * ∏ _ : ZMod N, (n.factorial : R) := by simp [mul_comm]
        _ = w a * (w' a * ∏ x : Fin k × ZMod N, ((a.val x).factorial : R)) := by
          rw [Fintype.prod_prod_type_right]
          simp [w', ← Finset.prod_mul_distrib, mul_comm, hfac]
        _ = _ := by rw [← mul_assoc, hmul]
    intro g a b
    have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_left_cancel₀ (pow_ne_zero N hfac)
    simp only [← mul_assoc, hscale]
    simpa only [mul_assoc] using
      congrArg ((T.p : R) ^ (k * f * N) * ·) (T.prod_factorial_mul_letterRep_apply g a b)
  · rw [← mul_assoc, hmul, ← pow_add, Nat.add_sub_of_le hexp]

end TauCeti.FrobeniusCycle
