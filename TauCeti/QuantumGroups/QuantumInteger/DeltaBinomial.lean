/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis
import Mathlib.Tactic.Ring

/-!
# Quantum binomials in the loop parameter

Following B. Elias, *Light ladders and clasp conjectures*, Definition 2.3 and Remark 2.4,
`Int.deltaBinomial m k` is the symmetric quantum binomial in the variable `δ = v + v⁻¹`.
The upper argument can be negative, as occurs in the square switch relation for webs.
Polynomial coefficients allow specialization even when a quantum factorial vanishes.

* `Int.existsUnique_deltaBinomial` characterizes the polynomial by clearing the factorial.
* `Int.eval₂_deltaBinomial` identifies its Laurent expansion with
  `TauCeti.signedLaurentQuantumBinomial`.
* `Int.deltaBinomial_add_two_add_two` gives a Pascal recursion entirely in the loop parameter.
-/

public section

noncomputable section

open Finset LaurentPolynomial Polynomial.Chebyshev

open TauCeti

namespace Int

local notation "φ" => Polynomial.eval₂RingHom (C : ℤ →+* ℤ[T;T⁻¹]) (T 1 + T (-1))

/-- Clearing the quantum factorial in the loop variable characterizes precisely the
polynomial whose Laurent expansion is the signed Gaussian coefficient. -/
theorem mul_prod_S_eq_prod_S_iff_eval₂_eq_signedLaurentQuantumBinomial
    (m : ℤ) (k : ℕ) (p : Polynomial ℤ) :
    p * ∏ i ∈ range k, S ℤ (i : ℤ) = ∏ i ∈ range k, S ℤ (m - 1 - i) ↔
      Polynomial.eval₂ C (T 1 + T (-1)) p = signedLaurentQuantumBinomial m k := by
  have inj : Function.Injective φ := by
    simpa only [Polynomial.coe_eval₂RingHom, map_zero, map_one, one_mul, add_zero] using
      eval₂_C_T_add_C_mul_T_neg_add_C_injective (1 : ℤ) 0
  have factorial : φ (∏ i ∈ range k, S ℤ (i : ℤ)) = laurentQuantumFactorial k := by
    rw [map_prod, laurentQuantumFactorial_def]
    simp [laurentQuantumInteger_def]
  have falling : φ (∏ i ∈ range k, S ℤ (m - 1 - i)) =
      ∏ i ∈ range k, laurentQuantumInteger (m - i) := by
    rw [map_prod]
    simp [laurentQuantumInteger_def, sub_right_comm m 1]
  rw [← inj.eq_iff, map_mul, factorial, falling,
    ← signedLaurentQuantumBinomial_mul_laurentQuantumFactorial,
    mul_left_inj' (laurentQuantumFactorial_ne_zero k)]
  simp only [Polynomial.coe_eval₂RingHom]

/-- For any integer upper argument the falling quantum product is uniquely divisible
by the quantum factorial in `ℤ[δ]`. -/
theorem existsUnique_deltaBinomial (m : ℤ) (k : ℕ) :
    ∃! p : Polynomial ℤ, p * ∏ i ∈ range k, S ℤ (i : ℤ) =
      ∏ i ∈ range k, S ℤ (m - 1 - i) := by
  obtain ⟨p, hp⟩ := (invert_eq_self_iff_exists_eval₂ _).mp
    (invert_signedLaurentQuantumBinomial m k)
  have h := (mul_prod_S_eq_prod_S_iff_eval₂_eq_signedLaurentQuantumBinomial m k p).mpr hp
  refine ⟨p, h, fun q hq ↦ mul_right_cancel₀ ?_ (hq.trans h.symm)⟩
  exact (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_S_natCast ℤ i).ne_zero

/-- The quantum binomial in `δ`, with value zero for negative lower index.
Division takes place before specialization. -/
def deltaBinomial (m k : ℤ) : Polynomial ℤ :=
  if k < 0 then 0 else
    (∏ i ∈ range k.toNat, S ℤ (m - 1 - i)) /ₘ (∏ i ∈ range k.toNat, S ℤ (i : ℤ))

/-- The conditional monic quotient formula for arbitrary integer indices. -/
theorem deltaBinomial_def (m k : ℤ) :
    deltaBinomial m k = if k < 0 then 0 else
      (∏ i ∈ range k.toNat, S ℤ (m - 1 - i)) /ₘ (∏ i ∈ range k.toNat, S ℤ (i : ℤ)) := (rfl)

@[simp]
theorem deltaBinomial_of_neg (m : ℤ) {k : ℤ} (hk : k < 0) : deltaBinomial m k = 0 :=
  ite_eq_left hk

/-- The defining product identity, valid also for negative upper indices. -/
theorem deltaBinomial_mul_prod (m : ℤ) (k : ℕ) :
    deltaBinomial m k * ∏ i ∈ range k, S ℤ (i : ℤ) =
      ∏ i ∈ range k, S ℤ (m - 1 - i) := by
  obtain ⟨p, hp, _⟩ := existsUnique_deltaBinomial m k
  have hm := Polynomial.monic_prod_of_monic (range k) (fun i ↦ S ℤ (i : ℤ))
    fun i _ ↦ monic_S_natCast ℤ i
  rw [deltaBinomial_def, ite_eq_right (Int.natCast_nonneg k).not_gt, Int.toNat_natCast, ← hp,
    mul_comm p, Polynomial.mul_divByMonic_cancel_left _ hm, mul_comm]

/-- Substitution of `v + v⁻¹` recovers the signed Laurent quantum binomial. -/
@[simp]
theorem eval₂_deltaBinomial (m : ℤ) (k : ℕ) :
    Polynomial.eval₂ C (T 1 + T (-1)) (deltaBinomial m k) =
      signedLaurentQuantumBinomial m k :=
  (mul_prod_S_eq_prod_S_iff_eval₂_eq_signedLaurentQuantumBinomial m k _).mp
    (deltaBinomial_mul_prod m k)

/-- At a unit of any ring, the loop polynomial specializes to the signed Gaussian
without requiring the specialized factorial to be regular. -/
theorem _root_.Units.eval₂_deltaBinomial_add_inv {R : Type*} [Ring R] (q : Rˣ) (m : ℤ) (k : ℕ) :
    Polynomial.eval₂ (Int.castRingHom R) (q + ↑q⁻¹) (deltaBinomial m k) =
      laurentEval q (signedLaurentQuantumBinomial m k) := by
  rw [← eval₂_deltaBinomial, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

/-- A polynomial is the quantum binomial exactly when it has the prescribed expansion. -/
theorem deltaBinomial_eq_iff (m : ℤ) (k : ℕ) (p : Polynomial ℤ) :
    deltaBinomial m k = p ↔
      Polynomial.eval₂ C (T 1 + T (-1)) p = signedLaurentQuantumBinomial m k := by
  rw [← mul_prod_S_eq_prod_S_iff_eval₂_eq_signedLaurentQuantumBinomial]
  exact ⟨fun h ↦ h ▸ deltaBinomial_mul_prod m k,
    (existsUnique_deltaBinomial m k).unique (deltaBinomial_mul_prod m k)⟩

@[simp]
theorem deltaBinomial_zero_right (m : ℤ) : deltaBinomial m 0 = 1 := by
  simpa using deltaBinomial_mul_prod m 0

@[simp]
theorem deltaBinomial_one_right (m : ℤ) : deltaBinomial m 1 = S ℤ (m - 1) := by
  simpa using deltaBinomial_mul_prod m 1

/-- Negative upper indices give signed binomials with shifted upper index. -/
theorem deltaBinomial_neg (m : ℤ) (k : ℕ) :
    deltaBinomial (-m) k = (-1) ^ k * deltaBinomial (m + k - 1) k := by
  rw [deltaBinomial_eq_iff, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
    Polynomial.eval₂_one, eval₂_deltaBinomial, signedLaurentQuantumBinomial_neg]

@[simp]
theorem deltaBinomial_neg_one {k : ℤ} (hk : 0 ≤ k) :
    deltaBinomial (-1) k = (-1) ^ k.toNat := by
  lift k to ℕ using hk
  rw [Int.toNat_natCast]
  rw [deltaBinomial_eq_iff, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
    Polynomial.eval₂_one, signedLaurentQuantumBinomial_neg_one]

/-- Above the diagonal a nonnegative row vanishes. -/
@[simp]
theorem deltaBinomial_eq_zero_of_lt {m k : ℤ} (hm : 0 ≤ m) (h : m < k) :
    deltaBinomial m k = 0 := by
  lift m to ℕ using hm
  lift k to ℕ using (by omega : 0 ≤ k)
  rw [deltaBinomial_eq_iff, Polynomial.eval₂_zero, signedLaurentQuantumBinomial_natCast,
    laurentQuantumBinomial_eq_zero_of_lt (by omega : m < k)]

/-- Complementing any lower index preserves a binomial in a nonnegative row. -/
theorem deltaBinomial_symm {m k : ℤ} (hm : 0 ≤ m) :
    deltaBinomial m (m - k) = deltaBinomial m k := by
  by_cases hk : 0 ≤ k
  · by_cases h : k ≤ m
    · lift k to ℕ using hk
      lift m to ℕ using hm
      have hkm : k ≤ m := by omega
      rw [← Nat.cast_sub hkm, deltaBinomial_eq_iff, eval₂_deltaBinomial,
        signedLaurentQuantumBinomial_natCast, signedLaurentQuantumBinomial_natCast,
        laurentQuantumBinomial_symm hkm]
    · rw [deltaBinomial_of_neg _ (by omega : m - k < 0),
        deltaBinomial_eq_zero_of_lt hm (by omega : m < k)]
  · rw [deltaBinomial_of_neg _ (by omega : k < 0),
      deltaBinomial_eq_zero_of_lt hm (by omega : m < m - k)]

@[simp]
theorem deltaBinomial_self {m : ℤ} (hm : 0 ≤ m) : deltaBinomial m m = 1 := by
  simpa using (deltaBinomial_symm (k := m) hm).symm

local notation "E" => Polynomial.eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (T 1 + T (-1))

/-- The two-term Pascal identity after adjoining the Laurent variable, including
the boundary at lower index zero. -/
theorem eval₂_deltaBinomial_add_one_add_one (m k : ℤ) :
    E (deltaBinomial (m + 1) (k + 1)) =
      T (m - k) * E (deltaBinomial m k) +
        T (-(k + 1)) * E (deltaBinomial m (k + 1)) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · simp [deltaBinomial_of_neg _ (by omega : k < 0),
      deltaBinomial_of_neg _ (by omega : k + 1 < 0)]
  · simp
  · lift k to ℕ using (by omega : 0 ≤ k)
    rw [← Nat.cast_succ, eval₂_deltaBinomial, eval₂_deltaBinomial, eval₂_deltaBinomial,
      signedLaurentQuantumBinomial_succ_succ, Nat.cast_succ]

/-- Pascal recursion over the loop ring, with `C k` the rescaled first-kind Chebyshev
polynomial. This computes a row from the preceding two without any division. -/
theorem deltaBinomial_add_two_add_two (m k : ℤ) :
    deltaBinomial (m + 2) (k + 2) =
      Polynomial.Chebyshev.C ℤ (k + 2) * deltaBinomial (m + 1) (k + 2) -
        deltaBinomial m (k + 2) + deltaBinomial m k := by
  have inj := eval₂_C_T_add_C_mul_T_neg_add_C_injective (1 : ℤ) 0
  simp only [map_one, one_mul, map_zero, add_zero] at inj
  apply inj
  -- Invert one Pascal identity to express the intermediate term with opposite powers.
  have h := congrArg (invert (R := ℤ)) (eval₂_deltaBinomial_add_one_add_one m k)
  have fixed (p : Polynomial ℤ) : invert (E p) = E p :=
    (invert_eq_self_iff_exists_eval₂ _).mpr ⟨p, rfl⟩
  simp only [map_add, map_mul, fixed, invert_T, neg_neg] at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, eval₂_C_add_T_neg]
  have step (i : ℤ) : i + 2 = i + 1 + 1 := by omega
  rw [step m, step k, eval₂_deltaBinomial_add_one_add_one, h]
  rw [add_mul, eval₂_deltaBinomial_add_one_add_one m (k + 1)]
  simp only [mul_add, ← mul_assoc, ← T_add]
  ring_nf
  rw [LaurentPolynomial.T_zero]
  ring

/-! ### Small web coefficients -/

example : deltaBinomial (-1) 2 = 1 := by simp

open Polynomial (X) in
example : deltaBinomial 4 2 = X ^ 4 - 3 * X ^ 2 + 2 := by
  have h : deltaBinomial 3 2 = X ^ 2 - 1 := by
    simpa [S_two] using deltaBinomial_symm (m := 3) (k := 1) (by decide)
  have e := deltaBinomial_add_two_add_two 2 0
  norm_num [h, C_two] at e
  rw [e]
  ring

end Int
