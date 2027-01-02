/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BivariateShift
import Mathlib.Algebra.CharP.Frobenius
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Bivariate hypergeometric terms

A function `F : ℕ → ℤ → K` is a *bivariate hypergeometric term* if its shift quotients
`F(n + 1, k) / F(n, k)` and `F(n, k + 1) / F(n, k)` are rational functions `u` and `v` of `n` and
`k` (Kauers–Paule, *The Concrete Tetrahedron*, p. 93). Here the relations are stated with the
denominators of reduced representations `u = P₁ / Q₁` and `v = P₂ / Q₂` cleared, at every point of
`ℕ × ℤ`:

`Q₁(n, k) F(n + 1, k) = P₁(n, k) F(n, k)` and `Q₂(n, k) F(n, k + 1) = P₂(n, k) F(n, k)`.

Kauers–Paule ask for `F(n + 1, k) = u(n, k) F(n, k)` wherever `u(n, k)` is defined, and take
`n, k ∈ ℕ`. Reducedness (`IsRelPrime P₁ Q₁` and `IsRelPrime P₂ Q₂`) keeps a common factor of
numerator and denominator from vanishing on a whole line, where the relation would say nothing.

The notion is meant for integral domains of characteristic zero: over a field with `ℓ` elements the
relatively prime polynomials `n ^ ℓ - n` and `k ^ ℓ - k` vanish at every point of `ℕ × ℤ`, so
every `F` would have the shift quotients `u = v = (n ^ ℓ - n) / (k ^ ℓ - k)`. As for
`TauCeti.IsHypergeometricTerm`, the definitions do not assume the characteristic.

## Main definitions

* `TauCeti.HasShiftQuotients F u v`: `F` has the shift quotients `u` and `v`.
* `TauCeti.IsHypergeometricTerm₂ F`: `F` is a bivariate hypergeometric term, that is, it has
  shift quotients.

## Main results

* `TauCeti.HasShiftQuotients.unique`: the shift quotients of `F` are unique if the nonzero values of
  `F` lie on no algebraic curve.
* `TauCeti.hasShiftQuotients_inv_evalNK`: the shift quotients of `1 / Q(n, k)` for a polynomial `Q`
  without zeros on `ℕ × ℤ`.
* `TauCeti.isHypergeometricTerm₂_of_charP`: in characteristic `p` every function is a bivariate
  hypergeometric term.
* `TauCeti.HasShiftQuotients.compat`: if the nonzero values of `F` lie on no algebraic curve
  (for every polynomial `D ≠ 0` some `(n, k)` has `F(n, k) ≠ 0` and `D(n, k) ≠ 0`), the shift
  quotients are compatible: `u(n, k + 1) v(n, k) = v(n + 1, k) u(n, k)`. The density hypothesis
  excludes, for instance, `F = 0`, which satisfies the relations for every reduced pair.

## References

* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Section 5.2, p. 93.
-/

public section

open MvPolynomial

namespace TauCeti

variable {K : Type*} [CommRing K]

open Finset in
/-- If `Q(n, k) F(n + 1, k) = P(n, k) F(n, k)` for every `n`, then
`(∏_{i < j} Q(n + i, k)) F(n + j, k) = (∏_{i < j} P(n + i, k)) F(n, k)`. -/
theorem evalNK_prod_polyShift_mul {F : ℕ → ℤ → K} {P Q : MvPolynomial (Fin 2) K} {k : ℤ}
    (h : ∀ n : ℕ, evalNK n k Q * F (n + 1) k = evalNK n k P * F n k) (n j : ℕ) :
    evalNK n k (∏ i ∈ range j, RatFunc₂.polyShift i 0 Q) * F (n + j) k =
      evalNK n k (∏ i ∈ range j, RatFunc₂.polyShift i 0 P) * F n k := by
  simpa only [map_prod, RatFunc₂.evalNK_polyShift, add_zero] using
    prod_range_mul_eq_prod_range_mul (a := fun i ↦ evalNK i k Q) (b := fun i ↦ evalNK i k P)
      (t := fun i ↦ F i k) h n j

variable [IsDomain K]

/-- `F : ℕ → ℤ → K` has the *shift quotients* `u, v ∈ RatFunc₂ K` if there are reduced
representations `u = P₁ / Q₁` and `v = P₂ / Q₂` (`IsRelPrime P₁ Q₁`, `IsRelPrime P₂ Q₂`) with
`Q₁(n, k) F(n + 1, k) = P₁(n, k) F(n, k)` and `Q₂(n, k) F(n, k + 1) = P₂(n, k) F(n, k)` at every
`(n, k) : ℕ × ℤ` (adapted from Kauers–Paule, p. 93: with denominators cleared, reduced, and with
`k ∈ ℤ`). The notion is meant for characteristic zero; over a field with `ℓ` elements every `F`
has the shift quotients `(n ^ ℓ - n) / (k ^ ℓ - k)`. -/
def HasShiftQuotients (F : ℕ → ℤ → K) (u v : RatFunc₂ K) : Prop :=
  ∃ P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) K, Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ IsRelPrime P₁ Q₁ ∧ IsRelPrime P₂ Q₂ ∧
    algebraMap _ (RatFunc₂ K) P₁ / algebraMap _ _ Q₁ = u ∧
    algebraMap _ (RatFunc₂ K) P₂ / algebraMap _ _ Q₂ = v ∧
    ∀ (n : ℕ) (k : ℤ), evalNK n k Q₁ * F (n + 1) k = evalNK n k P₁ * F n k ∧
      evalNK n k Q₂ * F n (k + 1) = evalNK n k P₂ * F n k

/-- Unfolding `HasShiftQuotients`. -/
theorem hasShiftQuotients_iff {F : ℕ → ℤ → K} {u v : RatFunc₂ K} :
    HasShiftQuotients F u v ↔
      ∃ P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) K, Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ IsRelPrime P₁ Q₁ ∧
        IsRelPrime P₂ Q₂ ∧ algebraMap _ (RatFunc₂ K) P₁ / algebraMap _ _ Q₁ = u ∧
        algebraMap _ (RatFunc₂ K) P₂ / algebraMap _ _ Q₂ = v ∧
        ∀ (n : ℕ) (k : ℤ), evalNK n k Q₁ * F (n + 1) k = evalNK n k P₁ * F n k ∧
          evalNK n k Q₂ * F n (k + 1) = evalNK n k P₂ * F n k :=
  Iff.rfl

/-- `F : ℕ → ℤ → K` is a *bivariate hypergeometric term* if it has shift quotients
(Kauers–Paule, p. 93). The notion is meant for characteristic zero: over a field with `ℓ`
elements every `F` is one. -/
def IsHypergeometricTerm₂ (F : ℕ → ℤ → K) : Prop :=
  ∃ u v : RatFunc₂ K, HasShiftQuotients F u v

/-- Unfolding `IsHypergeometricTerm₂`. -/
theorem isHypergeometricTerm₂_iff {F : ℕ → ℤ → K} :
    IsHypergeometricTerm₂ F ↔ ∃ u v : RatFunc₂ K, HasShiftQuotients F u v :=
  Iff.rfl

/-- A function with shift quotients is a bivariate hypergeometric term. -/
theorem HasShiftQuotients.isHypergeometricTerm₂ {F : ℕ → ℤ → K} {u v : RatFunc₂ K}
    (h : HasShiftQuotients F u v) : IsHypergeometricTerm₂ F :=
  ⟨u, v, h⟩

/-- The compatibility of the shift quotients (Kauers–Paule, p. 93): if the nonzero values of `F`
lie on no algebraic curve, that is, every polynomial `D ≠ 0` has `F(n, k) ≠ 0` and
`D(n, k) ≠ 0` at some `(n, k)`, then `u(n, k + 1) v(n, k) = v(n + 1, k) u(n, k)`. -/
theorem HasShiftQuotients.compat {F : ℕ → ℤ → K} {u v : RatFunc₂ K}
    (h : HasShiftQuotients F u v)
    (hF : ∀ D : MvPolynomial (Fin 2) K, D ≠ 0 → ∃ (n : ℕ) (k : ℤ), F n k ≠ 0 ∧ evalNK n k D ≠ 0) :
    RatFunc₂.shift 0 1 u * v = RatFunc₂.shift 1 0 v * u := by
  obtain ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, -, -, rfl, rfl, hrel⟩ := hasShiftQuotients_iff.1 h
  set S₀₁ := RatFunc₂.polyShift (K := K) 0 1
  set S₁₀ := RatFunc₂.polyShift (K := K) 1 0
  -- The two paths from `F(n, k)` to `F(n + 1, k + 1)` give the cleared identity `E = 0` at every
  -- point where `F` does not vanish, so `E = 0` by the density hypothesis.
  have hE : S₀₁ P₁ * P₂ * (Q₁ * S₁₀ Q₂) - S₁₀ P₂ * P₁ * (S₀₁ Q₁ * Q₂) = 0 := by
    by_contra hE
    obtain ⟨n, k, hFnk, hEnk⟩ := hF _ hE
    obtain ⟨h₁, h₂⟩ := hrel n k
    have h₃ := (hrel n (k + 1)).1
    have h₄ := (hrel (n + 1) k).2
    refine hEnk (mul_left_cancel₀ hFnk ?_)
    have e₀₁ (P : MvPolynomial (Fin 2) K) : evalNK n k (S₀₁ P) = evalNK n (k + 1) P :=
      RatFunc₂.evalNK_polyShift_zero_one n k P
    have e₁₀ (P : MvPolynomial (Fin 2) K) : evalNK n k (S₁₀ P) = evalNK (n + 1) k P := by
      simpa using RatFunc₂.evalNK_polyShift n k 1 0 P
    simp only [map_sub, map_mul, e₀₁, e₁₀, mul_zero]
    linear_combination -(evalNK n (k + 1) P₁ * evalNK n k Q₁ * evalNK (n + 1) k Q₂) * h₂ +
      (evalNK (n + 1) k P₂ * evalNK n (k + 1) Q₁ * evalNK n k Q₂) * h₁ -
      (evalNK n k Q₁ * evalNK n k Q₂ * evalNK (n + 1) k Q₂) * h₃ +
      (evalNK n k Q₁ * evalNK n k Q₂ * evalNK n (k + 1) Q₁) * h₄
  simp only [map_div₀, RatFunc₂.shift_algebraMap]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by simp [hQ₁, hQ₂])
    (by simp [hQ₁, hQ₂])]
  have hE' := congrArg (algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K)) hE
  simp only [map_sub, map_mul, map_zero] at hE'
  linear_combination hE'

/-- The shift quotients of `F` are unique if the nonzero values of `F` lie on no algebraic curve,
that is, every polynomial `D ≠ 0` has `F(n, k) ≠ 0` and `D(n, k) ≠ 0` at some `(n, k)`. -/
theorem HasShiftQuotients.unique {F : ℕ → ℤ → K} {u v u' v' : RatFunc₂ K}
    (h : HasShiftQuotients F u v) (h' : HasShiftQuotients F u' v')
    (hF : ∀ D : MvPolynomial (Fin 2) K, D ≠ 0 → ∃ (n : ℕ) (k : ℤ), F n k ≠ 0 ∧ evalNK n k D ≠ 0) :
    u = u' ∧ v = v' := by
  obtain ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, -, -, rfl, rfl, hrel⟩ := hasShiftQuotients_iff.1 h
  obtain ⟨P₁', Q₁', P₂', Q₂', hQ₁', hQ₂', -, -, rfl, rfl, hrel'⟩ := hasShiftQuotients_iff.1 h'
  have key {P Q P' Q' : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0) (hQ' : Q' ≠ 0) (G : ℕ → ℤ → K)
      (hG : ∀ n k, evalNK n k Q * G n k = evalNK n k P * F n k)
      (hG' : ∀ n k, evalNK n k Q' * G n k = evalNK n k P' * F n k) :
      algebraMap _ (RatFunc₂ K) P / algebraMap _ _ Q = algebraMap _ _ P' / algebraMap _ _ Q' := by
    rw [div_eq_div_iff (by simpa using hQ) (by simpa using hQ'), ← map_mul, ← map_mul]
    congr 1
    by_contra hne
    obtain ⟨n, k, hFnk, hD⟩ := hF _ (sub_ne_zero.2 hne)
    refine hD (mul_left_cancel₀ hFnk ?_)
    simp only [map_sub, map_mul]
    linear_combination evalNK n k Q * hG' n k - evalNK n k Q' * hG n k
  exact ⟨key hQ₁ hQ₁' (fun n k ↦ F (n + 1) k) (fun n k ↦ (hrel n k).1) fun n k ↦ (hrel' n k).1,
    key hQ₂ hQ₂' (fun n k ↦ F n (k + 1)) (fun n k ↦ (hrel n k).2) fun n k ↦ (hrel' n k).2⟩

/-- The denominator and coprimality witnesses for the two identical shift quotients.
Only the vanishing of the polynomials on the grid will require characteristic `p`. -/
private theorem shiftQuotient_polynomials.{u} {K : Type u} [CommRing K] [Nontrivial K]
    {p : ℕ} (hp : p ≠ 1) :
    (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) ≠ 0 ∧
      IsRelPrime (X 1 ^ p - X 1) (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) := by
  have hcoeff {R : Type u} [CommRing R] (i : Fin 2) :
      (X i ^ p - X i : MvPolynomial (Fin 2) R).coeff (Finsupp.single i p) = 1 := by
    have h : Finsupp.single i p ≠ Finsupp.single i 1 := fun h ↦
      hp (Finsupp.single_injective i h)
    simp [coeff_X_pow, coeff_X, h]
  have h0 {R : Type u} [CommRing R] [Nontrivial R] (i : Fin 2) :
      (X i ^ p - X i : MvPolynomial (Fin 2) R) ≠ 0 := fun h ↦ by
    simpa [h] using hcoeff (R := R) i
  refine ⟨h0 0, ?_⟩
  intro d h₁ h₂
  -- Reduce coefficients modulo a maximal ideal containing the common divisor.
  by_contra hd
  obtain ⟨I, hI, hdI⟩ := exists_max_ideal_of_mem_nonunits hd
  let f := Ideal.Quotient.mk I
  let g := MvPolynomial.map (σ := Fin 2) (f.comp C)
  let R := MvPolynomial (Fin 2) K ⧸ I
  have h₁' : g d ∣ X 1 ^ p - X 1 := by simpa [g] using map_dvd g h₁
  have h₂' : g d ∣ X 0 ^ p - X 0 := by simpa [g] using map_dvd g h₂
  have hdeg {i j : Fin 2} (hij : j ≠ i) {d : MvPolynomial (Fin 2) R}
      (hd : d ∣ X i ^ p - X i) : d.degreeOf j = 0 := by
    have h := degreeOf_le_of_dvd_of_isDomain j hd (h0 i)
    have h1 := degreeOf_sub_le j (X i ^ p : MvPolynomial (Fin 2) R) (X i)
    have h2 := degreeOf_pow_le j (X i : MvPolynomial (Fin 2) R) p
    rw [degreeOf_X_of_ne hij] at h1 h2
    omega
  have hu : IsUnit (g d) := by
    have he : g d = C ((g d).coeff 0) := by
      rw [← vars_eq_empty_iff_eq_C, Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_vars_iff_degreeOf_ne_zero, not_not]
      fin_cases i
      · exact hdeg (by decide) h₁'
      · exact hdeg (by decide) h₂'
    rw [he] at h₂' ⊢
    exact (isUnit_of_dvd_one
      (hcoeff (R := R) 0 ▸ (C_dvd_iff_dvd_coeff _ _).1 h₂' _)).map C
  have he : (eval fun i ↦ f (X i)).comp g = f := by ext <;> simp [g]
  have hu' := hu.map (eval fun i ↦ f (X i))
  rw [← RingHom.comp_apply, he, show f d = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hdI] at hu'
  exact not_isUnit_zero hu'

/-- In characteristic `p` every function is a bivariate hypergeometric term: the relatively prime
polynomials `n ^ p - n` and `k ^ p - k` vanish at every point of `ℕ × ℤ`. -/
theorem isHypergeometricTerm₂_of_charP (p : ℕ) [NeZero p]
    [CharP K p] (F : ℕ → ℤ → K) : IsHypergeometricTerm₂ F := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (NeZero.ne p)
  have := Fact.mk hp
  obtain ⟨h0, hrel⟩ := shiftQuotient_polynomials (K := K) hp.one_lt.ne'
  have hn (n : ℕ) (k : ℤ) : evalNK n k (X 0 ^ p - X 0 : MvPolynomial (Fin 2) K) = 0 := by
    simp [show (n : K) ^ p = n by rw [← frobenius_def, map_natCast]]
  have hk (n : ℕ) (k : ℤ) : evalNK n k (X 1 ^ p - X 1 : MvPolynomial (Fin 2) K) = 0 := by
    simp [show (k : K) ^ p = k by rw [← frobenius_def, map_intCast]]
  exact (hasShiftQuotients_iff.2 ⟨_, _, _, _, h0, h0, hrel, hrel, rfl, rfl,
    fun n k ↦ by simp only [hn, hk, zero_mul, and_self]⟩).isHypergeometricTerm₂

/-- If `Q` and `R` have no zeros on `ℕ × ℤ`, then the reduced form `A / B` of `Q / R` satisfies
`B(n, k) / R(n, k) = A(n, k) / Q(n, k)` on `ℕ × ℤ`. -/
private theorem exists_reduced_evalNK {K : Type*} [Field K] {Q R : MvPolynomial (Fin 2) K}
    (hQ : ∀ (n : ℕ) (k : ℤ), evalNK n k Q ≠ 0) (hR : ∀ (n : ℕ) (k : ℤ), evalNK n k R ≠ 0) :
    ∃ A B : MvPolynomial (Fin 2) K, B ≠ 0 ∧ IsRelPrime A B ∧
      algebraMap _ (RatFunc₂ K) A / algebraMap _ _ B = algebraMap _ _ Q / algebraMap _ _ R ∧
      ∀ (n : ℕ) (k : ℤ), evalNK n k B * (evalNK n k R)⁻¹ = evalNK n k A * (evalNK n k Q)⁻¹ := by
  have hQ0 : Q ≠ 0 := fun h ↦ hQ 0 0 (by simp [h])
  have hR0 : R ≠ 0 := fun h ↦ hR 0 0 (by simp [h])
  obtain ⟨A, B, c, hAB, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors Q hQ0 R
  refine ⟨A, B, right_ne_zero_of_mul hR0, hAB, ?_, fun n k ↦ ?_⟩
  · rw [map_mul, map_mul, mul_div_mul_left _ _ (by simpa using left_ne_zero_of_mul hR0)]
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hR n k) (hQ n k)]
    simp only [evalNK, map_mul]
    ring

/-- If the polynomial `Q` has no zero on `ℕ × ℤ`, then `1 / Q(n, k)` has the shift quotients
`Q(n, k) / Q(n + 1, k)` and `Q(n, k) / Q(n, k + 1)`. -/
theorem hasShiftQuotients_inv_evalNK {K : Type*} [Field K] {Q : MvPolynomial (Fin 2) K}
    (hQ : ∀ (n : ℕ) (k : ℤ), evalNK n k Q ≠ 0) :
    HasShiftQuotients (fun n k ↦ (evalNK n k Q)⁻¹)
      (algebraMap _ _ Q / algebraMap _ _ (RatFunc₂.polyShift 1 0 Q))
      (algebraMap _ _ Q / algebraMap _ _ (RatFunc₂.polyShift 0 1 Q)) := by
  have h₁ (n : ℕ) (k : ℤ) : evalNK n k (RatFunc₂.polyShift 1 0 Q) = evalNK (n + 1) k Q := by
    have h := RatFunc₂.evalNK_polyShift n k 1 0 Q
    rwa [Nat.cast_one, add_zero] at h
  have h₂ (n : ℕ) (k : ℤ) : evalNK n k (RatFunc₂.polyShift 0 1 Q) = evalNK n (k + 1) Q := by
    have h := RatFunc₂.evalNK_polyShift n k 0 1 Q
    rwa [Nat.cast_zero, add_zero] at h
  obtain ⟨A₁, B₁, hB₁, hAB₁, hq₁, hr₁⟩ := exists_reduced_evalNK hQ
    fun n k ↦ by rw [h₁]; exact hQ (n + 1) k
  obtain ⟨A₂, B₂, hB₂, hAB₂, hq₂, hr₂⟩ := exists_reduced_evalNK hQ
    fun n k ↦ by rw [h₂]; exact hQ n (k + 1)
  simp only [h₁] at hr₁
  simp only [h₂] at hr₂
  exact hasShiftQuotients_iff.2 ⟨A₁, B₁, A₂, B₂, hB₁, hB₂, hAB₁, hAB₂, hq₁, hq₂,
    fun n k ↦ ⟨hr₁ n k, hr₂ n k⟩⟩

end TauCeti
