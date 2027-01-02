/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BivariateShift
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
      (t := fun i ↦ F i k) n j fun i _ _ ↦ h i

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

end TauCeti
