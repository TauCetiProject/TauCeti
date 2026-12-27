/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat

/-!
# Maynard's rational Gram forms

On the polynomial basis indexed by pairs `(b,c)`, the normalizing integral
and the sum of fibre integrals become rational quadratic forms. This file
defines their entries by the multinomial formula, using all weak compositions,
including the all-zero composition when the exponent of the power sum is zero.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Lemmas 8.1 and 8.2, pp. 409–411.
-/

public section

open Finset

namespace TauCeti.SieveMaynard

/-- Maynard's Lemma 8.1 in multinomial form, including the constant term.
`∫_{ℛ_k} (1 - P₁)^a P_j^b = a! b! / (k + a + j b)! · Σ_{b₁+⋯+b_k=b} ∏ (j bᵢ)! / bᵢ!`. -/
@[expose] def simplexMoment (k a j b : ℕ) : ℚ :=
  (a.factorial * b.factorial : ℚ) / (k + a + j * b).factorial *
    ∑ v ∈ Finset.Nat.antidiagonalTuple k b, ∏ i, ((j * v i).factorial : ℚ) / (v i).factorial

/-- The I-entry of Maynard's Lemma 8.2 between the monomials `(1-P₁)^b P₂^c`, `u = (b, c)`. -/
@[expose] def maynardGramI (k : ℕ) (u v : ℕ × ℕ) : ℚ :=
  simplexMoment k (u.1 + v.1) 2 (u.2 + v.2)

/-- Integrate both monomials in one coordinate using the beta integral.
The resulting entry takes a moment function on the remaining simplex.
This lets us evaluate the same sum using precomputed moments. -/
@[expose] def maynardGramJWith (k : ℕ) (M : ℕ → ℕ → ℚ) (u v : ℕ × ℕ) : ℚ :=
  k * ∑ c₁ ∈ range (u.2 + 1), ∑ c₂ ∈ range (v.2 + 1),
    (u.2.choose c₁ * v.2.choose c₂ : ℚ) *
      ((u.1.factorial * (2 * (u.2 - c₁)).factorial : ℚ) / (u.1 + 2 * (u.2 - c₁) + 1).factorial) *
      ((v.1.factorial * (2 * (v.2 - c₂)).factorial : ℚ) / (v.1 + 2 * (v.2 - c₂) + 1).factorial) *
      M (u.1 + 2 * (u.2 - c₁) + 1 + (v.1 + 2 * (v.2 - c₂) + 1)) (c₁ + c₂)

/-- The entry of Maynard's Lemma 8.2 for the sum over `m` of the coordinate functionals `J_k^(m)`:
`k` times the first-coordinate entry. -/
@[expose] def maynardGramJ (k : ℕ) (u v : ℕ × ℕ) : ℚ :=
  maynardGramJWith k (fun a b ↦ simplexMoment (k - 1) a 2 b) u v

/-- The exponent pairs `(b, c)` with `b + 2c ≤ D`. -/
@[expose] def maynardMonomials (D : ℕ) : Finset (ℕ × ℕ) :=
  (range (D + 1) ×ˢ range (D + 1)).filter fun u ↦ u.1 + 2 * u.2 ≤ D

/-- The quadratic form of a Gram kernel on a finite set of exponent pairs. -/
@[expose] def gramForm (G : ℕ × ℕ → ℕ × ℕ → ℚ) (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℚ) : ℚ :=
  ∑ u ∈ S, ∑ v ∈ S, a u * a v * G u v

end TauCeti.SieveMaynard
