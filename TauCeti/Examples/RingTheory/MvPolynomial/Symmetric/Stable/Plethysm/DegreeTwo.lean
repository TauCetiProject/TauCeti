/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Degree.Two
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Omega

/-!
# Plethysms of degree four and of degree two

The Schur expansions of the four plethysms of `h₂` and `e₂` with each other over `ℤ`, the cases
`n = 2` of the expansions of `h₂[hₙ]`, `e₂[hₙ]`, `h₂[eₙ]` and `e₂[eₙ]`:

* `h₂[h₂] = s_(4) + s_(2,2)`, `e₂[h₂] = s_(3,1)`, `h₂[e₂] = s_(1,1,1,1) + s_(2,2)` and
  `e₂[e₂] = s_(2,1,1)`, so that plethysm is not commutative: `h₂[e₂] ≠ e₂[h₂]`;
* the sum of the four is `(p₁⁴ + p₂²) / 2`;
* `ω(h₂[h₂]) = h₂[e₂]`, for the inner function `h₂` of even degree, while `ω(h₂[h₁]) = e₂[e₁]`,
  for the inner function `h₁` of odd degree.

Schur positivity of only one of `f` and `g` does not guarantee that of `f[g]`:
`p₂[p₁] = s_(2) - s_(1,1)`, where `g = p₁` is Schur positive, and
`h₂[p₂] = s_(4) - s_(3,1) + s_(2,2)`, where `f = h₂` is.

The outer function `h₂` is not linear in its argument: `h₂[2 p₁] = 2 h₂ + h₁²`, and
`h₂[q p₁] = q² h₂` for a line element `q` of a special λ-ring of coefficients.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti.Examples

open _root_.DirectSum TauCeti.SymmetricFunction TauCeti.PreLambdaStructure
open TauCeti.Nat.Partition (ones singletonSecondRow twoRow conjugate_indiscrete
  conjugate_twoRow_zero_two)

/-- `h₂[h₂] = s_(4) + s_(2,2)`. -/
theorem plethysm_hsymm_two_hsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (.indiscrete 4)) + of _ 4 (stableSchur ℤ (twoRow 0 2)) := by
  rw [plethysm_stableHsymm_of_stableHsymm_two isLine_binomial_one,
    show ({p ∈ Finset.antidiagonal 2 | Even p.2} : Finset (ℕ × ℕ)) = {(2, 0), (0, 2)} by decide,
    Finset.sum_pair (by decide), ← Nat.Partition.twoRow_zero]
  -- Only the numerals are left to evaluate, `2 * 2 + 2 * 0 = 4` and `2 * 0 + 2 * 2 = 4`.
  rfl

/-- `e₂[h₂] = s_(3,1)`. -/
theorem plethysm_hsymm_two_esymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) = of _ 4 (stableSchur ℤ (singletonSecondRow 2)) := by
  rw [plethysm_stableHsymm_of_stableEsymm_two isLine_binomial_one,
    show ({p ∈ Finset.antidiagonal 2 | Odd p.2} : Finset (ℕ × ℕ)) = {(1, 1)} by decide,
    Finset.sum_singleton, ← Nat.Partition.twoRow_one]
  -- Only the numeral `2 * 1 + 2 * 1 = 4` is left to evaluate.
  rfl

/-- `h₂[e₂] = s_(1,1,1,1) + s_(2,2)`. -/
theorem plethysm_esymm_two_hsymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (ones 4)) + of _ 4 (stableSchur ℤ (twoRow 0 2)) := by
  rw [plethysm_stableEsymm_of_stableHsymm_two isLine_binomial_one,
    show ({p ∈ Finset.antidiagonal 2 | Even p.1} : Finset (ℕ × ℕ)) = {(2, 0), (0, 2)} by decide,
    Finset.sum_pair (by decide), ← conjugate_indiscrete, ← Nat.Partition.twoRow_zero,
    ← conjugate_twoRow_zero_two]
  -- Only the numerals are left to evaluate, `2 * 2 + 2 * 0 = 4` and `2 * 0 + 2 * 2 = 4`.
  rfl

/-- `e₂[e₂] = s_(2,1,1)`, the Schur function of the conjugate of `(3, 1)`. -/
theorem plethysm_esymm_two_esymm_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (singletonSecondRow 2).conjugate) := by
  rw [plethysm_stableEsymm_of_stableEsymm_two isLine_binomial_one,
    show ({p ∈ Finset.antidiagonal 2 | Odd p.1} : Finset (ℕ × ℕ)) = {(1, 1)} by decide,
    Finset.sum_singleton, ← Nat.Partition.twoRow_one]
  -- Only the numeral `2 * 1 + 2 * 1 = 4` is left to evaluate.
  rfl

/-- **Plethysm is not commutative**: `h₂[e₂] ≠ e₂[h₂]`. The two differ in the coefficient of
`s_(3,1)`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) ≠
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) := by
  rw [plethysm_esymm_two_hsymm_two, plethysm_hsymm_two_esymm_two, ← map_add]
  intro h
  have h := congrArg (fun x => (stableSchurBasis ℤ 4).repr x (singletonSecondRow 2))
    (of_injective 4 h)
  have h₁ : ones 4 ≠ singletonSecondRow 2 := fun h => by
    simpa using congrArg (fun μ : Nat.Partition 4 => μ.parts.card) h
  have h₂ : twoRow 0 2 ≠ singletonSecondRow 2 := fun h => by
    simpa using congrArg (fun μ : Nat.Partition 4 => μ.parts.count 1) h
  simp [h₁, h₂] at h

/-- `p₂ = h₂ - e₂ = s_(2) - s_(1,1)`. As `p₂ = p₂[p₁]`, a plethysm `f[g]` with `g` Schur positive
need not be Schur positive when `f` is not. -/
theorem psum_two_eq_stableSchur_sub :
    (of _ 2 (stablePsum ℤ two_ne_zero) : SymmetricFunction ℤ) =
      of _ 2 (stableSchur ℤ (.indiscrete 2)) - of _ 2 (stableSchur ℤ (ones 2)) := by
  have h := plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two ℤ
    (Λ := symmetricFunction (binomial ℤ)) (of _ 1 (stablePsum ℤ one_ne_zero))
  rw [plethysm_stablePsum_one isLine_binomial_one, symmetricFunction_binomial_adams_apply,
    adams_of_stablePsum_one, AlgHom.id_apply, AlgHom.id_apply] at h
  rw [stableSchur_indiscrete, stableSchur_ones, h]

/-- The sum of the four plethysms is `(p₁⁴ + p₂²) / 2`. -/
example :
    2 * (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
          (of _ 2 (stableHsymm ℤ 2)) +
        plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
          (of _ 2 (stableEsymm ℤ 2)) +
        plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
          (of _ 2 (stableHsymm ℤ 2)) +
        plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
          (of _ 2 (stableEsymm ℤ 2))) =
      of _ 1 (stablePsum ℤ one_ne_zero) ^ 4 + of _ 2 (stablePsum ℤ two_ne_zero) ^ 2 := by
  have hsq (g : SymmetricFunction ℤ) :=
    plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two ℤ
      (Λ := symmetricFunction (binomial ℤ)) g
  have hp := hsq (of _ 1 (stablePsum ℤ one_ne_zero))
  rw [plethysm_stablePsum_one isLine_binomial_one, AlgHom.id_apply, AlgHom.id_apply] at hp
  -- The four plethysms are the two squares `h₂² = h₂[h₂] + e₂[h₂]` and `e₂² = h₂[e₂] + e₂[e₂]`.
  have hh := hsq (of _ 2 (stableHsymm ℤ 2))
  have he := hsq (of _ 2 (stableEsymm ℤ 2))
  rw [psum_two_eq_stableSchur_sub, stableSchur_indiscrete, stableSchur_ones]
  linear_combination 2 * hh + 2 * he +
    (of _ 2 (stableHsymm ℤ 2) + of _ 2 (stableEsymm ℤ 2) +
      of _ 1 (stablePsum ℤ one_ne_zero) ^ 2) * hp

/-- `h₂[p₂] = s_(4) - s_(3,1) + s_(2,2)`: the plethysm of a Schur positive outer function with an
inner function that is not Schur positive need not be Schur positive. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stablePsum ℤ two_ne_zero))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableSchur ℤ (.indiscrete 4)) - of _ 4 (stableSchur ℤ (singletonSecondRow 2)) +
        of _ 4 (stableSchur ℤ (twoRow 0 2)) := by
  rw [plethysm_stablePsum isLine_binomial_one, ← symmetricFunction_binomial_adams_apply,
    ← plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two ℤ,
    plethysm_hsymm_two_hsymm_two, plethysm_hsymm_two_esymm_two]
  ring

/-- `ω(h₂[h₂]) = h₂[e₂]`: the degree of the inner function `h₂` is even, so `ω` does not change the
outer function. -/
example :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2))) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) := by
  rw [omega_plethysm_of_even even_two, omega_of_stableHsymm]

/-- `ω(h₂[h₁]) = e₂[e₁]`: the degree of the inner function `h₁` is odd, so `ω` changes the outer
function too. -/
example :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 1 (stableHsymm ℤ 1))
        (of _ 2 (stableHsymm ℤ 2))) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 1 (stableEsymm ℤ 1))
        (of _ 2 (stableEsymm ℤ 2)) := by
  rw [omega_plethysm_of_odd odd_one, omega_of_stableHsymm, omega_of_stableHsymm]

/-- `h₂[2 p₁] = 2 h₂ + h₁²`. -/
example :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (2 * of _ 1 (stablePsum ℤ one_ne_zero))
        (of _ 2 (stableHsymm ℤ 2)) =
      2 * of _ 2 (stableHsymm ℤ 2) + of _ 1 (stableHsymm ℤ 1) ^ 2 := by
  rw [two_mul, plethysm_add_of_stableHsymm, plethysm_stablePsum_one isLine_binomial_one]
  simp [Finset.Nat.antidiagonal_succ]
  ring

/-- `h₂[q p₁] = q² h₂` for a line element `q` of the coefficients, a special λ-ring. -/
example {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} (hΛ : Λ.IsSpecial) {q : A}
    (hq : Λ.IsLine q) :
    plethysm A (symmetricFunction Λ)
        (algebraMap A (SymmetricFunction A) q * of _ 1 (stablePsum A one_ne_zero))
        (of _ 2 (stableHsymm A 2)) =
      algebraMap A (SymmetricFunction A) q ^ 2 * of _ 2 (stableHsymm A 2) := by
  rw [plethysm_mul_of_isLine (isSpecial_symmetricFunction hΛ)
    (isLine_symmetricFunction_algebraMap hq), plethysm_stablePsum_one hΛ.isLine_one,
    AlgHom.id_apply]

end TauCeti.Examples
