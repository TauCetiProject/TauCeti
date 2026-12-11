/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.GaussSum.Canonical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.JacobiSum.QuadraticChar
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.Duality
import TauCeti.NumberTheory.MulChar.Orthogonality

/-!
# The Hasse–Davenport duplication formula

Let `F` be a finite field of odd characteristic with quadratic character `η`, let `ψ` be an
additive character of `F` and let `χ` be any multiplicative character of `F`, with values in a
commutative ring. Write `g(θ) = g(θ, ψ)` for the Gauss sum. The case `n = 2` of the
Hasse–Davenport product formula is the duplication formula
`g(χ²) g(η) = χ(2)² g(χ) g(χη)`. Against the canonical additive character `ψ_F` of `F`, with
complex values, it reads `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)`.

With values in an integral domain, the formula follows from the Jacobi sum identity
`TauCeti.apply_four_mul_jacobiSum_self`. In general, both sides expand to a double sum of
`c(t, s) χ(t) ψ(s)` with integer coefficients `c(t, s)`. The complex case and the orthogonality of
characters show that the two sides have the same coefficients at each `t ≠ 0`, and `χ(0) = 0`.

## Main results

* `TauCeti.hasseDavenport_two`: `g(χ², ψ) g(η, ψ) = χ(2)² g(χ, ψ) g(χη, ψ)` for every additive
  character `ψ` and every multiplicative character `χ`.
* `MulChar.gauss_mul_gauss_mul_quadraticChar`: `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)` for the canonical
  Gauss sums.

## References

K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Appendix (A.6), p. 19, states the
product formula; the proof here goes through Jacobi sums.
-/

public section

namespace TauCeti

open Finset

/-- Exchange of the two outer and the two inner indices of a fourfold sum. -/
private lemma sum_comm₄ {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_congr rfl fun _ _ ↦ sum_comm

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The duplication formula with values in an integral domain, by the Jacobi sum identity
`TauCeti.apply_four_mul_jacobiSum_self`. -/
private theorem hasseDavenport_two_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (hF : ringChar F ≠ 2) (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSum (χ ^ 2) ψ * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ =
      χ 2 ^ 2 * (gaussSum χ ψ *
        gaussSum (χ * (quadraticChar F).ringHomComp (Int.castRingHom R)) ψ) := by
  set η := (quadraticChar F).ringHomComp (Int.castRingHom R) with hηdef
  have hη : η.IsQuadratic := (quadraticChar_isQuadratic F).comp _
  by_cases h2 : χ ^ 2 = 1
  · -- `χ` is `1` or `η`, and `χ(2)² = χ²(2) = 1`.
    have hχ2 : χ 2 ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, h2, MulChar.one_apply (Ring.two_ne_zero hF).isUnit]
    rw [hχ2, one_mul, h2]
    rcases (χ.isQuadratic_iff_eq_one_or_eq_quadraticChar).mp
      (MulChar.isQuadratic_iff_sq_eq_one.mpr h2) with h | h
    · rw [h, one_mul]
    · rw [h, ← hηdef, ← sq, hη.sq_eq_one, mul_comm]
  have hχχ : χ * χ ≠ 1 := by rwa [← sq]
  have hχη : χ * η ≠ 1 := fun h ↦ h2 (by
    rw [mul_eq_one_iff_eq_inv.mp h, inv_pow, hη.sq_eq_one, inv_one])
  have hχ : χ ≠ 1 := fun h ↦ h2 (by rw [h, one_pow])
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [gaussSum_one_right hχ, gaussSum_one_right (by rwa [sq])]
    ring
  have e1 := jacobiSum_mul_nontrivial hχχ ψ
  have e2 := jacobiSum_mul_nontrivial hχη ψ
  have e3 := apply_four_mul_jacobiSum_self hF hχ
  rw [← hηdef] at e3
  have hg := gaussSum_ne_zero (AddChar.natCast_card_ne_zero_of_ne_one hψ) χ
    (AddChar.IsPrimitive.of_ne_one hψ)
  refine mul_left_cancel₀ hg ?_
  rw [← map_pow, sq, show (2 : F) ^ 2 = 4 by norm_num]
  linear_combination (-gaussSum (χ * χ) ψ) * e2 - gaussSum (χ * χ) ψ * gaussSum (χ * η) ψ * e3
    + gaussSum (χ * η) ψ * χ 4 * e1

/-- The integer coefficient of `χ(t) ψ(s)` in `g(χ², ψ) g(η, ψ) - χ(2)² g(χ, ψ) g(χη, ψ)`. -/
private def dupCoeff (t s : F) : ℤ :=
  ∑ x : F, ∑ y : F, ((if x ^ 2 = t ∧ x + y = s then quadraticChar F y else 0) -
    if 4 * x * y = t ∧ x + y = s then quadraticChar F y else 0)

/-- A double sum of `w x y χ(T x y) ψ(S x y)` is the double sum over `(t, s)` of the integer
coefficient of `χ(t) ψ(s)`. -/
private lemma sum_sum_eq_sum_sum_coeff {R : Type*} [CommRing R] (χ : MulChar F R)
    (ψ : AddChar F R) (w : F → F → ℤ) (T S : F → F → F) :
    ∑ x, ∑ y, (w x y : R) * (χ (T x y) * ψ (S x y)) = ∑ t, ∑ s,
      ((∑ x, ∑ y, if T x y = t ∧ S x y = s then w x y else 0 : ℤ) : R) * (χ t * ψ s) := by
  simp only [Int.cast_sum, sum_mul]
  rw [sum_comm₄]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp [ite_and]

/-- Both sides of the duplication formula as one double sum with the coefficients
`dupCoeff`. -/
private lemma sub_eq_sum_dupCoeff {R : Type*} [CommRing R] (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSum (χ ^ 2) ψ * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ -
      χ 2 ^ 2 * (gaussSum χ ψ *
        gaussSum (χ * (quadraticChar F).ringHomComp (Int.castRingHom R)) ψ) =
      ∑ t, ∑ s, (dupCoeff t s : R) * (χ t * ψ s) := by
  have hL : gaussSum (χ ^ 2) ψ * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ =
      ∑ x, ∑ y, ((quadraticChar F y : ℤ) : R) * (χ (x ^ 2) * ψ (x + y)) := by
    simp only [gaussSum, sum_mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [MulChar.pow_apply' χ two_ne_zero, map_pow, AddChar.map_add_eq_mul,
      MulChar.ringHomComp_apply, Int.coe_castRingHom]
    ring
  have hR : χ 2 ^ 2 * (gaussSum χ ψ *
      gaussSum (χ * (quadraticChar F).ringHomComp (Int.castRingHom R)) ψ) =
      ∑ x, ∑ y, ((quadraticChar F y : ℤ) : R) * (χ (4 * x * y) * ψ (x + y)) := by
    rw [gaussSum, gaussSum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [MulChar.mul_apply, AddChar.map_add_eq_mul, MulChar.ringHomComp_apply,
      Int.coe_castRingHom, map_mul, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
    ring
  rw [hL, hR, sum_sum_eq_sum_sum_coeff χ ψ (fun _ y ↦ quadraticChar F y) (fun x _ ↦ x ^ 2),
    sum_sum_eq_sum_sum_coeff χ ψ (fun _ y ↦ quadraticChar F y) (fun x y ↦ 4 * x * y),
    ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [dupCoeff, sum_sub_distrib, Int.cast_sub, sub_mul]

/-- The coefficients `dupCoeff t s` vanish for `t ≠ 0`: the duplication formula holds for every
complex multiplicative character and every complex additive character, and the orthogonality of
characters extracts each coefficient. -/
private lemma dupCoeff_eq_zero (hF : ringChar F ≠ 2) {t₀ : F} (ht₀ : t₀ ≠ 0) (s₀ : F) :
    dupCoeff t₀ s₀ = 0 := by
  let u := Units.mk0 t₀ ht₀
  have h (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
      ∑ t, ∑ s, (dupCoeff t s : ℂ) * (χ t * ψ s) = 0 := by
    rw [← sub_eq_sum_dupCoeff, sub_eq_zero, hasseDavenport_two_of_isDomain hF]
  have h0 : ∑ χ : MulChar F ℂ, ∑ ψ : AddChar F ℂ, χ⁻¹ u * ψ (-s₀) *
      ∑ t, ∑ s, (dupCoeff t s : ℂ) * (χ t * ψ s) = 0 := by
    simp [h]
  have h1 : ∑ χ : MulChar F ℂ, ∑ ψ : AddChar F ℂ, χ⁻¹ u * ψ (-s₀) *
      ∑ t, ∑ s, (dupCoeff t s : ℂ) * (χ t * ψ s) = ∑ t, ∑ s, (dupCoeff t s : ℂ) *
        ((∑ χ : MulChar F ℂ, χ⁻¹ u * χ t) * ∑ ψ : AddChar F ℂ, ψ (s - s₀)) := by
    simp only [mul_sum]
    rw [sum_comm₄]
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ ?_
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ ↦ sum_congr rfl fun χ _ ↦ ?_
    rw [sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  have hq : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [h1] at h0
  simp only [Units.sum_inv_mul_mulChar_apply_eq_ite, AddChar.sum_apply_eq_ite, sub_eq_zero,
    mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h0
  simpa [u, Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_ne_zero, hq] using h0

/-- **The Hasse-Davenport duplication formula**: in a finite field of odd characteristic, with
`η` the quadratic character, `g(χ², ψ) g(η, ψ) = χ(2)² g(χ, ψ) g(χη, ψ)` for every additive
character `ψ` and every multiplicative character `χ`, with values in any commutative ring. When
`R` is a domain with `2 ≠ 0`, `η` has exact order `2`, and this is the case `n = 2`, `λ = η` of the
product relation `g(χⁿ) ∏_{j=1}^{n-1} g(λʲ) = χ(n)ⁿ ∏_{j=0}^{n-1} g(χλʲ)`. -/
theorem hasseDavenport_two {R : Type*} [CommRing R] (hF : ringChar F ≠ 2) (χ : MulChar F R)
    (ψ : AddChar F R) :
    gaussSum (χ ^ 2) ψ * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ =
      χ 2 ^ 2 * (gaussSum χ ψ *
        gaussSum (χ * (quadraticChar F).ringHomComp (Int.castRingHom R)) ψ) := by
  rw [← sub_eq_zero, sub_eq_sum_dupCoeff]
  refine sum_eq_zero fun t _ ↦ sum_eq_zero fun s _ ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [χ.map_nonunit not_isUnit_zero, zero_mul, mul_zero]
  · rw [dupCoeff_eq_zero hF ht, Int.cast_zero, zero_mul]

end TauCeti

namespace MulChar

open TauCeti.FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The Hasse–Davenport duplication formula for the canonical Gauss sums**: in a finite field of
odd characteristic, with `η` the complex quadratic character, `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)` for
every complex multiplicative character `χ`, including those with `χ² = 1`. -/
theorem gauss_mul_gauss_mul_quadraticChar (hF : ringChar F ≠ 2) (χ : MulChar F ℂ) :
    χ.gauss * (χ * (quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss =
      (χ 4)⁻¹ * ((χ ^ 2).gauss * ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : χ 4 ≠ 0 :=
    ((IsUnit.mk0 (4 : F) (by simpa [show (4 : F) = 2 * 2 by norm_num] using h2)).map χ).ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ h4, gauss_def, gauss_def, gauss_def, gauss_def,
    TauCeti.hasseDavenport_two hF, ← map_pow]
  norm_num

end MulChar
