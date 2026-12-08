/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.AddCharacter.Primitive

/-!
# Stationary phase for untwisted Kloosterman sums

Let `R` be a finite commutative ring, `ψ` a primitive additive character of `R` with values in a
domain, and `t ∈ R` with `t * t = 0`. For every `j ∈ R`, the element `1 + t j` is a unit with
inverse `1 - t j`, and the substitution `x ↦ x (1 + t j)` in the
untwisted Kloosterman sum multiplies the term at `x` by `ψ(j t (a x - b x⁻¹))`. The average over
`j ∈ R` of these factors is the indicator of `t (a x - b x⁻¹) = 0`, by the orthogonality of the
primitive character `ψ`. So only the units `x` with `t (a x - b x⁻¹) = 0` contribute:

  `K(1, ψ; a, b) = ∑_{x ∈ Rˣ, t (a x - b x⁻¹) = 0} ψ(a x + b x⁻¹)`.

On `ZMod (p ^ k)` with `t = p ^ h` and `2 h ≥ k`, this is the stationary-phase step of the
evaluation of `S(m, n; p ^ k)` (`TauCeti.NumberTheory.KloostermanSum.PrimePower`): the units
that remain are the solutions of `m x² ≡ n (mod p ^ (k - h))`.

## Main results

* `TauCeti.kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero`: the identity above.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  Chapter 12, §12.3.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [IsDomain R']

/-- For `t * t = 0`, the unit `1 + t j` with inverse `1 - t j`. -/
private def unitOneAddMul {t : R} (ht : t * t = 0) (j : R) : Rˣ where
  val := 1 + t * j
  inv := 1 - t * j
  val_inv := by linear_combination (-(j * j)) * ht
  inv_val := by linear_combination (-(j * j)) * ht

/-- The phase of the term at `x (1 + t j)` is the phase at `x` plus `j t (a x - b x⁻¹)`. -/
private theorem phase_mul_unitOneAddMul {t : R} (ht : t * t = 0) (a b j : R) (x : Rˣ) :
    a * ↑(x * unitOneAddMul ht j) + b * ↑(x * unitOneAddMul ht j)⁻¹ =
      a * x + b * ↑x⁻¹ + j * (t * (a * x - b * ↑x⁻¹)) := by
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [unitOneAddMul, Units.inv_mk, Units.val_mk]
  ring

/-- **Stationary phase.** For `t * t = 0` and a primitive additive character `ψ`, the untwisted
Kloosterman sum `K(1, ψ; a, b)` is the sum of `ψ(a x + b x⁻¹)` over the units `x` with
`t (a x - b x⁻¹) = 0`. -/
theorem kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero [Fintype R] [DecidableEq R]
    {t : R} (ht : t * t = 0) {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) (a b : R) :
    kloostermanSum 1 ψ a b =
      ∑ x : Rˣ with t * (a * x - b * ((x⁻¹ : Rˣ) : R)) = 0,
        ψ (a * x + b * ((x⁻¹ : Rˣ) : R)) := by
  set g : Rˣ → R' := fun x ↦ ψ (a * x + b * ↑x⁻¹)
  set w : Rˣ → R := fun x ↦ t * (a * x - b * ↑x⁻¹)
  have hS : kloostermanSum 1 ψ a b = ∑ x, g x := by
    simp only [kloostermanSum_def, MulChar.one_apply_coe, one_mul, g]
  -- The substitution `x ↦ x (1 + t j)` multiplies the term at `x` by `ψ(j w(x))`.
  have hshift (j : R) : ∑ x, g x = ∑ x, g x * ψ (j * w x) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (unitOneAddMul ht j)) g]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [g, w, Equiv.coe_mulRight]
    rw [phase_mul_unitOneAddMul, AddChar.map_add_eq_mul]
  have hcard : (Fintype.card R : R') * ∑ x, g x = Fintype.card R * ∑ x with w x = 0, g x := by
    calc (Fintype.card R : R') * ∑ x, g x = ∑ j : R, ∑ x, g x * ψ (j * w x) := by
          simp only [← hshift, sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ x, g x * ∑ j : R, ψ (j * w x) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ = Fintype.card R * ∑ x with w x = 0, g x := by
          simp only [AddChar.sum_mulShift _ hψ, sum_filter, mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
  rw [hS]
  -- `#R` is nonzero in `R'` because `ψ` is primitive.
  have hR : (Fintype.card R : R') ≠ 0 := by
    simpa only [Nat.card_eq_fintype_card] using hψ.natCast_card_ne_zero
  exact mul_left_cancel₀ hR hcard

end TauCeti
