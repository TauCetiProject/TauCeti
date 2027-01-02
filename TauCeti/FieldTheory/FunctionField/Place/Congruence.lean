/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Congruences to constants at a place

A function `t` of `F / k` is *congruent to the constant* `c ∈ k` at a place `P` when
`v_P(t - c) < 1`: it lies in the valuation ring of `P` and its value `t(P)` in the residue field is
`c`. This file collects how congruences to constants behave under the field operations, as used
to compute the value of a rational expression at a place of degree one.

Congruences are preserved by evaluating polynomials in several variables and by quotients with a
denominator congruent to a nonzero constant. In an algebraic function field, an integral function
that is not congruent to `c` is a root, modulo the maximal ideal, of a polynomial that does not
vanish at `c`: the minimal polynomial of its value `t(P)`, which is algebraic over `k` since the
residue field is finite over `k`.

## Main results

* `TauCeti.Place.valuation_aeval_sub_algebraMap_eval_lt_one`: if each `tᵢ ≡ cᵢ`, then
  `p(t) ≡ p(c)` for every polynomial `p` over `k`.
* `TauCeti.Place.ne_zero_and_valuation_div_sub_lt_one`: if `a ≡ α` and `b ≡ β ≠ 0`, then `b ≠ 0`
  and `a / b ≡ α / β`.
* `TauCeti.Place.exists_eval_ne_zero_valuation_aeval_lt_one`: an integral function not congruent
  to `c` is a root, modulo the maximal ideal, of a polynomial that does not vanish at `c`.
-/

public section

open MvPolynomial

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Evaluation commutes with reduction at a place**: if each `t i` is congruent to the constant
`c i` at `P`, then for every polynomial `p` with coefficients in `k`, `p(t)` is congruent to
`p(c)`. -/
theorem valuation_aeval_sub_algebraMap_eval_lt_one {σ : Type*} (P : Place k F) {t : σ → F}
    {c : σ → k} (ht : ∀ i, P.valuation (t i - algebraMap k F (c i)) < 1)
    (p : MvPolynomial σ k) :
    P.valuation (aeval t p - algebraMap k F (MvPolynomial.eval c p)) < 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact P.valuation.map_add_lt hp hq
  | mul_X p i hp =>
    -- `p(t) tᵢ - p(c) cᵢ = (p(t) - p(c)) tᵢ + p(c) (tᵢ - cᵢ)`, and `tᵢ` is integral.
    have hti : P.valuation (t i) ≤ 1 := by
      simpa using P.valuation.map_add_le (ht i).le
        (P.mem_integers_iff.mp (P.algebraMap_mem_integers (c i)))
    rw [map_mul, map_mul, aeval_X, MvPolynomial.eval_X, map_mul,
      show aeval t p * t i - algebraMap k F (MvPolynomial.eval c p) * algebraMap k F (c i) =
        (aeval t p - algebraMap k F (MvPolynomial.eval c p)) * t i +
          algebraMap k F (MvPolynomial.eval c p) * (t i - algebraMap k F (c i)) by ring]
    refine P.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le hp hti
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (P.mem_integers_iff.mp (P.algebraMap_mem_integers _))).trans_lt
        (ht i)

/-- **Two elements congruent to constants have congruent quotients**: if `a ≡ α` and `b ≡ β` at a
place, with `β ≠ 0`, then `b ≠ 0` and `a / b ≡ α / β`. -/
theorem ne_zero_and_valuation_div_sub_lt_one (P : Place k F) {a b : F} {α β : k}
    (ha : P.valuation (a - algebraMap k F α) < 1)
    (hb : P.valuation (b - algebraMap k F β) < 1) (hβ : β ≠ 0) :
    b ≠ 0 ∧ P.valuation (a / b - algebraMap k F (α / β)) < 1 := by
  have hvβ : P.valuation (algebraMap k F β) = 1 := P.isTrivialOn.eq_one β hβ
  have hvα : P.valuation (algebraMap k F α) ≤ 1 :=
    P.mem_integers_iff.mp (P.algebraMap_mem_integers α)
  have hvb : P.valuation b = 1 := by
    rw [show b = algebraMap k F β + (b - algebraMap k F β) by ring,
      Valuation.map_add_eq_of_lt_left _ (hvβ ▸ hb), hvβ]
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hvb
  have hβ' : algebraMap k F β ≠ 0 := (map_ne_zero _).mpr hβ
  refine ⟨hb0, ?_⟩
  -- `a / b - α / β = ((a - α) β - α (b - β)) / (b β)`, whose denominator is a unit.
  rw [map_div₀, show a / b - algebraMap k F α / algebraMap k F β =
      ((a - algebraMap k F α) * algebraMap k F β - algebraMap k F α * (b - algebraMap k F β)) /
        (b * algebraMap k F β) by field_simp; ring, map_div₀, map_mul, hvb, hvβ, mul_one, div_one]
  refine P.valuation.map_sub_lt ?_ ?_ |>.trans_le' le_rfl
  · rw [map_mul, hvβ, mul_one]
    exact ha
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hvα).trans_lt hb

/-- **A function not congruent to `c` is a root of a polynomial that does not vanish at `c`.** If
`t` lies in the valuation ring of a place of an algebraic function field but is not congruent to
`c`, then some polynomial `μ` over `k` has `μ(c) ≠ 0` and `μ(t) ≡ 0`: the minimal polynomial of the
value `t(P)`, whose only possible root in `k` is `t(P)` itself. -/
theorem exists_eval_ne_zero_valuation_aeval_lt_one (hF : IsFunctionField k F) (P : Place k F)
    {t : F} (ht : P.valuation t ≤ 1) (c : k)
    (htc : ¬ P.valuation (t - algebraMap k F c) < 1) :
    ∃ μ : Polynomial k, μ.eval c ≠ 0 ∧ P.valuation (Polynomial.aeval t μ) < 1 := by
  have := P.finiteDimensional_residueField hF
  set T : P.integers := ⟨t, P.mem_integers_iff.mpr ht⟩
  have hτ : IsIntegral k (IsLocalRing.residue P.integers T) := .of_finite k _
  refine ⟨minpoly k (IsLocalRing.residue P.integers T), fun hc ↦ htc ?_, ?_⟩
  · -- A root `c` of the minimal polynomial of `t(P)` is `t(P)`, so `t - c` vanishes at `P`.
    have hroot := minpoly.root hτ hc
    have h0 : IsLocalRing.residue P.integers (T - algebraMap k P.integers c) = 0 := by
      rw [map_sub, ← algebraMap_residueField, hroot, sub_self]
    simpa [T] using (P.residue_eq_zero_iff_valuation_lt_one).mp h0
  · have h0 : IsLocalRing.residue P.integers
        (Polynomial.aeval T (minpoly k (IsLocalRing.residue P.integers T))) = 0 := by
      rw [residue_aeval, minpoly.aeval]
    simpa [T] using (P.residue_eq_zero_iff_valuation_lt_one).mp h0

end TauCeti.Place
