/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.Approximation

/-!
# Examples: effective approximation in the gauge charts

The unit hypothesis of `TauCeti.GaugeChart.exists_aeval_equations_eq_zero` cannot be dropped.
In the chart of shape `t^(2,1)`, over a `p`-adically complete ring `A` in which `2` is a unit and
`p ^ 7 ≠ 0` (for instance `ℤ_p` with `p` odd), take `u = e₁₁* = p³`, `x = p³`, `d = y = 1`, and
the coordinates `solved i` solving `G₁, …, G₄`. Then `G₅ = u x ((a - 1) (a - 2) x y - 2 p)`
is `p⁷` times a unit, so the point solves the chart equations modulo `p⁷`; but at every point
congruent to it modulo `p⁴`, `u` and `x` are still `p³` times units and the last factor is `p`
times a unit, so `G₅` is `p⁷` times a unit, which is nonzero. Here `n = 7 > 6`, so only the
hypothesis that `u` is a unit fails.
-/

open MvPolynomial TauCeti.GaugeChart

namespace TauCeti.Examples.GaugeChart

example {A : Type*} [CommRing A] {p : A} [IsAdicComplete (Ideal.span {p}) A]
    (h2 : IsUnit (2 : A)) (hp : p ^ 7 ≠ 0) (a : A) :
    ∃ b : Param → A, ¬IsUnit (aeval b (invertedCoordinate .t21 : MvPolynomial Param A)) ∧
      (∀ i, p ^ 7 ∣ aeval b (equations .t21 a p i)) ∧
      ¬∃ b' : Param → A, (∀ k, p ^ 4 ∣ b' k - b k) ∧ ∀ i, aeval b' (equations .t21 a p i) = 0 := by
  have hpJ : p ∈ Ring.jacobson A :=
    IsAdicComplete.le_jacobson (I := Ideal.span {p}) (Ideal.mem_span_singleton_self p)
  let b : Param → A
    | .solved i => ![-((a - 2) * p ^ 6), (a - 1) * p ^ 3,
        -((a - 1) * (a - 2) * Ring.inverse a * p ^ 3),
        p ^ 6 * ((a - 1) ^ 2 * (a - 2) * Ring.inverse a * p ^ 3 - p)] i
    | .u => p ^ 3
    | .d => 1
    | .x => p ^ 3
    | .y => 1
  refine ⟨b, ?_, ?_, ?_⟩
  · -- `u = p³` is not a unit, since `p` lies in the Jacobson radical and `p ^ 7 ≠ 0`.
    intro hu
    simp only [invertedCoordinate_t21, aeval_X, b] at hu
    have hpu : IsUnit p := (isUnit_pow_iff (by norm_num)).mp hu
    have h01 := Ring.mem_jacobson_iff.mp hpJ (-↑hpu.unit⁻¹)
    rw [mul_neg, hpu.mul_val_inv, neg_add_cancel, isUnit_zero_iff] at h01
    exact hp (by rw [← mul_one (p ^ 7), ← h01, mul_zero])
  · intro i
    -- `G₁, …, G₄` vanish at `b`, and `G₅(b) = p⁷ ((a - 1) (a - 2) p² - 2)`.
    fin_cases i <;>
      simp only [equations_t21, b, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, factor21_t21,
        factor30_t21, aeval_eq_eval, map_add, map_sub, map_mul, map_pow, map_one, eval_X,
        eval_C, mul_one] <;>
      first
      | (convert dvd_zero (p ^ 7) using 1; ring1)
      | exact ⟨(a - 1) * (a - 2) * p ^ 2 - 2, by ring⟩
  · rintro ⟨b', hb', h0⟩
    obtain ⟨r, hr⟩ := hb' .u
    obtain ⟨s, hs⟩ := hb' .x
    have hu : b' .u = p ^ 3 * (p * r + 1) := by linear_combination hr
    have hx : b' .x = p ^ 3 * (p * s + 1) := by linear_combination hs
    have h5 := h0 4
    simp only [equations_four, factor21_t21, factor30_t21, map_mul, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, hu, hx] at h5
    set ε : A := ((h2.unit⁻¹ : Aˣ) : A)
    have hε : 2 * ε = 1 := h2.mul_val_inv
    set z := -(ε * ((a - 1) * (a - 2)) * p * (p * s + 1) * b' .y)
    have hU : IsUnit ((p * r + 1) * (p * s + 1) * (-2 * (p * z + 1))) :=
      ((Ring.mem_jacobson_iff.mp hpJ r).mul (Ring.mem_jacobson_iff.mp hpJ s)).mul
        (h2.neg.mul (Ring.mem_jacobson_iff.mp hpJ z))
    refine hp ((hU.mul_left_eq_zero).mp ?_)
    linear_combination h5 + p ^ 9 * (p * r + 1) * (p * s + 1) ^ 2 * ((a - 1) * (a - 2)) *
      b' .y * hε

end TauCeti.Examples.GaugeChart
