/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.Enumeration
import TauCeti.Combinatorics.SimpleGraph.TwoRegular
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The exponential generating functions of the two-regular labelled graphs

The connected graphs on `m` labelled vertices in which every vertex has exactly two neighbours are
the cycles through all the vertices, and there are `(m - 1)! / 2` of them for `m ≥ 3`. So their
exponential generating function is `∑_{m ≥ 3} Xᵐ / (2 * m)`. These graphs are the components of the
graphs in which every vertex has exactly two neighbours, and the exponential generating function of
the latter is the exponential `exp (∑_{m ≥ 3} Xᵐ / (2 * m))` of this series.

The second series is found here from a recurrence. Let `r n` be the number of graphs on `n` labelled
vertices in which every vertex has exactly two neighbours; the first values are
`1, 0, 0, 1, 3, 12, 70`. The recurrence `r (n + 1) = n * r n + (n choose 2) * r (n - 2)` of
`TauCeti.natCard_ncard_neighborSet_eq_two_succ` says that the generating function `F` of `r` solves
`(1 - X) F' = (X² / 2) F`. So does the exponential, since `(1 - X) ∑_{m ≥ 3} Xᵐ⁻¹ / 2 = X² / 2`,
and a solution is determined by its constant coefficient.

## Main results

* `TauCeti.egf_natCard_connected_ncard_neighborSet_eq_two`: the exponential generating function of
  the numbers of connected graphs on `Fin m` in which every vertex has exactly two neighbours.
* `TauCeti.egf_natCard_ncard_neighborSet_eq_two`: the exponential generating function of the numbers
  of all graphs on `Fin n` in which every vertex has exactly two neighbours, over every commutative
  `ℚ`-algebra.

## References

* H. S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.9, (3.9.1),
  pp. 85–86.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note II.22, (53), p. 133.
-/

public section

open scoped Nat

namespace TauCeti

open PowerSeries

/-- The exponential generating function of the numbers of connected graphs on `Fin m` in which every
vertex has exactly two neighbours is `∑_{m ≥ 3} Xᵐ / (2 * m)`. -/
theorem egf_natCard_connected_ncard_neighborSet_eq_two (R : Type*) [Semiring R] [Algebra ℚ R] :
    egf (fun m ↦ (Nat.card {G : SimpleGraph (Fin m) //
        G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2} : R)) =
      PowerSeries.mk fun m ↦ if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0 := by
  ext m
  rw [coeff_egf, PowerSeries.coeff_mk]
  split_ifs with hm
  · have h := SimpleGraph.two_mul_natCard_connected_ncard_neighborSet_eq_two (V := Fin m) (by simpa)
    rw [Nat.card_fin] at h
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hc := Nat.cast_ne_zero (R := ℚ).2 <|
      right_ne_zero_of_mul (h.trans_ne (m - 1).factorial_ne_zero)
    rw [← Nat.mul_factorial_pred (by omega : m ≠ 0), ← h]
    push_cast
    field_simp
  · simp [SimpleGraph.natCard_connected_ncard_neighborSet_eq_two, hm]

variable (R : Type*) [CommRing R] [Algebra ℚ R]

variable {R} in
/-- The recurrence `r (n + 1) = n * r n + (n choose 2) * r (n - 2)`, as the differential equation
`(1 - X) F' = (X² / 2) F` for the exponential generating function `F` of `r`. -/
private theorem one_sub_X_mul_derivative_egf {r : ℕ → R}
    (hr : ∀ n, r (n + 1) = n * r n + n.choose 2 * r (n - 2)) :
    (1 - X) * d⁄dX (egf r) = C (algebraMap ℚ R (1 / 2)) * X ^ 2 * egf r := by
  have hX : X ^ 2 * egf r = egf fun n ↦ n * (n - 1 : ℕ) * r (n - 2) := by
    rw [sq, mul_assoc, X_mul_egf, X_mul_egf]
    simp only [Nat.sub_sub, mul_assoc, Nat.reduceAdd]
  rw [sub_mul, one_mul, X_mul_derivative_egf, derivative_egf, sub_eq_iff_eq_add', mul_assoc, hX,
    ← smul_eq_C_mul, ← egf_smul, ← egf_add, egf_inj]
  funext n
  have hn : algebraMap ℚ R (1 / 2) * (n * (n - 1 : ℕ)) = (n.choose 2 : ℕ) := by
    have h : (1 / 2 : ℚ) * (n * (n - 1 : ℕ)) = (n.choose 2 : ℕ) := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd two_ne_zero]
      push_cast
      ring
    simpa using congrArg (algebraMap ℚ R) h
  rw [hr, ← hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The series `∑_{m ≥ 3} Xᵐ / (2 * m)` has derivative `∑_{m ≥ 2} Xᵐ / 2 = X² / (2 * (1 - X))`. -/
private theorem one_sub_X_mul_derivative_mk :
    (1 - X) * d⁄dX (PowerSeries.mk fun m : ℕ ↦
        if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0) =
      C (algebraMap ℚ R (1 / 2)) * X ^ 2 := by
  have h (n : ℕ) : coeff n (d⁄dX (PowerSeries.mk fun m : ℕ ↦
      if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0)) =
        if 2 ≤ n then algebraMap ℚ R (1 / 2) else 0 := by
    rw [coeff_derivative, coeff_mk]
    split_ifs with h₁ h₂ h₂
    · have h : (1 / (2 * (n + 1 : ℕ)) * (n + 1 : ℚ)) = 1 / 2 := by
        push_cast
        field_simp
      simpa using congrArg (algebraMap ℚ R) h
    · omega
    · omega
    · simp
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_C_mul, coeff_X_pow]
  cases n with
  | zero => rw [coeff_zero_X_mul, h]; simp
  | succ n =>
    rw [coeff_succ_X_mul, h, h]
    split_ifs <;> first | omega | simp

/-- **Two-regular labelled graphs.** The exponential generating function of the numbers of simple
graphs on `Fin n` in which every vertex has exactly two neighbours is
`exp (∑_{m ≥ 3} Xᵐ / (2 * m))`. -/
theorem egf_natCard_ncard_neighborSet_eq_two :
    egf (fun n ↦
        (Nat.card {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = 2} : R)) =
      (exp R).subst
        (PowerSeries.mk fun m : ℕ ↦ if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0) := by
  let : HasUniqueDiv R := .of_module_rat R
  have hc : constantCoeff (PowerSeries.mk fun m : ℕ ↦
      if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0) = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply]
  refine eq_of_mul_derivative_eq_mul (u := 1 - X) (by simp) ?_
    (one_sub_X_mul_derivative_egf fun n ↦ ?_) ?_
  · rw [constantCoeff_egf, constantCoeff_subst_exp hc]
    simp
  · exact_mod_cast congrArg (Nat.cast (R := R)) (natCard_ncard_neighborSet_eq_two_succ n)
  · rw [derivative_subst_exp (HasSubst.of_constantCoeff_zero' hc), ← mul_assoc,
      one_sub_X_mul_derivative_mk]

end TauCeti
