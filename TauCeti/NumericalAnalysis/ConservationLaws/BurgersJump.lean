/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

/-!
# Jumps of Burgers' equation

A consequence of the Rankine–Hugoniot condition
`TauCeti.isWeakConservationLaw_singleJump_iff`: for Burgers' equation `∂ₜu + ∂ₓ(u² / 2) = 0`, a
jump from `a` to `b ≠ a` is a weak solution with Riemann datum exactly when its speed is the mean
`(a + b) / 2` of the two states, since `b² / 2 - a² / 2 = ((a + b) / 2) (b - a)`. So the jump from
`1` to `0` is a weak solution with speed `1 / 2` and not with speed `0`.

## Main statements

* `TauCeti.isWeakConservationLaw_burgers_singleJump_iff`: the shock speed of Burgers' equation.

## References

* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter I, Theorem 4.1, p. 32.
-/

public section

noncomputable section

namespace TauCeti

/-- **The shock speed of Burgers' equation.** For `∂ₜu + ∂ₓ(u² / 2) = 0`, the jump from `a` to
`b ≠ a` with speed `s` is a weak solution with Riemann data exactly when `s = (a + b) / 2`. -/
theorem isWeakConservationLaw_burgers_singleJump_iff {a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    IsWeakConservationLaw (fun u ↦ u ^ 2 / 2) (riemannData a b)
        (fun t x ↦ if x < s * t then a else b) ↔ s = (a + b) / 2 := by
  rw [isWeakConservationLaw_singleJump_iff, smul_eq_mul]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  constructor
  · intro h
    apply mul_right_cancel₀ hba
    linear_combination -h
  · rintro rfl
    ring

/-- Burgers' equation: the jump from `1` to `0` has speed `1 / 2`. -/
example : IsWeakConservationLaw (fun u : ℝ ↦ u ^ 2 / 2) (riemannData 1 0)
    (fun t x ↦ if x < 1 / 2 * t then 1 else 0) :=
  (isWeakConservationLaw_burgers_singleJump_iff one_ne_zero _).2 (by norm_num)

/-- Burgers' equation: the stationary jump from `1` to `0` is not a weak solution, since
`f 0 - f 1 = -1 / 2 ≠ 0`. -/
example : ¬IsWeakConservationLaw (fun u : ℝ ↦ u ^ 2 / 2) (riemannData 1 0)
    (fun t x ↦ if x < 0 * t then 1 else 0) := by
  rw [isWeakConservationLaw_burgers_singleJump_iff one_ne_zero]
  norm_num

end TauCeti
