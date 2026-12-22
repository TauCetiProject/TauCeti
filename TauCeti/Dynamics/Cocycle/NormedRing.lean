/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import TauCeti.Dynamics.Cocycle.Basic

/-!
# Norm bounds for cocycles in a seminormed ring

For a cocycle `A_n(x) = A(T^{n-1} x) ⋯ A(x)` with values in a seminormed ring, submultiplicativity
of the norm bounds `log⁺ ‖A_n(x)‖` by the Birkhoff sum of `log⁺ ‖A‖`, and, when the factors along
the orbit are units, `log⁺ ‖A_n(x)⁻¹‖` by the Birkhoff sum of `log⁺ ‖A⁻¹‖`.

## Main results

* `TauCeti.posLog_norm_cocycle_le_birkhoffSum`,
  `TauCeti.posLog_norm_inverse_cocycle_le_birkhoffSum`: `log⁺ ‖A_n‖` and `log⁺ ‖A_n⁻¹‖` are at
  most the Birkhoff sums of `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖`, for `n > 0`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, (10.6)–(10.9), pp. 207–208.
-/

public section

open scoped Ring

namespace TauCeti

variable {Ω : Type*} {T : Ω → Ω}

section NormedRing

variable {R : Type*} [SeminormedRing R] {A : Ω → R}

/-- For a cocycle in a seminormed ring, `log⁺ ‖A_n(x)‖` is at most the `n`-th Birkhoff sum of
`log⁺ ‖A‖`, for `n > 0`. -/
theorem posLog_norm_cocycle_le_birkhoffSum (A : Ω → R) (T : Ω → Ω) {n : ℕ} (hn : 0 < n) (x : Ω) :
    Real.posLog ‖cocycle A T n x‖ ≤ birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [cocycle_succ, birkhoffSum_succ, add_comm]
    calc Real.posLog ‖A (T^[n] x) * cocycle A T n x‖
        ≤ Real.posLog (‖A (T^[n] x)‖ * ‖cocycle A T n x‖) :=
          Real.posLog_le_posLog (by linarith [norm_nonneg (A (T^[n] x) * cocycle A T n x)])
            (norm_mul_le _ _)
      _ ≤ _ := Real.posLog_mul.trans (add_le_add_right ih _)

/-- For a cocycle in a seminormed ring with invertible factors along the orbit of `x`,
`log⁺ ‖A_n(x)⁻¹‖` is at most the `n`-th Birkhoff sum of `log⁺ ‖A⁻¹‖`, for `n > 0`. -/
theorem posLog_norm_inverse_cocycle_le_birkhoffSum {n : ℕ} (hn : 0 < n) {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    Real.posLog ‖(cocycle A T n x)⁻¹ʳ‖ ≤ birkhoffSum T (fun y ↦ Real.posLog ‖(A y)⁻¹ʳ‖) n x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [cocycle_succ, birkhoffSum_succ, Ring.inverse_mul (.inl (hx n n.lt_succ_self))]
    calc Real.posLog ‖(cocycle A T n x)⁻¹ʳ * (A (T^[n] x))⁻¹ʳ‖
        ≤ Real.posLog (‖(cocycle A T n x)⁻¹ʳ‖ * ‖(A (T^[n] x))⁻¹ʳ‖) :=
          Real.posLog_le_posLog
            (by linarith [norm_nonneg ((cocycle A T n x)⁻¹ʳ * (A (T^[n] x))⁻¹ʳ)])
            (norm_mul_le _ _)
      _ ≤ _ := Real.posLog_mul.trans
        (add_le_add_left (ih fun j hj ↦ hx j (hj.trans n.lt_succ_self)) _)

end NormedRing

end TauCeti
