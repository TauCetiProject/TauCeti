/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism
import TauCeti.Dynamics.PeriodicPts.MinimalPeriodCard

/-!
# Points of minimal period `m` of a toral endomorphism

Let `A` be a square integer matrix and `f_A = TauCeti.toralEndomorphism A` the endomorphism of the
torus `UnitAddTorus ι` it induces. For every `k`, the `Nat.card` of the set of fixed points of
`f_A^k` is `|det (1 - A ^ k)|` (`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`); both
are `0` when there are infinitely many fixed points. If
`det (1 - A ^ m) ≠ 0`, then `f_A^m` has finitely many fixed points, and for `m ≠ 0` Möbius
inversion on the divisors of `m` (`Function.natCard_setOfPred_minimalPeriod_eq_sum_moebius`)
counts the points of minimal period `m`:

`#{x | minimalPeriod f_A x = m} = ∑_{k ∣ m} μ (m / k) |det (1 - A ^ k)|`

(`TauCeti.natCard_setOfPred_minimalPeriod_toralEndomorphism_eq_sum_moebius`). The points of
minimal period `m` form orbits of `m` points each, so `m` divides this integer
(`Matrix.dvd_sum_moebius_mul_abs_det_one_sub_pow`). For `m = 0` the hypothesis
`det (1 - A ^ 0) = det 0 ≠ 0` holds only when `ι` is empty; then no point has minimal period `0`,
and both statements hold with both sides `0`.

The hypothesis `det (1 - A ^ m) ≠ 0` is needed for the count. For the `1 × 1` matrix `A = (-1)`
and `m = 2`, `f_A` is the map `x ↦ -x` of the circle, all of whose points except `0` and `1/2`
have minimal period `2`, so `Nat.card` gives `0`, while the sum is `-|det (1 - A)| = -2`.

## Main statements

* `TauCeti.natCard_setOfPred_minimalPeriod_toralEndomorphism_eq_sum_moebius`: the number of
  points of minimal period `m` of `f_A` is `∑_{k ∣ m} μ (m / k) |det (1 - A ^ k)|`.
* `Matrix.dvd_sum_moebius_mul_abs_det_one_sub_pow`: `m` divides this sum.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, arXiv:0808.3489v1 (2008), equations (2) and (3).
-/

public section

open Function
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Points of minimal period `m` of a toral endomorphism.** If `det (1 - A ^ m) ≠ 0`, the
number of points of minimal period `m` of the toral endomorphism of `A` is
`∑_{k ∣ m} μ (m / k) |det (1 - A ^ k)|`. For `m = 0` the hypothesis says that `ι` is empty, and
both sides are `0`. -/
theorem natCard_setOfPred_minimalPeriod_toralEndomorphism_eq_sum_moebius (A : Matrix ι ι ℤ)
    {m : ℕ} (h : (1 - A ^ m).det ≠ 0) :
    (Nat.card {x | minimalPeriod (toralEndomorphism A) x = m} : ℤ) =
      ∑ k ∈ m.divisors, μ (m / k) * |(1 - A ^ k).det| := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- `det (1 - A ^ 0) = det 0` is nonzero only on the empty index type.
    have : IsEmpty ι := not_nonempty_iff.1 fun _ ↦ h (by rw [pow_zero, sub_self, Matrix.det_zero])
    have hS : {x : UnitAddTorus ι | minimalPeriod (toralEndomorphism A) x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ one_ne_zero <|
        (minimalPeriod_eq_one_of_subsingleton (f := toralEndomorphism A) (x := x)).symm.trans hx
    rw [hS, Nat.card_coe_set_eq, Set.ncard_empty, Nat.divisors_zero, Finset.sum_empty,
      Nat.cast_zero]
  have hfin : (ptsOfPeriod (toralEndomorphism A) m).Finite := by
    rw [ptsOfPeriod_eq_fixedPoints_iterate]
    exact (finite_fixedPoints_iterate_toralEndomorphism_iff A m).2 h
  rw [natCard_setOfPred_minimalPeriod_eq_sum_moebius hm hfin]
  simp only [ptsOfPeriod_eq_fixedPoints_iterate, natCard_fixedPoints_iterate_toralEndomorphism,
    Int.natCast_natAbs]

/-- **Divisibility of the orbit counts of a toral endomorphism.** If `det (1 - A ^ m) ≠ 0`, then
`m` divides `∑_{k ∣ m} μ (m / k) |det (1 - A ^ k)|`, the number of points of minimal period `m`
of the toral endomorphism of `A`. -/
theorem _root_.Matrix.dvd_sum_moebius_mul_abs_det_one_sub_pow (A : Matrix ι ι ℤ) {m : ℕ}
    (h : (1 - A ^ m).det ≠ 0) :
    (m : ℤ) ∣ ∑ k ∈ m.divisors, μ (m / k) * |(1 - A ^ k).det| := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.divisors_zero, Finset.sum_empty]
    exact dvd_zero _
  rw [← natCard_setOfPred_minimalPeriod_toralEndomorphism_eq_sum_moebius A h]
  exact Int.natCast_dvd_natCast.2 (dvd_natCard_setOfPred_minimalPeriod_eq hm)

end TauCeti
