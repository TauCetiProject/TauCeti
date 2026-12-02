/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Specification.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Data.Fin.Basic

/-!
# The swap of two points: weak specification without strong specification

The swap of two points `a ≠ b` has weak specification with every gap bounded by `1`: each gap is
chosen to be `0` or `1` so that the shadowing orbit is at the starting point of the next segment
at the right time. It has no strong specification at any scale below `dist a b`: the segments
`(a, 1), (a, 1)` need `1 + τ` even, and the segments `(a, 1), (b, 1)` need it odd.

The statements are proved for a map `T` with `T^[2] = id` that moves every point to every other
point (`∀ z w, z = w ∨ T z = w`); these hypotheses say that the space has at most two points and
that `T` swaps them.

## Main results

* `TauCeti.Examples.hasWeakSpecification_of_iterate_two`: such a map on a nonempty space has
  weak specification, with gap bound `1` at every scale.
* `TauCeti.Examples.not_hasStrongSpecification_of_iterate_two`: such a map with a point at
  positive distance from its image has no strong specification.

## References

* The Check in §2.2 of the HyperbolicDynamicsAndThermodynamicFormalism roadmap of
  TauCetiRoadmap.
-/

public section

open Function

namespace TauCeti.Examples

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

omit [PseudoMetricSpace X] in
/-- For a map of period two, an iterate depends only on the parity of the number of steps. -/
theorem iterate_mod_two_apply (hT : T^[2] = id) (m : ℕ) (z : X) : T^[m % 2] z = T^[m] z :=
  IsPeriodicPt.iterate_mod_apply (congrFun hT z) m

/-- **The swap has weak specification.** A map `T` with `T^[2] = id` moving every point to every
other point, on a nonempty space, has weak specification, with gap bound `1` at every scale: each
gap is `0` or `1`, chosen so that the parity of the start time of every segment is right. -/
theorem hasWeakSpecification_of_iterate_two [Nonempty X] (hT : T^[2] = id)
    (hswap : ∀ z w : X, z = w ∨ T z = w) : HasWeakSpecification T := by
  refine hasWeakSpecification_iff.2 fun ε hε ↦ ⟨1, fun k x length ↦ ?_⟩
  classical
  let y : X := if h : 0 < k then x ⟨0, h⟩ else Classical.arbitrary X
  let c (z : X) : ℕ := if y = z then 0 else 1
  have hc (z : X) : T^[c z] y = z := by
    by_cases h : y = z
    · simp [c, h]
    · simpa [c, h] using (hswap y z).resolve_left h
  have hc2 (z : X) : c z < 2 := by
    by_cases h : y = z <;> simp [c, h]
  let P (n : ℕ) : ℕ := if h : n < k then c (x ⟨n, h⟩) else 0
  have hP (i : Fin k) : P i = c (x i) := by simp [P, i.isLt]
  have hP0 : (P 0 : ZMod 2) = 0 := by
    by_cases h : 0 < k
    · simp [P, h, c, y]
    · simp [P, h]
  let gap (l : Fin k) : ℕ := ((P (l.val + 1) : ZMod 2) - P l - length l).val
  have hsum : ∀ i : Fin k,
      (P i : ZMod 2) - P 0 = ∑ l ∈ Finset.Iio i, (((length l + gap l : ℕ)) : ZMod 2) := by
    refine (Fin.forall_eq_sum_Iio_iff _ _).2 ⟨fun i hi ↦ by simp [hi], fun i j hij ↦ ?_⟩
    simp only [Nat.cast_add, gap, ZMod.natCast_val, ZMod.cast_id', id, hij]
    ring
  refine ⟨y, gap, fun l ↦ Nat.lt_succ_iff.1 (ZMod.val_lt _), fun i n _ ↦ ?_⟩
  have hmod : (∑ l ∈ Finset.Iio i, (length l + gap l)) % 2 = c (x i) := by
    have h := hsum i
    rw [hP0, sub_zero, ← Nat.cast_sum, hP] at h
    rw [← Nat.mod_eq_of_lt (hc2 (x i))]
    exact ((ZMod.natCast_eq_natCast_iff' _ _ 2).1 h).symm
  rw [add_comm, iterate_add_apply, ← iterate_mod_two_apply hT (∑ l ∈ Finset.Iio i, _) y, hmod,
    hc, dist_self]
  exact hε

/-- **The swap has no strong specification.** If `T^[2] = id`, `T` moves every point to every
other point, and some point `a` has `dist a (T a) > 0`, then `T` has no strong specification:
at the scale `dist a (T a)`, the segments `(a, 1), (a, 1)` need an even gap plus one and the
segments `(a, 1), (T a, 1)` an odd one. -/
theorem not_hasStrongSpecification_of_iterate_two (hT : T^[2] = id)
    (hswap : ∀ z w : X, z = w ∨ T z = w) {a : X} (ha : 0 < dist a (T a)) :
    ¬ HasStrongSpecification T := by
  intro h
  obtain ⟨τ, hτ⟩ := hasStrongSpecification_iff.1 h _ ha
  -- A point within `dist a (T a)` of `a` is `a`, and one within that distance of `T a` is `T a`.
  have hnear {z w : X} (hw : w = a ∨ w = T a) (hz : dist z w < dist a (T a)) : z = w := by
    refine (hswap z w).resolve_right fun hzw ↦ ?_
    have hz' : z = T w := by
      rw [← hzw]
      exact (show T (T z) = z from congrFun hT z).symm
    rcases hw with rfl | rfl
    · rw [hz', dist_comm] at hz
      exact lt_irrefl _ hz
    · rw [hz', show T (T a) = a from congrFun hT a] at hz
      exact lt_irrefl _ hz
  -- Shadow two segments of length one starting at `w₀`, `w₁`.
  have hshadow (w : Fin 2 → X) (hw : ∀ i, w i = a ∨ w i = T a) : T^[1 + τ] (w 0) = w 1 := by
    obtain ⟨y, hy⟩ := hτ 2 w fun _ ↦ 1
    have h0 : y = w 0 := hnear (hw 0) (by simpa using hy 0 0 Nat.one_pos)
    have h1 := hnear (hw 1) (by simpa [Fin.card_Iio] using hy 1 0 Nat.one_pos)
    rwa [h0] at h1
  have heven := hshadow ![a, a] (by simp [Fin.forall_fin_two])
  have hodd := hshadow ![a, T a] (by simp [Fin.forall_fin_two])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heven hodd
  rw [heven] at hodd
  rw [← hodd, dist_self] at ha
  exact lt_irrefl _ ha

end TauCeti.Examples
