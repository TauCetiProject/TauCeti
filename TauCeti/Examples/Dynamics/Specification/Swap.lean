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
import TauCeti.Data.Fin.PartialProd

/-!
# The swap of two points: weak specification without strong specification

The swap of two points has weak specification but no strong specification.

The statements are proved for a map `T` that moves every point to every other point
(`∀ z w, z = w ∨ T z = w`); this says that the space has at most two points and that `T` swaps
them. In particular `T^[2] = id`.

## Main results

* `TauCeti.Examples.involutive_of_eq_or_apply_eq`: such a map is its own inverse.
* `TauCeti.Examples.hasWeakSpecification_of_eq_or_apply_eq`: such a map on a nonempty space has
  weak specification.
* `TauCeti.Examples.not_hasStrongSpecification_of_eq_or_apply_eq`: such a map with a point `a`
  satisfying `0 < dist a (T a)` has no strong specification.

## Implementation notes

The proof of weak specification takes every gap to be `0` or `1`, chosen so that the shadowing
orbit is at the starting point of the next segment at the right time. Strong specification fails
at the scale `dist a (T a)`: with a constant gap `τ`, the segments `(a, 1), (a, 1)` need `1 + τ`
even, and the segments `(a, 1), (T a, 1)` need it odd.
-/

public section

open Function

namespace TauCeti.Examples

variable {X : Type*} {T : X → X}

/-- A map that moves every point to every other point is its own inverse. -/
theorem involutive_of_eq_or_apply_eq (hswap : ∀ z w : X, z = w ∨ T z = w) :
    Involutive T :=
  fun z ↦ (hswap (T z) z).elim (fun h ↦ by rw [h, h]) id

variable [PseudoMetricSpace X]

/-- **The swap has weak specification.** A map `T` on a nonempty space that moves every point
to every other point has weak specification. -/
theorem hasWeakSpecification_of_eq_or_apply_eq [Nonempty X]
    (hswap : ∀ z w : X, z = w ∨ T z = w) : HasWeakSpecification T := by
  have hT : T^[2] = id := involutive_iff_iter_2_eq_id.1 (involutive_of_eq_or_apply_eq hswap)
  -- Every gap is `0` or `1`, chosen so that the parity of the start time of every segment is
  -- right.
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
  rw [add_comm, iterate_add_apply,
    ← IsPeriodicPt.iterate_mod_apply (congrFun hT y) (∑ l ∈ Finset.Iio i, _), hmod, hc, dist_self]
  exact hε

/-- **The swap has no strong specification.** If `T` moves every point to every other point and
some point `a` has `0 < dist a (T a)`, then `T` has no strong specification. -/
theorem not_hasStrongSpecification_of_eq_or_apply_eq
    (hswap : ∀ z w : X, z = w ∨ T z = w) {a : X} (ha : 0 < dist a (T a)) :
    ¬ HasStrongSpecification T := by
  have hinv : Involutive T := involutive_of_eq_or_apply_eq hswap
  -- At the scale `dist a (T a)`, the segments `(a, 1), (a, 1)` need an even gap plus one and the
  -- segments `(a, 1), (T a, 1)` an odd one.
  intro h
  obtain ⟨τ, hτ⟩ := hasStrongSpecification_iff.1 h _ ha
  -- A point within `dist a (T a)` of `a` is `a`, and one within that distance of `T a` is `T a`.
  have hnear {z w : X} (hw : w = a ∨ w = T a) (hz : dist z w < dist a (T a)) : z = w := by
    refine (hswap z w).resolve_right fun hzw ↦ ?_
    have hz' : z = T w := by
      rw [← hzw]
      exact (hinv z).symm
    rcases hw with rfl | rfl
    · rw [hz', dist_comm] at hz
      exact lt_irrefl _ hz
    · rw [hz', hinv a] at hz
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
