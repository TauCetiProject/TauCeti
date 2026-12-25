/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.ZMod.Basic
import TauCeti.Dynamics.Cocycle.Return

/-!
# Homogeneous maps between cyclic shifts

The shift by a unit `a` visits every residue class modulo `r`. A coefficient at zero
therefore determines an intertwiner. For the weighted shifts sending index `i` to
`i + a` with factors `p^i / c` and `p^i / d`, a map of degree `k` sends `i` to `i + k`
and its coefficients repeat after `r` steps in the grading. Clearing denominators
gives the equation in `existsUnique_graded_intertwiner_iff`. The return condition
depends on `p` only through `p^r`, and includes noninvertible coefficients.
-/

public section

namespace TauCeti

open Function

variable {r : ℕ} [NeZero r] {a : ZMod r} {N : Type*} [CommMonoid N]

private theorem exists_iterate_add_eq_of_isUnit (ha : IsUnit a) (y : ZMod r) :
    ∃ n : ℕ, (fun i ↦ i + a)^[n] 0 = y := by
  have h (n : ℕ) : (fun i ↦ i + a)^[n] 0 = n * a := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨x, hx⟩ := ha.unit.mulRight.surjective y
  refine ⟨x.val, ?_⟩
  rw [h, ZMod.natCast_zmod_val]
  exact hx

/-- A constant multiplier recurrence on a generating cycle closes up precisely when
its two return factors agree on the prescribed initial value. -/
theorem existsUnique_mul_shift_iff (ha : IsUnit a) (d : Nˣ) (b v : N) :
    (∃! u : ZMod r → N, u 0 = v ∧ ∀ i, u (i + a) * d = b * u i) ↔
      v * (d : N) ^ r = v * b ^ r := by
  simpa only [Finset.prod_const, Finset.card_univ, ZMod.card] using
    existsUnique_intertwiner_iff_mul_prod (fun _ ↦ (d : N)) (fun _ ↦ b)
      (add_left_injective a) (exists_iterate_add_eq_of_isUnit ha) (fun _ ↦ d.isUnit) v

/-- A homogeneous intertwiner of degree `k` with periodic coefficients exists uniquely
for a given initial coefficient precisely when the two weights agree on it after a full
turn. The shift is by `a` in the grading modulo `r`. -/
theorem existsUnique_graded_intertwiner_iff (ha : IsUnit a) (p d : Nˣ) (c v : N) (k : ℤ) :
    (∃! u : ZMod r → N, u 0 = v ∧ ∀ i : ℤ,
      u (i + a) * d * ↑(p ^ i) = c * ↑(p ^ (i + k)) * u i) ↔
      v * (d : N) ^ r = v * (c ^ r * ↑((p ^ r) ^ k)) := by
  have step (u : ZMod r → N) (i : ℤ) :
      u (i + a) * d * ↑(p ^ i) = c * ↑(p ^ (i + k)) * u i ↔
        u (i + a) * d = c * ↑(p ^ k) * u i := by
    rw [add_comm i k, zpow_add, Units.val_mul, ← mul_assoc, mul_right_comm _ _ (u i),
      (p ^ i).isUnit.mul_left_inj]
  have h (u : ZMod r → N) :
      (∀ i : ℤ, u (i + a) * d * ↑(p ^ i) = c * ↑(p ^ (i + k)) * u i) ↔
        ∀ j, u (j + a) * d = c * ↑(p ^ k) * u j := by
    simp only [step]
    constructor
    · intro he j
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
      exact he i
    · exact fun he i ↦ he i
  simp_rw [h]
  have he : (p ^ k) ^ r = (p ^ r) ^ k := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
  rw [existsUnique_mul_shift_iff ha, mul_pow, ← he, Units.val_pow_eq_pow_val]

/-- For invertible weights, some degree admits a unique normalized change of frame
exactly when the return weights have the same class modulo powers of `p ^ r`. -/
theorem exists_degree_graded_intertwiner_iff {G : Type*} [CommGroup G]
    (ha : IsUnit a) (p d c : G) :
    (∃ k : ℤ, ∃! u : ZMod r → G, u 0 = 1 ∧ ∀ i : ℤ,
      u (i + a) * d * p ^ i = c * p ^ (i + k) * u i) ↔
      d ^ r / c ^ r ∈ Subgroup.zpowers (p ^ r) := by
  rw [Subgroup.mem_zpowers_iff]
  refine exists_congr fun k ↦ ?_
  rw [eq_div_iff_mul_eq'', @eq_comm _ (c ^ r * _) (d ^ r)]
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    one_mul] using
    existsUnique_graded_intertwiner_iff ha (Group.isUnit p).unit (Group.isUnit d).unit c 1 k

end TauCeti
