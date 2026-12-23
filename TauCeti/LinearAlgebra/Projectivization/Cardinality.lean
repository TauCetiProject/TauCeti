/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The number of points of a projective space

Over a finite division ring `k` with `q` elements, the projective space `ℙ(k^n)` has
`(q^n − 1)/(q − 1)` points (`Projectivization.card''`), so `#ℙ(k^n) · (q − 1) ≤ q^n`. This file
states that product bound with `Nat.card` for an arbitrary division ring `k` and an arbitrary
index type `ι`. It holds trivially outside the finite case: when `ι` is infinite, `ℙ(k^ι)` is
infinite, so its `Nat.card` is `0`; when `k` is infinite, `#k − 1` is `0` in `ℕ` (and `−1` in an
ordered ring). Only for finite `k` does it read as the quotient bound `#ℙ(k^ι) ≤ q^{#ι}/(q − 1)`.
This is the form in which the number of lines of `k^n` enters bounds by powers of `q`, such as
those for the step weights of Kneser's neighbour method.

In the other direction, a projective space of positive dimension has at least three points, over
any division ring.

## Main results

* `Projectivization.card_pi_mul_le_pow`: `#ℙ(k^ι) · (#k − 1) ≤ #k^{#ι}` in `ℕ`.
* `Projectivization.cast_card_pi_mul_le_pow`: the same bound read in an ordered ring, with the
  subtraction `#k − 1` taken there.
* `Projectivization.three_le_enatCard`: `ℙ k V` has at least three points when `1 < rank k V`.
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-- **The number of lines of `k^ι`.** Over a division ring `k`, `#ℙ(k^ι) · (#k − 1) ≤ #k^{#ι}`,
all read with `Nat.card` and with truncated subtraction in `ℕ`. For finite `k` this says that
`ℙ(k^ι)` has at most `#k^{#ι}/(#k − 1)` points; for infinite `k` both `#k` and `#k − 1` are `0`. -/
theorem card_pi_mul_le_pow (k ι : Type*) [DivisionRing k] :
    Nat.card (ℙ k (ι → k)) * (Nat.card k - 1) ≤ Nat.card k ^ Nat.card ι :=
  card k (ι → k) ▸ (Nat.sub_le _ _).trans TauCeti.natCard_fun_le

/-- **The number of lines of `k^ι`, read in an ordered ring.** Over a division ring `k`,
`#ℙ(k^ι) · (#k − 1) ≤ #k^{#ι}` in any ordered ring `R`, with the subtraction taken in `R`: this is
`Projectivization.card_pi_mul_le_pow` when `k` is finite, and for infinite `k` the left side is
`−#ℙ(k^ι) ≤ 0`. -/
theorem cast_card_pi_mul_le_pow (k ι : Type*) [DivisionRing k] {R : Type*} [Ring R]
    [PartialOrder R] [IsOrderedRing R] :
    (Nat.card (ℙ k (ι → k)) : R) * ((Nat.card k : R) - 1) ≤ (Nat.card k : R) ^ Nat.card ι := by
  rcases Nat.eq_zero_or_pos (Nat.card k) with h | h
  · rw [h, Nat.cast_zero, zero_sub, mul_neg_one]
    exact (neg_nonpos.2 (Nat.cast_nonneg _)).trans (pow_nonneg le_rfl _)
  · rw [← Nat.cast_one, ← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.cast_pow]
    exact Nat.mono_cast (card_pi_mul_le_pow k ι)

/-- **A projective space of positive dimension has at least three points**: the lines through `u`,
`v` and `u + v`, for linearly independent vectors `u` and `v`. -/
theorem three_le_enatCard {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    (h : 1 < Module.rank k V) : 3 ≤ ENat.card (ℙ k V) := by
  obtain ⟨u, hu⟩ : ∃ u : V, u ≠ 0 := (rank_pos_iff_exists_ne_zero (R := k)).1 (zero_lt_one.trans h)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_rank h hu
  rw [LinearIndependent.pair_iff] at huv
  have hv : v ≠ 0 := fun hv ↦ one_ne_zero (huv 0 1 (by simp [hv])).2
  have huv0 : u + v ≠ 0 := fun h0 ↦ one_ne_zero (huv 1 1 (by simpa using h0)).1
  have h1 : mk k u hu ≠ mk k v hv := fun h ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ..).1 h
    exact one_ne_zero (huv 1 (-a) (by simp [← ha])).1
  have h2 : mk k u hu ≠ mk k (u + v) huv0 := fun h ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ..).1 h
    obtain ⟨ha1, ha0⟩ := huv (a - 1) a (by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, ← smul_add, ha, sub_self])
    simp [ha0] at ha1
  have h3 : mk k v hv ≠ mk k (u + v) huv0 := fun h ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ..).1 h
    obtain ⟨ha0, ha1⟩ := huv a (a - 1) (by
      rw [sub_smul, one_smul, ← add_sub_assoc, ← smul_add, ha, sub_self])
    simp [ha0] at ha1
  have hinj : Function.Injective ![mk k u hu, mk k v hv, mk k (u + v) huv0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simpa using ENat.card_le_card_of_injective hinj

end Projectivization
