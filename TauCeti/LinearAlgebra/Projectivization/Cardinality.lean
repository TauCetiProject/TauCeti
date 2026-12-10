/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Cardinality and finiteness of projective spaces

Over a finite division ring `k` with `q` elements, the projective space `ℙ(k^n)` has
`(q^n − 1)/(q − 1)` points (`Projectivization.card''`), so `#ℙ(k^n) · (q − 1) ≤ q^n`. This file
states that product bound with `Nat.card` for an arbitrary division ring `k` and an arbitrary
index type `ι`. It holds trivially outside the finite case: when `ι` is infinite, `ℙ(k^ι)` is
infinite, so its `Nat.card` is `0`; when `k` is infinite, `#k − 1` is `0` in `ℕ` (and `−1` in an
ordered ring). Only for finite `k` does it read as the quotient bound `#ℙ(k^ι) ≤ q^{#ι}/(q − 1)`.
This is the form in which the number of lines of `k^n` enters bounds by powers of `q`, such as
those for the step weights of Kneser's neighbour method.

This file also provides the `Fintype` instance on `ℙ k V` when `V` is finite
(`Projectivization.instFintype`), finiteness of the scalar division ring when `ℙ k V` is finite
and `V` has rank at least `2` (`Projectivization.finite_of_finite_of_two_le_rank`), and the
single-point cardinality formula for one-dimensional spaces (`Projectivization.card_of_rank_one`,
`Projectivization.card_of_finrank_one`) without assuming finiteness of `k`.

## Main results

* `Projectivization.instFintype`: noncomputable `Fintype (ℙ k V)` when `V` is finite.
* `Projectivization.finite_of_finite_of_two_le_rank`,
  `Projectivization.finite_of_finite_of_two_le_finrank`: finiteness of `ℙ k V` implies finiteness
  of `k` when `V` has rank or finite dimension at least `2`.
* `Projectivization.card_of_rank_one`, `Projectivization.card_of_finrank_one`,
  `Projectivization.card_of_rank_le_one`: `Nat.card (ℙ k V) = 1` in dimension one, and
  `Nat.card (ℙ k V) = Module.finrank k V` whenever `Module.rank k V ≤ 1`.
* `Projectivization.card_pi_mul_le_pow`: `#ℙ(k^ι) · (#k − 1) ≤ #k^{#ι}` in `ℕ`.
* `Projectivization.cast_card_pi_mul_le_pow`: the same bound read in an ordered ring, with the
  subtraction `#k − 1` taken there.
-/

public section

namespace Projectivization

open scoped Cardinal LinearAlgebra.Projectivization

/-- Noncomputable `Fintype` instance on a projective space over a finite vector space. -/
noncomputable instance instFintype {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    [Finite V] : Fintype (ℙ k V) :=
  @Fintype.ofFinite _ (Projectivization.finite_of_finite k V)

/-- If `ℙ k V` is finite and `V` has rank at least `2`, then the scalar division ring `k` is
finite. -/
theorem finite_of_finite_of_two_le_rank {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] (h : 2 ≤ Module.rank k V) [Finite (ℙ k V)] : Finite k := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have hcard : 2 ≤ #(Module.Basis.ofVectorSpaceIndex k V) := by
    rw [Module.Basis.mk_eq_rank'' b]
    exact h
  have hnontriv : Nontrivial (Module.Basis.ofVectorSpaceIndex k V) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hle : #(Module.Basis.ofVectorSpaceIndex k V) ≤ 1 :=
      Cardinal.le_one_iff_subsingleton.mpr hsub
    exact absurd (hcard.trans hle) (by norm_num)
  obtain ⟨i₀, i₁, hi01⟩ := exists_pair_ne (Module.Basis.ofVectorSpaceIndex k V)
  let f : k → ℙ k V := fun a ↦ mk k (b i₀ + a • b i₁) fun h0 ↦ by
    have hr := congrArg (fun v ↦ b.repr v i₀) h0
    simp [hi01] at hr
  refine Finite.of_injective f fun a c hac ↦ ?_
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff' k _ _ _ _).mp hac
  have h0 := congrArg (fun v ↦ b.repr v i₀) hu
  have h1 := congrArg (fun v ↦ b.repr v i₁) hu
  simp only [map_add, map_smul, b.repr_self, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi01,
    Finsupp.single_eq_of_ne hi01.symm, mul_zero, mul_one, add_zero, zero_add] at h0 h1
  subst h0
  simpa using h1.symm

/-- If `ℙ k V` is finite and `V` has finite dimension at least `2`, then the scalar division
ring `k` is finite. -/
theorem finite_of_finite_of_two_le_finrank {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] (h : 2 ≤ Module.finrank k V) [Finite (ℙ k V)] : Finite k :=
  finite_of_finite_of_two_le_rank <| by
    have : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
    rw [← Module.finrank_eq_rank k V]
    exact Nat.cast_le.mpr h

/-- The projectivization of a vector space of rank `1` has a single point, without assuming `k`
is finite. -/
theorem card_of_rank_one {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    (h : Module.rank k V = 1) : Nat.card (ℙ k V) = 1 := by
  have : Subsingleton (ℙ k V) := subsingleton_of_rank_le_one h.le
  have : Nontrivial V := (rank_pos_iff_nontrivial (R := k)).mp (by rw [h]; exact zero_lt_one)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : Nonempty (ℙ k V) := ⟨mk k v hv⟩
  exact Nat.card_unique

/-- The projectivization of a one-dimensional vector space has a single point, without assuming `k`
is finite. -/
theorem card_of_finrank_one {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    (h : Module.finrank k V = 1) : Nat.card (ℙ k V) = 1 :=
  card_of_rank_one <| by
    have : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
    rw [← Module.finrank_eq_rank k V, h, Nat.cast_one]

/-- When `V` has rank at most `1`, `Nat.card (ℙ k V) = Module.finrank k V`, without assuming `k`
is finite. -/
theorem card_of_rank_le_one {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    (h : Module.rank k V ≤ 1) : Nat.card (ℙ k V) = Module.finrank k V := by
  rcases eq_or_ne (Module.rank k V) 0 with h0 | hne
  · have : Subsingleton V := rank_zero_iff.mp h0
    have : Module.finrank k V = 0 := Module.finrank_eq_zero_of_rank_eq_zero h0
    rw [this, Nat.card_of_isEmpty]
  · have hpos : 0 < Module.rank k V := pos_iff_ne_zero.mpr hne
    have h1 : Module.rank k V = 1 := by
      let b := Module.Basis.ofVectorSpace k V
      rw [← Module.Basis.mk_eq_rank'' b] at hpos ⊢
      exact le_antisymm (by rwa [Module.Basis.mk_eq_rank'' b]) (Cardinal.one_le_iff_pos.mpr hpos)
    have : Module.Finite k V := Module.finite_of_rank_eq_nat (by rw [h1, Nat.cast_one])
    have hfin : Module.finrank k V = 1 := by
      rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank k V, h1, Nat.cast_one]
    rw [card_of_rank_one h1, hfin]

/-- **The number of lines of `k^ι`.** Over a division ring `k`, `#ℙ(k^ι) · (#k − 1) ≤ #k^{#ι}`,
all read with `Nat.card` and with truncated subtraction in `ℕ`. For finite `k` this says that
`ℙ(k^ι)` has at most `#k^{#ι}/(#k − 1)` points; for infinite `k` both `#k` and `#k − 1` are `0`. -/
theorem card_pi_mul_le_pow (k ι : Type*) [DivisionRing k] :
    Nat.card (ℙ k (ι → k)) * (Nat.card k - 1) ≤ Nat.card k ^ Nat.card ι := by
  have hV : Nat.card (ι → k) ≤ Nat.card k ^ Nat.card ι := by
    rcases finite_or_infinite ι with hι | hι
    · rw [Nat.card_fun]
    · rw [Nat.card_eq_zero_of_infinite]
      exact Nat.zero_le _
  exact card k (ι → k) ▸ (Nat.sub_le _ _).trans hV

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

end Projectivization
