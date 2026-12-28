/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ENat.Lattice
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.NumberTheory.LucasSequence.Divisibility
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.QuantumGroups.QuantumInteger.Exchange
import Mathlib.Tactic.LinearCombination

/-!
# Quantum order of a loop parameter

The quantum order of `δ` is the least positive index at which the quantum integer `[n]`
vanishes, or `⊤` if every positive-index quantum integer is nonzero. Using extended natural
numbers keeps the generic case separate from index zero, where `[0]` always vanishes.

`quantumOrder_eq_natCast_iff` characterizes a finite quantum order by vanishing at that index
and nonvanishing below it. `lt_quantumOrder_iff` converts the finite nonvanishing conditions
used in Jones–Wenzl recursions and semisimplicity criteria into an order bound. The definition
works over every commutative ring, including positive characteristic, and is preserved by
injective ring homomorphisms.

The vanishing indices are governed by the first one. If `[m] = 0`, then `[m + 1]² = 1` and
`[n + m] = [m + 1] [n]` (`qInt_add_of_qInt_eq_zero`), and `[m - k] = -[m + 1] [k]` for `k ≤ m`
(`qInt_sub_of_qInt_eq_zero`). The quantum integers are the Lucas sequence
`Uₙ(δ, 1)` (`qInt_eq_lucasU`), whose strong divisibility shows that the vanishing indices are closed
under greatest common divisors (`qInt_gcd_eq_zero`). At finite quantum order they are exactly its
multiples (`qInt_eq_zero_iff_of_quantumOrder_eq`). At an index coprime to a vanishing index the
quantum integer is a unit (`isUnit_qInt_of_coprime`).
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-! ### Vanishing indices -/

/-- If `[m] = 0`, then `[m + 1]` is a square root of one. -/
theorem qInt_add_one_sq_of_qInt_eq_zero {δ : R} {m : ℕ} (h : qInt R δ m = 0) :
    qInt R δ (m + 1) ^ 2 = 1 := by
  simpa [h, add_comm 1 m, sq, eq_comm] using qInt_add_qInt_mul_qInt δ 1 m

/-- If `[m] = 0`, then a shift of the index by `m` multiplies every quantum integer by
`[m + 1]`, whose square is one (`TauCeti.qInt_add_one_sq_of_qInt_eq_zero`). -/
theorem qInt_add_of_qInt_eq_zero {δ : R} {m : ℕ} (h : qInt R δ m = 0) (n : ℕ) :
    qInt R δ (n + m) = qInt R δ (m + 1) * qInt R δ n := by
  have hn := qInt_add_qInt_mul_qInt δ n m
  rw [h, zero_mul, add_zero] at hn
  rw [hn, ← mul_assoc, ← sq, qInt_add_one_sq_of_qInt_eq_zero h, one_mul]

/-- If `[m] = 0`, then the reflection `k ↦ m - k` of the index multiplies every quantum integer by
`-[m + 1]`, whose square is one (`TauCeti.qInt_add_one_sq_of_qInt_eq_zero`). -/
theorem qInt_sub_of_qInt_eq_zero {δ : R} {m k : ℕ} (h : qInt R δ m = 0) (hk : k ≤ m) :
    qInt R δ (m - k) = -(qInt R δ (m + 1) * qInt R δ k) := by
  have := qInt_add_qInt_mul_qInt δ (m - k) k
  rw [Nat.sub_add_cancel hk, h, mul_zero] at this
  linear_combination this

/-- If `[m] = 0`, then the squares of the quantum integers are periodic of period `m`. -/
theorem periodic_qInt_sq_of_qInt_eq_zero {δ : R} {m : ℕ} (h : qInt R δ m = 0) :
    Function.Periodic (fun n ↦ qInt R δ n ^ 2) m := fun n ↦ by
  simp only [qInt_add_of_qInt_eq_zero h, mul_pow, qInt_add_one_sq_of_qInt_eq_zero h, one_mul]

/-- The quantum integers at `δ` are the Lucas sequence `Uₙ(δ, 1)`. -/
theorem qInt_eq_lucasU (δ : R) (n : ℕ) : qInt R δ n = lucasU δ 1 n := by
  cases n with
  | zero => simp
  | succ n => rw [qInt_def, lucasU_one_right_succ_eq_chebyshev_S_eval, Nat.cast_add_one,
      add_sub_cancel_right]

/-- The vanishing indices of the quantum integers are closed under greatest common divisors. -/
theorem qInt_gcd_eq_zero {δ : R} {m n : ℕ} (hm : qInt R δ m = 0) (hn : qInt R δ n = 0) :
    qInt R δ (m.gcd n) = 0 := by
  rw [qInt_eq_lucasU] at hm hn ⊢
  rw [← Ideal.span_singleton_eq_bot,
    ← span_pair_lucasU (isCoprime_one_right : IsCoprime δ 1), hm, hn]
  simp

/-- If `[n] = 0` and `k` is coprime to `n`, then `[k]` is a unit. -/
theorem isUnit_qInt_of_coprime {δ : R} {k n : ℕ} (hkn : k.Coprime n) (hn : qInt R δ n = 0) :
    IsUnit (qInt R δ k) := by
  rw [qInt_eq_lucasU] at hn ⊢
  exact isCoprime_zero_right.1 (hn ▸ isCoprime_lucasU_of_coprime isCoprime_one_right hkn)

/-- If `[n] = 0` at `δ` and `k` is coprime to `n`, then `[n] = 0` at `Cₖ(δ)`, for the Chebyshev
polynomial `Cₖ` with `Cₖ(q + q⁻¹) = qᵏ + q⁻ᵏ`. -/
theorem qInt_eval_C_eq_zero_of_coprime {δ : R} {k n : ℕ} (hkn : k.Coprime n)
    (hn : qInt R δ n = 0) : qInt R ((Polynomial.Chebyshev.C R k).eval δ) n = 0 := by
  have h := qInt_mul δ k n
  rw [mul_comm k n, qInt_mul, hn, zero_mul, eq_comm] at h
  exact (isUnit_qInt_of_coprime hkn hn).mul_right_eq_zero.1 h

/-! ### The quantum order -/

/-- The least positive index with vanishing quantum integer, or `⊤` if there is none. -/
noncomputable def quantumOrder (δ : R) : ℕ∞ :=
  ⨅ n : {n : ℕ // 0 < n ∧ qInt R δ n = 0}, (n.val : ℕ∞)

/-- The quantum order is the infimum of the positive vanishing indices. -/
theorem quantumOrder_def (δ : R) :
    quantumOrder δ = ⨅ n : {n : ℕ // 0 < n ∧ qInt R δ n = 0}, (n.val : ℕ∞) := (rfl)

/-- A positive vanishing index bounds the quantum order from above. -/
theorem quantumOrder_le_of_qInt_eq_zero {δ : R} {n : ℕ} (hn : 0 < n)
    (h : qInt R δ n = 0) :
    quantumOrder δ ≤ n := by
  rw [quantumOrder_def]
  exact iInf_le (fun k : {k : ℕ // 0 < k ∧ qInt R δ k = 0} => (k.val : ℕ∞)) ⟨n, hn, h⟩

/-- The quantum order is infinite exactly when no positive-index quantum integer vanishes. -/
@[simp]
theorem quantumOrder_eq_top_iff (δ : R) :
    quantumOrder δ = ⊤ ↔ ∀ n : ℕ, 0 < n → qInt R δ n ≠ 0 := by
  rw [quantumOrder_def, ENat.iInf_natCast_eq_top]
  simp [isEmpty_subtype]

/-- A finite quantum order is precisely a first positive vanishing index. -/
theorem quantumOrder_eq_natCast_iff (δ : R) (n : ℕ) :
    quantumOrder δ = n ↔
      0 < n ∧ qInt R δ n = 0 ∧ ∀ k : ℕ, 0 < k → k < n → qInt R δ k ≠ 0 := by
  rw [quantumOrder_def, ENat.iInf_eq_natCast_iff]
  simp only [ENat.natCast_inj, Subtype.exists, exists_prop, exists_eq_right, Subtype.forall,
    ENat.natCast_le_natCast]
  constructor
  · rintro ⟨⟨hn, hz⟩, hmin⟩
    exact ⟨hn, hz, fun k hk hkn hz => (not_le_of_gt hkn) (hmin k ⟨hk, hz⟩)⟩
  · rintro ⟨hn, hz, hmin⟩
    exact ⟨⟨hn, hz⟩, fun k ⟨hk, hzero⟩ => le_of_not_gt (fun hkn => hmin k hk hkn hzero)⟩

/-- All positive indices strictly below the quantum order have nonzero quantum integer. -/
theorem qInt_ne_zero_of_lt_quantumOrder {δ : R} {n : ℕ} (hn : 0 < n)
    (h : (n : ℕ∞) < quantumOrder δ) : qInt R δ n ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (quantumOrder_le_of_qInt_eq_zero hn hz)

/-- A bound below the quantum order is equivalent to nonvanishing through that bound. -/
theorem lt_quantumOrder_iff (δ : R) (n : ℕ) :
    (n : ℕ∞) < quantumOrder δ ↔
      ∀ k : ℕ, 0 < k → k ≤ n → qInt R δ k ≠ 0 := by
  rw [← ENat.natCast_add_one_le_iff, quantumOrder_def, le_iInf_iff]
  simp only [Subtype.forall, ← Nat.cast_add_one, ENat.natCast_le_natCast]
  constructor
  · intro h k hk hkn hz
    exact (by omega : ¬n + 1 ≤ k) (h k ⟨hk, hz⟩)
  · intro h k ⟨hk, hz⟩
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hkn => h k hk hkn hz))

/-- Every quantum order is positive, including the infinite one. -/
theorem quantumOrder_pos (δ : R) : 0 < quantumOrder δ := by
  rw [← ENat.natCast_zero, lt_quantumOrder_iff]
  intro k hk hk0
  omega

/-- Over a nontrivial ring the first quantum integer is nonzero, so the quantum order exceeds
one. -/
theorem one_lt_quantumOrder [Nontrivial R] (δ : R) : 1 < quantumOrder δ := by
  rw [← ENat.natCast_one, lt_quantumOrder_iff]
  intro k hk hk1
  have : k = 1 := by omega
  simp [this]

/-- The quantum integer at a finite quantum order vanishes. -/
theorem qInt_eq_zero_of_quantumOrder_eq {δ : R} {n : ℕ} (h : quantumOrder δ = n) :
    qInt R δ n = 0 :=
  ((quantumOrder_eq_natCast_iff δ n).mp h).2.1

/-- If a quantum integer of positive index vanishes, then the quantum order is finite. -/
theorem exists_quantumOrder_eq_of_qInt_eq_zero {δ : R} {n : ℕ} (hn : 0 < n)
    (h : qInt R δ n = 0) : ∃ m : ℕ, quantumOrder δ = m :=
  (ENat.ne_top_iff_exists.1
    ((quantumOrder_le_of_qInt_eq_zero hn h).trans_lt (ENat.natCast_lt_top n)).ne).imp
    fun _ ↦ Eq.symm

/-- At a finite quantum order `m`, a quantum integer vanishes exactly at the multiples of `m`. The
first vanishing index determines every vanishing index. -/
theorem qInt_eq_zero_iff_of_quantumOrder_eq {δ : R} {m : ℕ} (h : quantumOrder δ = m) (n : ℕ) :
    qInt R δ n = 0 ↔ m ∣ n := by
  obtain ⟨hm, hz, hmin⟩ := (quantumOrder_eq_natCast_iff δ m).1 h
  refine ⟨fun hn ↦ ?_, fun hmn ↦ zero_dvd_iff.1 (hz ▸ qInt_dvd_qInt δ hmn)⟩
  by_contra hmn
  exact hmin (m.gcd n) (Nat.gcd_pos_of_pos_left n hm)
    ((Nat.gcd_le_left n hm).lt_of_ne fun e ↦ hmn (Nat.gcd_eq_left_iff_dvd.1 e))
    (qInt_gcd_eq_zero hz hn)

/-- At loop parameter zero the first vanishing index is two. -/
@[simp]
theorem quantumOrder_zero [Nontrivial R] : quantumOrder (0 : R) = 2 := by
  apply (quantumOrder_eq_natCast_iff (0 : R) 2).mpr
  refine ⟨by omega, by simp, ?_⟩
  intro k hk hk2
  have : k = 1 := by omega
  simp [this]

/-- At loop parameter two no positive-index quantum integer vanishes in characteristic zero. -/
@[simp]
theorem quantumOrder_two [CharZero R] : quantumOrder (2 : R) = ⊤ := by
  rw [quantumOrder_eq_top_iff]
  intro n hn
  simpa using (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : R) ≠ 0)

/-- At loop parameter negative two no positive-index quantum integer vanishes in
characteristic zero. -/
@[simp]
theorem quantumOrder_neg_two [CharZero R] : quantumOrder (-2 : R) = ⊤ := by
  rw [quantumOrder_eq_top_iff]
  intro n hn
  simp [qInt_neg_two_left, Nat.ne_of_gt hn]

end TauCeti

namespace RingHom

open TauCeti

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism can only decrease the quantum order of a loop parameter. -/
theorem quantumOrder_map_le (f : R →+* S) (δ : R) :
    quantumOrder (f δ) ≤ quantumOrder δ := by
  rw [quantumOrder_def δ]
  apply le_iInf
  intro n
  apply quantumOrder_le_of_qInt_eq_zero n.property.1
  simpa only [← f.map_qInt, map_zero] using congrArg f n.property.2

/-- An injective ring homomorphism preserves the quantum order of each loop parameter. -/
theorem quantumOrder_map_of_injective (f : R →+* S) (hf : Function.Injective f) (δ : R) :
    quantumOrder (f δ) = quantumOrder δ := by
  refine le_antisymm (f.quantumOrder_map_le δ) ?_
  rw [quantumOrder_def (f δ)]
  apply le_iInf
  intro n
  apply quantumOrder_le_of_qInt_eq_zero n.property.1
  apply hf
  simpa only [f.map_qInt, map_zero] using n.property.2

end RingHom
