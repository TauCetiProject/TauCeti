/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Symbol.OddPrime
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The excess of an odd-prime symbol

For an odd prime `p`, a Conway–Sloane constituent of scale `q = p ^ i`, rank `n`, and
sign `ε` has excess `n * (q - 1) + 4k` modulo eight. Here `k = 1` exactly when `i` is
odd and `ε` is negative. The excess of a symbol is the sum of its constituent excesses;
it is the odd-prime contribution to the global oddity formula.

`TauCeti.OddPadicSymbol.excess` computes this residue directly from the finite symbol.
`TauCeti.OddPadicSymbol.excess_eq_sum_filter_odd` discards all even scale exponents:
an odd integer has square one modulo eight. In particular, the unimodular constituent
does not contribute. None of the definitions requires a realizability assumption.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*,
  Chapter 15, §7 (the excess and the oddity formula).
-/

public section

namespace TauCeti.OddPadicSymbol

/-- The excess modulo eight of the constituent of scale `p ^ i`. The Boolean sign is
`true` for a negative sign. At an odd prime the scale is a nonsquare exactly when `i` is odd. -/
def excessAt (S : TauCeti.OddPadicSymbol) (p i : ℕ) : ZMod 8 :=
  (S.ranks i : ZMod 8) * ((p : ZMod 8) ^ i - 1) +
    if Odd i ∧ S.sign i = true then 4 else 0

/-- The constituent excess is its rank times (the scale minus one), with a correction of four
at odd exponent and negative sign. -/
theorem excessAt_def (S : TauCeti.OddPadicSymbol) (p i : ℕ) :
    S.excessAt p i = (S.ranks i : ZMod 8) * ((p : ZMod 8) ^ i - 1) +
      if Odd i ∧ S.sign i = true then 4 else 0 :=
  (rfl)

/-- The excess of an odd-prime symbol, as a residue modulo eight. -/
def excess (S : TauCeti.OddPadicSymbol) (p : ℕ) : ZMod 8 :=
  ∑ i ∈ S.ranks.support, S.excessAt p i

/-- The excess is the finite sum of the excesses of the nonempty constituents. -/
theorem excess_def (S : TauCeti.OddPadicSymbol) (p : ℕ) :
    S.excess p = ∑ i ∈ S.ranks.support, S.excessAt p i :=
  (rfl)

/-- An empty constituent contributes zero, including when its exponent is odd. -/
@[simp]
theorem excessAt_eq_zero_of_ranks_eq_zero {S : TauCeti.OddPadicSymbol} {p i : ℕ}
    (hi : S.ranks i = 0) : S.excessAt p i = 0 := by
  simp [excessAt, hi, S.sign_eq_false_of_ranks_eq_zero i hi]

/-- The unimodular constituent contributes zero to the excess. -/
@[simp]
theorem excessAt_zero (S : TauCeti.OddPadicSymbol) (p : ℕ) : S.excessAt p 0 = 0 := by
  simp [excessAt]

/-- At odd `p`, every constituent of square scale contributes zero modulo eight. -/
theorem excessAt_eq_zero_of_even (S : TauCeti.OddPadicSymbol) {p i : ℕ}
    (hp : Odd p) (hi : Even i) : S.excessAt p i = 0 := by
  have hs : (p : ZMod 8) ^ 2 = 1 := by
    have hpInt : Odd (p : ℤ) := by exact_mod_cast hp
    have h := Int.eight_dvd_sq_sub_one_of_odd hpInt
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ 2 - 1) 8).mpr h
    apply sub_eq_zero.mp
    simpa using hz
  obtain ⟨k, rfl⟩ := hi
  have he : ¬Odd (k + k) := by
    rw [Nat.odd_iff]
    omega
  rw [excessAt, ite_eq_right (by simp [he]), ← two_mul, pow_mul, hs]
  simp

/-- At odd `p`, only the constituents of odd scale exponent contribute to the excess. -/
theorem excess_eq_sum_filter_odd (S : TauCeti.OddPadicSymbol) {p : ℕ} (hp : Odd p) :
    S.excess p = ∑ i ∈ S.ranks.support with Odd i, S.excessAt p i := by
  rw [excess_def]
  exact (Finset.sum_filter_of_ne fun i _ hi ↦ by
    by_contra hodd
    exact hi (S.excessAt_eq_zero_of_even hp (Nat.not_odd_iff_even.mp hodd))).symm

/-- The excess can be summed over any finite set containing the nonempty constituents. -/
theorem excess_eq_sum_of_support_subset (S : TauCeti.OddPadicSymbol) (p : ℕ)
    {s : Finset ℕ} (hs : S.ranks.support ⊆ s) :
    S.excess p = ∑ i ∈ s, S.excessAt p i := by
  rw [excess_def]
  exact Finset.sum_subset hs fun i _ hi ↦
    excessAt_eq_zero_of_ranks_eq_zero (Finsupp.notMem_support_iff.mp hi)

/-- A symbol with just one possibly nonempty constituent has that constituent's excess.
This includes rank zero. -/
theorem excess_eq_of_ranks_eq_single {S : TauCeti.OddPadicSymbol} {i n p : ℕ}
    (hS : S.ranks = Finsupp.single i n) :
    S.excess p = (n : ZMod 8) * ((p : ZMod 8) ^ i - 1) +
      if Odd i ∧ S.sign i = true then 4 else 0 := by
  have hs : S.ranks.support ⊆ {i} := by
    rw [hS]
    exact Finsupp.support_single_subset
  rw [S.excess_eq_sum_of_support_subset p hs, Finset.sum_singleton, excessAt, hS,
    Finsupp.single_eq_same]

/-- The empty symbol has excess zero. -/
@[simp]
theorem excess_zero (p : ℕ) : (0 : TauCeti.OddPadicSymbol).excess p = 0 := by
  simp [excess]

end TauCeti.OddPadicSymbol
