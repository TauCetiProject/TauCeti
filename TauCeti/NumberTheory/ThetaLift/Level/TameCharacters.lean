/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OrderOfElement.PPart
public import TauCeti.NumberTheory.ThetaLift.TypePrimeExceptions
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Tame character separation at type primes

For a generator of the units of the type residue field, the even powers with exponents
from `-2m` to `2m` give the tame labels of a chain with `m` steps. When `16 m ^ 2 < g`
they are distinct, and taking prime-to-`ℓ` parts preserves this separation outside the
type prime's exceptional set. The separation is the tame distinctness condition used in Levent
Alpöge's proof of Dirichlet GRH, `Formalism.MainNotions.TameDistinctF` in
[`AlignN.lean`][source].

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/LevelLetterCocycles/AlignN.lean
-/

public section

namespace TauCeti

open Set

/-- Integer exponents in `[-m, m]` give distinct powers of an element whose order exceeds `2m`:
shift `TauCeti.zpow_injOn_Ico_orderOf` by `m`. -/
private theorem zpow_injOn_Icc_neg_natCast {G : Type*} [Group G] {x : G} {m : ℕ}
    (hm : 2 * m < orderOf x) : (Icc (-(m : ℤ)) m).InjOn (x ^ ·) := by
  intro i hi j hj hij
  rw [mem_Icc] at hi hj
  have hij' : x ^ (i + m) = x ^ (j + m) := by
    rw [zpow_add, zpow_add, show x ^ i = x ^ j from hij]
  have : 2 * (m : ℤ) < orderOf x := by exact_mod_cast hm
  have := zpow_injOn_Ico_orderOf x (mem_Ico.mpr ⟨by omega, by omega⟩)
    (mem_Ico.mpr ⟨by omega, by omega⟩) hij'
  omega

/-- If `16 m ^ 2 < g` with `m` positive and `n ^ 4 ≤ g`, then `4 m n < g - 1`. -/
private theorem four_mul_mul_lt_sub_one {g m n : ℕ} (hm : 0 < m) (hsize : 16 * m ^ 2 < g)
    (hn : n ^ 4 ≤ g) : 4 * m * n < g - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, g = t + 1 := ⟨g - 1, by have := (Nat.zero_le _).trans_lt hsize; omega⟩
  rw [Nat.add_sub_cancel]
  have ht : 16 ≤ t := by nlinarith
  -- `n ^ 2 ≥ t` would give `t ^ 2 ≤ n ^ 4 ≤ t + 1`.
  have hn2 : n ^ 2 < t := by
    by_contra! h
    have : t ^ 2 ≤ n ^ 4 := by simpa [← pow_mul] using Nat.pow_le_pow_left h 2
    nlinarith
  have hsq : (4 * m * n) ^ 2 < t ^ 2 := calc
    (4 * m * n) ^ 2 = 16 * m ^ 2 * n ^ 2 := by ring
    _ ≤ t * n ^ 2 := by gcongr; omega
    _ < t * t := by gcongr
    _ = t ^ 2 := (sq t).symm
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-- The prime-to-`ℓ` parts of the signed even powers `ω ^ (2 * j)`, `|j| ≤ m`, of an element
of order `g - 1` are distinct when `4 m` times the `ℓ`-primary part of `g - 1` is less than
`g - 1`. -/
theorem pFreePart_zpow_two_mul_injOn_Icc {G : Type*} [CommGroup G] {g m ℓ : ℕ} {ω : G}
    (hω : orderOf ω = g - 1) (hsize : 4 * m * ordProj[ℓ] (g - 1) < g - 1) :
    (Icc (-(m : ℤ)) m).InjOn (fun j ↦ pFreePart ℓ (ω ^ (2 * j))) := by
  have hfin : IsOfFinOrder ω := orderOf_pos_iff.mp (by omega)
  let u := pFreePart ℓ ω
  let n := ordProj[ℓ] (g - 1)
  have hu : orderOf u = ordCompl[ℓ] (g - 1) := by rw [orderOf_pFreePart, hω]
  have horder : g - 1 ≤ 2 * n * orderOf (u ^ (2 : ℕ)) := calc
    _ = n * orderOf u := hu ▸ (Nat.ordProj_mul_ordCompl_eq_self (g - 1) ℓ).symm
    _ = n * (orderOf (u ^ (2 : ℕ)) * (orderOf u).gcd 2) := by
      rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    _ ≤ n * (orderOf (u ^ (2 : ℕ)) * 2) := by gcongr; exact Nat.gcd_le_right _ (by decide)
    _ = _ := by ring
  have hwidth : 2 * m < orderOf (u ^ (2 : ℕ)) := by
    by_contra! h
    refine hsize.not_ge (horder.trans ?_)
    calc
      _ ≤ 2 * n * (2 * m) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have he (j : ℤ) : pFreePart ℓ (ω ^ j) = u ^ j :=
    (map_pFreePart (p := ℓ) (zpowGroupHom j) hfin).symm
  have hs (j : ℤ) : pFreePart ℓ (ω ^ (2 * j)) = (u ^ (2 : ℕ)) ^ j := by
    rw [he, zpow_mul]
    norm_num
  simpa only [hs] using zpow_injOn_Icc_neg_natCast hwidth

/-- **Tame separation at a type prime.** If `16 m ^ 2 < g`, the signed even powers
`ω ^ (2 * j)`, `|j| ≤ m`, of an element of order `g - 1` are distinct, and so are their
prime-to-`ℓ` parts at every `ℓ` outside the exceptional set with a positive cutoff. This applies
to a generator of the units at a type prime `g`, and to a chain with at most `r + t` steps
when `16 * (r + t) ^ 2 < g`. -/
theorem zpow_two_mul_injOn_Icc_and_pFreePart_injOn_Icc_of_sq_lt {G : Type*} [CommGroup G]
    {g m r : ℕ} {ω : G} (hω : orderOf ω = g - 1) (hr : 0 < r) (hsize : 16 * m ^ 2 < g) :
    (Icc (-(m : ℤ)) m).InjOn (fun j ↦ ω ^ (2 * j)) ∧
      ∀ ℓ ∉ typePrimeExceptions r g,
        (Icc (-(m : ℤ)) m).InjOn (fun j ↦ pFreePart ℓ (ω ^ (2 * j))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hg : 0 < g := (Nat.zero_le _).trans_lt hsize
  refine ⟨?_, fun ℓ hℓ ↦ pFreePart_zpow_two_mul_injOn_Icc hω (four_mul_mul_lt_sub_one hm hsize
    (ordProj_sub_one_pow_four_le_of_notMem_typePrimeExceptions hg hr hℓ))⟩
  -- The `1`-free part is the identity, and the `1`-primary part of `g - 1` is `1`.
  simpa only [pFreePart_of_not_prime Nat.not_prime_one] using
    pFreePart_zpow_two_mul_injOn_Icc (ℓ := 1) hω
      (four_mul_mul_lt_sub_one hm hsize (by simp only [one_pow]; exact hg))

end TauCeti
