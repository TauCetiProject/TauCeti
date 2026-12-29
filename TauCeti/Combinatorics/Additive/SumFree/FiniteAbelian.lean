/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.SumFree.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Additive.SumFree.ZMod
import TauCeti.Data.ZMod.Icc
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.Index.Prime.Quotient

/-!
# Large sum-free sets in finite abelian groups

Every finite abelian group `G` with at least two elements has a sum-free subset `A` with
`2 * Nat.card G ≤ 7 * #A`, that is, with at least `2/7` of the elements of `G`. (For infinite `G`
the bound holds trivially, as `Nat.card G = 0`.)

The route follows Green–Ruzsa. For a prime `p` dividing `Nat.card G`, `G` maps onto `ZMod p`,
as every finite commutative group is nilpotent (`exists_surjective_hom_zmod_of_prime_dvd_card`).
In `ZMod p` the residues of a suitable interval `a, …, b` form a sum-free set with at least
`2p/7` elements, and its preimage is sum-free (`Set.IsSumFree.preimage`) with `Nat.card G / p`
times as many elements (`AddMonoidHom.natCard_preimage_of_surjective`).

The constant `2/7` cannot be improved: in `ZMod 7` every sum-free set has at most two elements,
by the Cauchy–Davenport bound `Set.IsSumFree.three_mul_card_le_add_one`, while `{2, 3}` is a
sum-free set with two elements.

## Main results

* `TauCeti.exists_isSumFree_two_mul_card_le`: every nontrivial finite abelian group `G` has a
  sum-free subset `A` with `2 * Nat.card G ≤ 7 * #A`.
* `TauCeti.seven_mul_card_le_two_mul_natCard_zmod_seven`: every sum-free subset `A` of `ZMod 7`
  has `7 * #A ≤ 2 * Nat.card (ZMod 7)`, so equality holds in the previous bound for `ZMod 7`.

## References

* B. Green and I. Z. Ruzsa, *Sum-free sets in abelian groups*, Israel J. Math. 147 (2005)
  157–188, §1.
-/

public section

open Finset

namespace TauCeti

/-- For a prime `p` there is an interval `a, …, b` satisfying the hypotheses of
`isSumFree_image_natCast_Icc_of_lt` with at least `2p/7` elements: `a = b = 1` for `p = 2, 3`,
and `p / 3 + 1, …, 2 * (p / 3) + 1` or `p / 3 + 1, …, 2 * (p / 3)` according as `p` is `2` or `1`
modulo `3`. -/
private lemma exists_Icc_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ a b, b < 2 * a ∧ 2 * b < p + a ∧ 2 * p ≤ 7 * (b + 1 - a) := by
  have h2 := hp.two_le
  have h3 : 3 ∣ p → p = 3 := fun h ↦ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  have h4 : p ≠ 4 := by rintro rfl; have := hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩; omega
  rcases lt_or_ge p 4 with hp4 | hp4
  · exact ⟨1, 1, by omega, by omega, by omega⟩
  have : p % 3 ≠ 0 := fun h ↦ by have := h3 (Nat.dvd_of_mod_eq_zero h); omega
  by_cases hp3 : p % 3 = 2
  · exact ⟨p / 3 + 1, 2 * (p / 3) + 1, by omega, by omega, by omega⟩
  · exact ⟨p / 3 + 1, 2 * (p / 3), by omega, by omega, by omega⟩

/-- **Sum-free sets in finite abelian groups**: every finite abelian group `G` with at least two
elements has a sum-free subset `A` with `2 * Nat.card G ≤ 7 * #A`. -/
theorem exists_isSumFree_two_mul_card_le {G : Type*} [AddCommGroup G] [Nontrivial G] :
    ∃ A : Finset G, (A : Set G).IsSumFree ∧ 2 * Nat.card G ≤ 7 * #A := by
  classical
  by_cases hG : Infinite G
  · exact ⟨∅, by simp, by simp [Nat.card_eq_zero_of_infinite]⟩
  have : Finite G := not_infinite_iff_finite.1 hG
  have := Fintype.ofFinite G
  -- A prime `p` dividing `Nat.card G`, and a surjection `G →+ ZMod p` obtained from the nilpotent
  -- group `Multiplicative G`.
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  obtain ⟨χ, hχ⟩ := exists_surjective_hom_zmod_of_prime_dvd_card (A := Multiplicative G) hp hpG
  let f : G →+ ZMod p := AddMonoidHom.toMultiplicative.symm χ
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := hχ (Multiplicative.ofAdd y)
    exact ⟨x.toAdd, by simp [f, hx]⟩
  -- In `ZMod p` the residues of a suitable interval form a sum-free set `S` with `2p ≤ 7 #S`.
  obtain ⟨a, b, hba, hb, hcard⟩ := exists_Icc_of_prime hp
  have hSp : 2 * p ≤ 7 * #((Icc a b).image ((↑) : ℕ → ZMod p)) := by
    have := hp.two_le
    rwa [ZMod.card_image_natCast_Icc (by omega)]
  set S := (Icc a b).image ((↑) : ℕ → ZMod p)
  have hAc := f.natCard_preimage_of_surjective hf S
  rw [Nat.card_eq_card_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hAc
  refine ⟨(f ⁻¹' (S : Set (ZMod p))).toFinset, by
    simpa [S] using (isSumFree_image_natCast_Icc_of_lt hba hb).preimage f,
    Nat.le_of_mul_le_mul_right ?_ hp.pos⟩
  have hk := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_zmod] at hk
  calc 2 * Nat.card G * p = 2 * p * Nat.card G := by ring
    _ ≤ 7 * #S * Nat.card G := Nat.mul_le_mul_right _ hSp
    _ = _ := by rw [hAc, ← hk]; ring

/-- The bound of `exists_isSumFree_two_mul_card_le` is attained by `ZMod 7`: every sum-free subset
`A` of `ZMod 7` has `7 * #A ≤ 2 * Nat.card (ZMod 7)`, that is, at most two elements. -/
theorem seven_mul_card_le_two_mul_natCard_zmod_seven {A : Finset (ZMod 7)}
    (hA : (A : Set (ZMod 7)).IsSumFree) : 7 * #A ≤ 2 * Nat.card (ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have := hA.three_mul_card_le_add_one
  rw [Nat.card_zmod]
  omega

/-- `{2, 3}` is a sum-free subset of `ZMod 7` with two elements, attaining the bound of
`seven_mul_card_le_two_mul_natCard_zmod_seven`. -/
example : (({2, 3} : Finset (ZMod 7)) : Set (ZMod 7)).IsSumFree ∧
    7 * #({2, 3} : Finset (ZMod 7)) = 2 * Nat.card (ZMod 7) := by
  rw [Nat.card_zmod]
  decide

end TauCeti
