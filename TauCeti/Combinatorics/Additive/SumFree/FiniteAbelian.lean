/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.SumFree.Erdos
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Index.Ker

/-!
# Large sum-free sets in finite abelian groups

Every finite abelian group `G` with at least two elements has a sum-free subset `A` with
`2 * Nat.card G ≤ 7 * #A`, that is, with at least `2/7` of the elements of `G`. (For infinite `G`
the bound holds trivially, as `Nat.card G = 0`.)

The route follows Green–Ruzsa. By the structure theorem, `G` maps onto `ZMod p` for some prime
`p`. In `ZMod p` the residues of a suitable interval `a, …, b` form a sum-free set with at least
`2p/7` elements, and its preimage is sum-free (`Set.IsSumFree.preimage`) with `Nat.card G / p`
times as many elements (`AddMonoidHom.card_filter_mem_mul_card_eq_of_surjective`).

## Main results

* `TauCeti.exists_isSumFree_two_mul_card_le`: every nontrivial finite abelian group `G` has a
  sum-free subset `A` with `2 * Nat.card G ≤ 7 * #A`.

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
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton G e.toEquiv.subsingleton
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (hn i).ne'
  -- The composite `G ≃ ⨁ ZMod (n j) → ZMod (n i) → ZMod p` is onto.
  let f : G →+ ZMod p := (ZMod.castHom hpn (ZMod p)).toAddMonoidHom.comp
    ((DirectSum.component ℤ ι _ i).toAddMonoidHom.comp e.toAddMonoidHom)
  have hc : Function.Surjective (DirectSum.component ℤ ι (fun j ↦ ZMod (n j)) i) :=
    fun x ↦ ⟨DirectSum.lof ℤ ι _ i x, DirectSum.component.lof_self ..⟩
  have hf : Function.Surjective f := (ZMod.castHom_surjective hpn).comp (hc.comp e.surjective)
  -- In `ZMod p` the residues of a suitable interval form a sum-free set `S` with `2p ≤ 7 #S`.
  obtain ⟨a, b, hba, hb, hcard⟩ := exists_Icc_of_prime hp
  have hlt : (Icc a b : Set ℕ) ⊆ Set.Iio p := fun u hu ↦
    Set.mem_Iio.2 (by rw [mem_coe, mem_Icc] at hu; omega)
  have hSp : 2 * p ≤ 7 * #((Icc a b).image ((↑) : ℕ → ZMod p)) := by
    rwa [card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono hlt), Nat.card_Icc]
  set S := (Icc a b).image ((↑) : ℕ → ZMod p)
  have hAc := AddMonoidHom.card_filter_mem_mul_card_eq_of_surjective hf S
  refine ⟨({g | f g ∈ S} : Finset G), ?_, Nat.le_of_mul_le_mul_right ?_ hp.pos⟩
  · convert (isSumFree_image_natCast_Icc_of_lt hba hb).preimage f using 1
    ext
    simp [S]
  rw [Nat.card_zmod] at hAc
  calc 2 * Nat.card G * p = 2 * p * Nat.card G := by ring
    _ ≤ 7 * #S * Nat.card G := Nat.mul_le_mul_right _ hSp
    _ = _ := by rw [mul_assoc, ← hAc]; ring

end TauCeti
