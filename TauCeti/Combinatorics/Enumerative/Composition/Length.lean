/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Compositions with a given number of parts

The interior boundaries of a composition `n = a₁ + ⋯ + aₖ`, its boundaries other than `0` and `n`,
are its partial sums `a₁, a₁ + a₂, …, a₁ + ⋯ + aₖ₋₁`
(`Composition.erase_boundaries_eq_image_sizeUpTo`). They form a subset of `{1, …, n - 1}` with
`k - 1` elements (`Composition.erase_boundaries_mem_powersetCard`), and they determine the
composition (`Composition.erase_boundaries_injective`). Conversely, for `n, k ≥ 1` every
`(k - 1)`-element subset of `{1, …, n - 1}` is the set of interior boundaries of a composition of
`n` with `k` parts (`Composition.exists_length_eq_and_erase_boundaries_eq`). So for `n, k ≥ 1` the
interior boundaries identify the compositions of `n` with `k` parts with the `(k - 1)`-element
subsets of `{1, …, n - 1}` (`Composition.lengthEquivPowersetCard`), and there are `C(n - 1, k - 1)`
compositions of `n` with `k` parts (`TauCeti.card_composition_length`); summed over `k` this
refines Mathlib's count `composition_card` of all `2 ^ (n - 1)` compositions of `n`.

The hypotheses `n, k ≥ 1` are needed: `0` has no composition with one part, and `n ≥ 1` has none
with no part, while the corresponding binomial coefficients `C(0 - 1, 1 - 1)` and `C(n - 1, 0 - 1)`
are `1` with natural subtraction.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.2 (p. 25 of the author's version of 15 July 2011).
-/

public section

open Finset

namespace Composition

variable {n : ℕ}

/-- The interior boundaries of a composition `n = a₁ + ⋯ + aₖ`, its boundaries other than `0` and
`n`, are the partial sums `a₁ + ⋯ + aᵢ` for `1 ≤ i ≤ k - 1`. -/
theorem erase_boundaries_eq_image_sizeUpTo (c : Composition n) :
    ((c.boundaries.map Fin.valEmbedding).erase 0).erase n =
      (Icc 1 (c.length - 1)).image c.sizeUpTo := by
  ext s
  simp only [mem_erase, mem_map, Fin.valEmbedding_apply, mem_image, mem_Icc]
  constructor
  · -- A boundary `sizeUpTo i` is `0` for `i = 0` and `n` for `i ≥ c.length`.
    rintro ⟨hsn, hs0, j, hj, rfl⟩
    obtain ⟨i, hi⟩ := c.mem_boundaries_iff.1 hj
    refine ⟨i, ⟨Nat.one_le_iff_ne_zero.2 ?_, ?_⟩, hi⟩
    · rintro rfl
      exact hs0 (by rw [← hi, sizeUpTo_zero])
    · by_contra h
      exact hsn (by rw [← hi, sizeUpTo_ofLength_le _ _ (by omega)])
  · -- For `1 ≤ i < c.length`, `0 < i ≤ sizeUpTo i < sizeUpTo c.length = n`.
    rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
    have h₁ := c.le_sizeUpTo (b := i) (by omega)
    have h₂ := c.sizeUpTo_add_sub_le (a := i) (b := c.length) (by omega) le_rfl
    rw [sizeUpTo_length] at h₂
    exact ⟨by omega, by omega, ⟨c.sizeUpTo i, by omega⟩, c.mem_boundaries_iff.2 ⟨i, rfl⟩, rfl⟩

/-- The interior boundaries of a composition of `n` lie in `{1, …, n - 1}`. -/
theorem erase_boundaries_subset_Icc (c : Composition n) :
    ((c.boundaries.map Fin.valEmbedding).erase 0).erase n ⊆ Icc 1 (n - 1) := by
  intro s hs
  simp only [mem_erase, mem_map, Fin.valEmbedding_apply] at hs
  obtain ⟨hsn, hs0, j, -, rfl⟩ := hs
  have := j.isLt
  rw [mem_Icc]
  omega

/-- A composition with `k` parts has `k - 1` interior boundaries. -/
theorem card_erase_boundaries (c : Composition n) :
    #(((c.boundaries.map Fin.valEmbedding).erase 0).erase n) = c.length - 1 := by
  rw [erase_boundaries_eq_image_sizeUpTo, card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  -- The partial sums strictly increase up to `c.length`.
  have hlt {i j : ℕ} (hij : i < j) (hj : j ≤ c.length) : c.sizeUpTo i < c.sizeUpTo j := by
    have := c.sizeUpTo_add_sub_le hij.le hj
    omega
  intro i hi j hj hij
  simp only [coe_Icc, Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hlt h (by omega)).ne
  · exact h
  · exact absurd hij (hlt h (by omega)).ne'

/-- A composition is determined by its interior boundaries. -/
theorem erase_boundaries_injective :
    Function.Injective fun c : Composition n ↦
      ((c.boundaries.map Fin.valEmbedding).erase 0).erase n := by
  intro c d h
  refine eq_of_forall_castSucc_mem_boundaries_iff fun i k hik ↦ ?_
  -- The point `k = i + 1` is interior, so it is a boundary exactly when it is an interior one.
  have hmem (c : Composition n) : k.castSucc ∈ c.boundaries ↔
      (k : ℕ) ∈ ((c.boundaries.map Fin.valEmbedding).erase 0).erase n := by
    simp only [mem_erase, mem_map, Fin.valEmbedding_apply]
    refine ⟨fun hk ↦ ⟨k.isLt.ne, by omega, _, hk, rfl⟩, ?_⟩
    rintro ⟨-, -, j, hj, hjk⟩
    rwa [Fin.ext (a := k.castSucc) (b := j) (by rw [Fin.val_castSucc, hjk])]
  rw [hmem c, hmem d]
  exact iff_of_eq (congrArg (k.val ∈ ·) h)

/-- The interior boundaries of a composition `c` of `n` form a `(c.length - 1)`-element subset of
`{1, …, n - 1}`. -/
theorem erase_boundaries_mem_powersetCard (c : Composition n) :
    ((c.boundaries.map Fin.valEmbedding).erase 0).erase n ∈
      powersetCard (c.length - 1) (Icc 1 (n - 1)) :=
  mem_powersetCard.2 ⟨c.erase_boundaries_subset_Icc, c.card_erase_boundaries⟩

/-- For `n, k ≥ 1`, every `(k - 1)`-element subset of `{1, …, n - 1}` is the set of interior
boundaries of a composition of `n` with `k` parts. -/
theorem exists_length_eq_and_erase_boundaries_eq {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {S : Finset ℕ} (hS : S ∈ powersetCard (k - 1) (Icc 1 (n - 1))) :
    ∃ c : Composition n, c.length = k ∧
      ((c.boundaries.map Fin.valEmbedding).erase 0).erase n = S := by
  obtain ⟨hS, hcard⟩ := mem_powersetCard.1 hS
  obtain ⟨c, hc⟩ := exists_erase_boundaries_eq hS
  -- `c` has `#S + 1 = k` parts, since `n ≥ 1` forces at least one.
  have h₁ := c.card_erase_boundaries
  have h₂ := c.length_pos_iff.2 hn
  rw [hc, hcard] at h₁
  exact ⟨c, by omega, hc⟩

/-- For `n, k ≥ 1`, the **interior boundaries** `a₁, a₁ + a₂, …, a₁ + ⋯ + aₖ₋₁` of a composition
`n = a₁ + ⋯ + aₖ` identify the compositions of `n` with `k` parts with the `(k - 1)`-element subsets
of `{1, …, n - 1}`. -/
noncomputable def lengthEquivPowersetCard {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    {c : Composition n // c.length = k} ≃ powersetCard (k - 1) (Icc 1 (n - 1)) :=
  Equiv.ofBijective
    (fun c ↦ ⟨((c.val.boundaries.map Fin.valEmbedding).erase 0).erase n,
      by simpa only [c.property] using c.val.erase_boundaries_mem_powersetCard⟩)
    ⟨fun _ _ h ↦ Subtype.ext (erase_boundaries_injective (congrArg Subtype.val h)), fun S ↦
      have ⟨c, hc, hS⟩ := exists_length_eq_and_erase_boundaries_eq hn hk S.property
      ⟨⟨c, hc⟩, Subtype.ext hS⟩⟩

/-- `Composition.lengthEquivPowersetCard` sends a composition to its interior boundaries. -/
@[simp]
theorem coe_lengthEquivPowersetCard_apply {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (c : {c : Composition n // c.length = k}) :
    (lengthEquivPowersetCard hn hk c : Finset ℕ) =
      ((c.val.boundaries.map Fin.valEmbedding).erase 0).erase n :=
  (rfl)

/-- `Composition.lengthEquivPowersetCard` sends a composition `n = a₁ + ⋯ + aₖ` to its partial sums
`a₁ + ⋯ + aᵢ` for `1 ≤ i ≤ k - 1`. -/
theorem coe_lengthEquivPowersetCard_apply_eq_image_sizeUpTo {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (c : {c : Composition n // c.length = k}) :
    (lengthEquivPowersetCard hn hk c : Finset ℕ) = (Icc 1 (k - 1)).image c.val.sizeUpTo := by
  rw [coe_lengthEquivPowersetCard_apply, erase_boundaries_eq_image_sizeUpTo, c.property]

end Composition

namespace TauCeti

/-- **The compositions of `n ≥ 1` with `k ≥ 1` parts number `C(n - 1, k - 1)`.** -/
theorem card_composition_length {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    #{c : Composition n | c.length = k} = (n - 1).choose (k - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Composition.lengthEquivPowersetCard hn hk),
    Fintype.card_coe, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

end TauCeti
