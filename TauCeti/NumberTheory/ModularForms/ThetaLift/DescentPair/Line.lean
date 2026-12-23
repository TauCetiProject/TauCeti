/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic

/-!
# The parameter `0` fits a descent pair from a positive definite line

Let `O` be a descent pair from a positive definite line `W` (one basis vector, of sign `1` and
number `0`) whose weight on `V = I_n` has the single row `k⁺(τ, 1)` at each infinite place `τ`
(`k⁺(τ, i) = 0` for `i ≠ 1`, `k⁻ = 0`), and whose character has weight
`e_μ(τ) = -(k⁺(τ, 1) + ⌊n/2⌋)`. Then the parameter `0` on `W` fits `O`.

## Main results

* `TauCeti.ThetaLift.DescentPair.paramV_of_isRow`: `l_O(τ, i) = 2 k⁺(τ, 1) [i = 0] + n - 1 - 2 i`.
* `TauCeti.ThetaLift.DescentPair.image_shiftedEntry_paramV`: the entries `l_O(τ, i) + 1` are
  `2 k⁺(τ, 1) + n` and the doubled block `[n - 1]`.
* `TauCeti.ThetaLift.DescentPair.fitsParams_zero`: the parameter `0` fits `O`.

## Attribution

Adapted from `New.LValueData.isHCParam_zero` and `New.LValueData.fitsParams_descentPair` in
`src/New/OneLift/HeckeValues/CharacterLift.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
block rule follows from a general correspondence of lift weights; here the two parameters are
computed and compared directly.
-/

public section

open NumberField Finset TauCeti.DiscreteSeries

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- **The parameter of a one-row weight.** If the weight of `O` has the single row `k⁺(τ, 1)` at
`τ`, then `l_O(τ, i)` is `2 k⁺(τ, 1) + n - 1` at `i = 0` and `n - 1 - 2 i` otherwise. -/
theorem paramV_of_isRow (hplus : ∀ τ i, i ≠ 1 → O.colsPlus τ i = 0)
    (hminus : ∀ τ i, O.colsMinus τ i = 0) (τ : InfinitePlace E) (i : Fin n) :
    O.paramV τ i = (if (i : ℕ) = 0 then 2 * (O.colsPlus τ 1 : ℤ) else 0) + n - 1 - 2 * i := by
  have hcol (h : ℕ) : O.columnWeight τ h = if h = 1 then O.colsPlus τ 1 else 0 := by
    rw [columnWeight_def, hminus, add_zero]
    split_ifs with h1
    · rw [h1]
    · exact hplus τ h h1
  have hdet : O.detWeight τ = 0 := by simp [detWeight_def, hminus]
  have hsum : ∑ h ∈ Ioo (i : ℕ) n, ((O.columnWeight τ h : ℕ) : ℤ) =
      if (i : ℕ) = 0 then (O.colsPlus τ 1 : ℤ) else 0 := by
    simp_rw [hcol, apply_ite (fun m : ℕ ↦ (m : ℤ)), Nat.cast_zero]
    rw [Finset.sum_ite_eq']
    have h1n : n ≤ 1 → O.colsPlus τ 1 = 0 := fun h ↦
      O.colsPlus_eq_zero_of_notMem τ (by simp only [Set.mem_Ioo]; omega)
    split_ifs with h1 h2 h2 <;> simp only [Finset.mem_Ioo] at h1
    · rfl
    · omega
    · rw [h1n (by omega), Nat.cast_zero]
    · rfl
  rw [paramV_eq, columnEmbeddingWeight_apply_coe, columnHighestWeight_def, hdet, zero_add, hsum]
  split_ifs <;> ring

/-- **The shifted entries of a one-row parameter.** If the weight of `O` has the single row
`k⁺(τ, 1)` at `τ` and `0 < n`, the entries `l_O(τ, i) + 1` are `2 k⁺(τ, 1) + n` and the doubled
block `[n - 1]`. -/
theorem image_shiftedEntry_paramV (hplus : ∀ τ i, i ≠ 1 → O.colsPlus τ i = 0)
    (hminus : ∀ τ i, O.colsMinus τ i = 0) (hn : 0 < n) (τ : InfinitePlace E) :
    univ.image (shiftedEntry 0 1 (O.paramV τ)) =
      {2 * (O.colsPlus τ 1 : ℤ) + n} ∪ doubledBlock (n - 1) := by
  ext x
  simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton, shiftedEntry_def,
    O.paramV_of_isRow hplus hminus, mem_doubledBlock, Int.even_iff, abs_lt]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    split_ifs with hi
    · left
      push_cast
      omega
    · right
      omega
  · rintro (h | ⟨h1, h2⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [↓reduceIte]
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (n - x) / 2 :=
        ⟨((n - x) / 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hmn : m < n := by omega
      have hv : ((⟨m, hmn⟩ : Fin n) : ℕ) = m := rfl
      refine ⟨⟨m, hmn⟩, ?_⟩
      split_ifs with h0 <;> omega

/-- **The parameter `0` fits a pair from a positive definite line.** Let `W` have one basis
vector, of sign `1` and number `0`, let the weight of `O` have the single row `k⁺(τ, 1)` at each
`τ`, and let `e_μ(τ) = -(k⁺(τ, 1) + ⌊n/2⌋)`. Then the parameter `0` on `W` fits `O`. -/
theorem fitsParams_zero (hr : Fintype.card r = 1) (hs : ∀ c, O.signs c = 1)
    (hnum : ∀ c, O.numbering c = 0) (hplus : ∀ τ i, i ≠ 1 → O.colsPlus τ i = 0)
    (hminus : ∀ τ i, O.colsMinus τ i = 0)
    (hweight : ∀ τ, O.weight τ = -((O.colsPlus τ 1 : ℤ) + (n / 2 : ℕ))) :
    O.FitsParams 0 := by
  have hn : 1 < n := hr ▸ O.card_lt
  have hneg : O.negCount = 0 := by
    rw [negCount_def, Fintype.card_eq_zero_iff]
    exact ⟨fun c ↦ by simpa [hs c] using c.property⟩
  have hsub : Subsingleton r := Fintype.card_le_one_iff_subsingleton.1 hr.le
  have hP := O.paramV_of_isRow hplus hminus
  have : Nonempty r := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun τ ↦ ?_, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i _ ↦ hminus τ i⟩
  · have hw := hweight τ
    refine
      { left := ⟨fun a b _ ↦ Subsingleton.elim a b, fun c ↦ by simp [hr],
          fun a b hab ↦ absurd (Subsingleton.elim a b ▸ rfl) hab⟩
        right := ⟨fun a b hab ↦ ?_, fun a ↦ ?_, fun a b hab ↦ absurd rfl hab⟩
        entries_of_le := fun _ ↦ ?_
        entries_of_ge := fun h ↦ absurd h (by simp; omega)
        sign_of_pos := fun c _ _ _ ↦ by simp [hs c]
        sign_of_neg := fun c _ _ hlt ↦ ?_ }
    · rw [hP, hP] at hab
      have := a.isLt
      have := b.isLt
      exact Fin.ext (by split_ifs at hab <;> omega)
    · rw [hP, Fintype.card_fin]
      split_ifs
      · exact ⟨(O.colsPlus τ 1 : ℤ) + n - 1 - a, by ring⟩
      · exact ⟨n - 1 - a, by ring⟩
    · have hconst : univ.image (shiftedEntry ((n / 2 : ℕ) + O.weight τ) n (0 : r → ℤ)) =
          {2 * (O.colsPlus τ 1 : ℤ) + n} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_singleton, shiftedEntry_def,
          Pi.zero_apply, hw, exists_const]
        constructor <;> intro h <;> omega
      simp only [hneg, Nat.cast_zero, hr, Fintype.card_fin, Pi.zero_apply, hconst]
      exact O.image_shiftedEntry_paramV hplus hminus (by omega) τ
    · simp only [shiftedEntry_def, hw, Pi.zero_apply, Fintype.card_fin] at hlt
      omega
  · simp [hnum]
  · have hcard : Fintype.card {c // O.signs c = 1} = 1 :=
      (Fintype.card_congr (Equiv.subtypeUnivEquiv hs)).trans hr
    exact hplus τ i (by omega)

end TauCeti.ThetaLift.DescentPair
