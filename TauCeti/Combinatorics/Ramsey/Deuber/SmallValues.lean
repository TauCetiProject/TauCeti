/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Deuber
public import TauCeti.Combinatorics.VanDerWaerden.SmallValues

/-!
# The `(2, 1, 1)` numbers in two colours

A `(2, 1, 1)`-set with generators `x > y` is `{x - y, x, x + y, y}`: a three-term progression
together with its common difference. This file computes the two numbers attached to it for two
colours.

* `TauCeti.mpcRowMonoNumber_two_one_one_fin_two`: the row-monochromatic number is `9`. A
  row-monochromatic `(2, 1, 1)`-set is a monochromatic three-term progression, so this is the van
  der Waerden number `vdWNumber 3 (Fin 2) = 9`.
* `TauCeti.mpcNumber_two_one_one_fin_two`: the `(2, 1, 1)` number is `17`. Every colouring of
  `{1, …, 17}` with two colours has `0 < y < x` with `x + y ≤ 17` and `x - y`, `x`, `x + y`, `y` of
  one colour, and the colouring of `{1, …, 16}` with colour `1` on `3, 5, 6, 7, 10, 11, 12, 14`
  has none. In two colours, Deuber's bound `TauCeti.mpcNumber_le_mpcRowMonoNumber` compares this
  value with the row-monochromatic `(5, 1, 1)` number.

There are `2 ^ 17` colourings of `{1, …, 17}`, too many to check one by one in the kernel. The
upper bound instead colours `1, 2, …` in turn and abandons a partial colouring as soon as it
contains such a configuration, so that only `731` partial colourings are visited.
-/

public section

namespace TauCeti

/-- Check: with two colours, the row-monochromatic `(2, 1, 1)` number is `9`. -/
@[simp]
theorem mpcRowMonoNumber_two_one_one_fin_two : mpcRowMonoNumber 2 1 1 (Fin 2) = 9 := by
  rw [mpcRowMonoNumber_two_one, Combinatorics.vdWNumber_three_fin_two]

/-! ### The `(2, 1, 1)` number -/

/-- A colouring `χ` has a monochromatic `(2, 1, 1)`-set inside `[1, n]`. The bounds `y < n` and
`x < n`, implied by the others, make the property decidable. -/
private def HasMonoMPCSet (n : ℕ) (χ : ℕ → Fin 2) : Prop :=
  ∃ y < n, ∃ x < n, 0 < y ∧ y < x ∧ x + y ≤ n ∧
    χ (x - y) = χ x ∧ χ (x + y) = χ x ∧ χ y = χ x

private instance (n : ℕ) (χ : ℕ → Fin 2) : Decidable (HasMonoMPCSet n χ) := by
  unfold HasMonoMPCSet
  infer_instance

private theorem HasMonoMPCSet.mono {n n' : ℕ} {χ : ℕ → Fin 2} (h : HasMonoMPCSet n χ)
    (hn : n ≤ n') : HasMonoMPCSet n' χ := by
  obtain ⟨y, -, x, -, hy, hyx, hxy, h⟩ := h
  exact ⟨y, by omega, x, by omega, hy, hyx, by omega, h⟩

/-- Only the colours of `1, …, n` matter. -/
private theorem HasMonoMPCSet.congr {n : ℕ} {χ χ' : ℕ → Fin 2} (h : HasMonoMPCSet n χ)
    (hχ : ∀ t, 1 ≤ t → t ≤ n → χ t = χ' t) : HasMonoMPCSet n χ' := by
  obtain ⟨y, hyn, x, hxn, hy, hyx, hxy, h₁, h₂, h₃⟩ := h
  refine ⟨y, hyn, x, hxn, hy, hyx, hxy, ?_⟩
  rw [← hχ (x - y) (by omega) (by omega), ← hχ x (by omega) (by omega),
    ← hχ (x + y) (by omega) (by omega), ← hχ y (by omega) (by omega)]
  exact ⟨h₁, h₂, h₃⟩

/-- `searchMonoMPCSet k χ r` checks that every colouring which agrees with `χ` on `1, …, k` has a
monochromatic `(2, 1, 1)`-set inside `[1, k + r]`, by trying both colours for `k + 1` unless the
colours of `1, …, k` already contain one. -/
private def searchMonoMPCSet : ℕ → (ℕ → Fin 2) → ℕ → Bool
  | k, χ, 0 => decide (HasMonoMPCSet k χ)
  | k, χ, r + 1 => decide (HasMonoMPCSet k χ) ||
      (searchMonoMPCSet (k + 1) (Function.update χ (k + 1) 0) r &&
        searchMonoMPCSet (k + 1) (Function.update χ (k + 1) 1) r)

/-- Soundness of the search: if `searchMonoMPCSet k χ r` succeeds, every colouring agreeing with
`χ` on `1, …, k` has a monochromatic `(2, 1, 1)`-set inside `[1, k + r]`. -/
private theorem hasMonoMPCSet_of_searchMonoMPCSet {r k : ℕ} {χ : ℕ → Fin 2}
    (h : searchMonoMPCSet k χ r = true) (χ' : ℕ → Fin 2)
    (hχ : ∀ t, 1 ≤ t → t ≤ k → χ t = χ' t) : HasMonoMPCSet (k + r) χ' := by
  induction r generalizing k χ with
  | zero => exact (of_decide_eq_true h).congr hχ
  | succ r ih =>
    simp only [searchMonoMPCSet, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₀, h₁⟩
    · exact ((of_decide_eq_true h).congr hχ).mono (by omega)
    -- Follow the branch with the colour that `χ'` gives to `k + 1`.
    have hbranch :
        searchMonoMPCSet (k + 1) (Function.update χ (k + 1) (χ' (k + 1))) r = true := by
      rcases Fin.exists_fin_two.1 ⟨χ' (k + 1), rfl⟩ with h | h <;> rw [h] <;> assumption
    have := ih hbranch fun t ht htk ↦ by
      rcases eq_or_ne t (k + 1) with rfl | htk'
      · rw [Function.update_self]
      · rw [Function.update_of_ne htk']
        exact hχ t ht (by omega)
    rwa [Nat.add_right_comm] at this

/-- Every colouring of `{1, …, 17}` with two colours has a monochromatic `(2, 1, 1)`-set. -/
theorem isMPCBound_two_one_one_fin_two : IsMPCBound 2 1 1 (Fin 2) 17 := by
  have key : searchMonoMPCSet 0 (fun _ ↦ 0) 17 = true := by decide +kernel
  refine isMPCBound_two_one_one_iff.2 fun χ ↦ ?_
  obtain ⟨y, -, x, -, hy, hyx, hxy, h⟩ :=
    hasMonoMPCSet_of_searchMonoMPCSet key χ fun t ht ht0 ↦ by omega
  exact ⟨x, y, hy, hyx, hxy, h⟩

/-- `16` is not a `(2, 1, 1)` bound in two colours: the colouring with colour `1` on
`3, 5, 6, 7, 10, 11, 12, 14` and `0` elsewhere has no monochromatic `(2, 1, 1)`-set inside
`[1, 16]`. -/
theorem not_isMPCBound_two_one_one_fin_two : ¬ IsMPCBound 2 1 1 (Fin 2) 16 := fun h ↦ by
  let χ : ℕ → Fin 2 := fun t ↦ if t ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) then 1 else 0
  have key : ¬ HasMonoMPCSet 16 χ := by decide +kernel
  obtain ⟨x, y, hy, hyx, hxy, hχ⟩ := isMPCBound_two_one_one_iff.1 h χ
  exact key ⟨y, by omega, x, by omega, hy, hyx, hxy, hχ⟩

/-- Check: with two colours, the `(2, 1, 1)` number is `17`. -/
@[simp]
theorem mpcNumber_two_one_one_fin_two : mpcNumber 2 1 1 (Fin 2) = 17 :=
  le_antisymm isMPCBound_two_one_one_fin_two.mpcNumber_le
    (not_lt.1 fun h ↦ not_isMPCBound_two_one_one_fin_two
      ((isMPCBound_iff_mpcNumber_le le_rfl).2 (Nat.lt_succ_iff.1 h)))

end TauCeti
