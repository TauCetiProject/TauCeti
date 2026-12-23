/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.DefiniteBlockRule

/-!
# The parameter `0` fits a descent pair from a positive definite line

Let `O` be a descent pair from a positive definite line `W` (one basis vector, of sign `1` and
number `0`) whose weight on `V = I_n` has the single row `k⁺(τ, 1)` at each infinite place `τ`
(`k⁺(τ, i) = 0` for `i ≠ 1`, `k⁻ = 0`), and whose character has weight
`e_μ(τ) = -(k⁺(τ, 1) + ⌊n/2⌋)`. Then the parameter `0` on `W` fits `O`.

The block rule is the definite block rule `TauCeti.IsDoubledHCParameter.isBlockRule_one_one_iff`:
`0` on `W` is the doubled parameter of `(k⁺(τ, ·), 0)`, since `e_μ(τ) + ⌊n/2⌋ + k⁺(τ, 1) = 0`.

## Main results

* `TauCeti.ThetaLift.DescentPair.fitsParams_zero`: the parameter `0` fits `O`.

## Attribution

Adapted from `New.LValueData.isHCParam_zero` and `New.LValueData.fitsParams_descentPair` in
`src/New/OneLift/HeckeValues/CharacterLift.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
block rule follows from a general correspondence of lift weights; here it is the definite block
rule on main.
-/

public section

open NumberField Finset TauCeti.DiscreteSeries

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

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
  refine ⟨fun τ ↦ ?_, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i _ ↦ hminus τ i⟩
  · have hcol (h : ℕ) : O.columnWeight τ h = if h = 1 then O.colsPlus τ 1 else 0 := by
      rw [columnWeight_def, hminus, add_zero]
      split_ifs with h1
      · rw [h1]
      · exact hplus τ h h1
    have hdet : O.detWeight τ = 0 := by simp [detWeight_def, hminus]
    rw [show O.signs = 1 from funext hs, hneg, Nat.cast_zero]
    refine (IsDoubledHCParameter.isBlockRule_one_one_iff (κ := O.columnWeight τ) ?_ ?_ ?_ _).2 ?_
    · refine isDoubledHCParameter_iff.2
        ⟨fun a b _ ↦ Subsingleton.elim a b, fun c ↦ ⟨0, by simp [hr], ?_⟩⟩
      rw [Pi.zero_apply, Pi.zero_apply, doubledHCParameter_eq, hr, hcol, hweight τ]
      simp only [↓reduceIte]
      -- `Ioo 0 1` is empty.
      rw [Finset.sum_eq_zero fun h hh ↦ absurd (mem_Ioo.1 hh) (by omega)]
      ring
    · simp only [hr, Fintype.card_fin]
      exact hn
    · intro h h1 _
      rw [hr] at h1
      rw [hcol]
      split_ifs <;> omega
    · simpa only [hdet] using O.isDoubledHCParameter_paramV τ
  · simp [hnum]
  · have hcard : Fintype.card {c // O.signs c = 1} = 1 :=
      (Fintype.card_congr (Equiv.subtypeUnivEquiv hs)).trans hr
    exact hplus τ i (by omega)

end TauCeti.ThetaLift.DescentPair
