/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The column counts of a target row telescope

For the target row `ς = targetParameter k κ g` with `2 ≤ k ≤ g`, and `1 ≤ j`, the column counts
`max(0, ς(h - 1) - max(ς(h), c - L) - 1)` at the heights `0 < h < k + j - 1`, with
`L = κ + (2 j + 1) g` and `c ≤ g`, are the successive differences of `ς(h - 1) + h`, so their sum
plus `k + j` is `⌊k / 2⌋ + 1 + κ + 2 j g` (`sum_range_toNat_targetParameter_sub_add`).

## Provenance

A step of `New.Data.card_detIndex_add_firstFactorCharExp` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.OneSidedBound

/-- The column counts `max(0, ς(h - 1) - max(ς(h), c - L) - 1)` of a target row `ς` at the heights
`0 < h < k + j - 1` telescope: for `2 ≤ k ≤ g`, `1 ≤ j`, `c ≤ g` and `L = κ + (2 j + 1) g`, their
sum plus `k + j` is `⌊k / 2⌋ + 1 + κ + 2 j g`. -/
theorem sum_range_toNat_targetParameter_sub_add {k κ g j c L : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hkg : k ≤ g) (hc : c ≤ g) (hL : L = κ + (2 * j + 1) * g) :
    ∑ h ∈ Finset.range (k + j - 1), (if 0 < h then (targetParameter k κ g (h - 1) -
        max (targetParameter k κ g h) ((c : ℤ) - L) - 1).toNat else 0) + (k + j) =
      k / 2 + 1 + κ + 2 * j * g := by
  have hanti : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.2 ⟨by omega, fun _ ↦ by omega⟩
  have hlast : targetParameter k κ g (k + j - 2) = (g : ℤ) - (κ + (2 * j + 1) * g) := by
    have h := targetParameter_sub_one_add (k := k) (by omega) κ g (j - 1)
    rw [show k - 1 + (j - 1) = k + j - 2 by omega] at h
    rw [h, Nat.cast_sub hj]
    push_cast
    ring
  let f : ℕ → ℤ := fun l ↦ targetParameter k κ g (l - 1) + (l ⊔ 1 : ℕ)
  have hdiff : ∀ h ∈ Finset.range (k + j - 1),
      (((if 0 < h then (targetParameter k κ g (h - 1) -
        max (targetParameter k κ g h) ((c : ℤ) - L) - 1).toNat else 0 : ℕ)) : ℤ) =
        f h - f (h + 1) := by
    intro h hh
    rw [Finset.mem_range] at hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp [f]
    · have h1 : targetParameter k κ g h < targetParameter k κ g (h - 1) := hanti (by omega)
      have h2 : targetParameter k κ g (k + j - 2) ≤ targetParameter k κ g h :=
        hanti.antitone (by omega)
      have h3 : max (targetParameter k κ g h) ((c : ℤ) - L) = targetParameter k κ g h := by
        refine max_eq_left ?_
        rw [hlast] at h2
        rw [hL]
        push_cast
        linarith [(Nat.cast_le (α := ℤ)).2 hc]
      simp only [hpos, ↓reduceIte, h3, f]
      rw [Int.toNat_of_nonneg (by omega), show h + 1 - 1 = h by omega,
        show h ⊔ 1 = h by omega, show (h + 1) ⊔ 1 = h + 1 by omega]
      push_cast
      ring
  have hsum := Finset.sum_range_sub' f (k + j - 1)
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl hdiff, hsum]
  simp only [f, Nat.zero_sub, show k + j - 1 - 1 = k + j - 2 by omega, hlast,
    targetParameter_of_succ_lt κ g (show 0 + 1 < k by omega),
    show (0 : ℕ) ⊔ 1 = 1 by omega, show (k + j - 1) ⊔ 1 = k + j - 1 by omega]
  push_cast [Nat.cast_sub (show 1 ≤ k + j by omega)]
  ring

end TauCeti.OneSidedBound
