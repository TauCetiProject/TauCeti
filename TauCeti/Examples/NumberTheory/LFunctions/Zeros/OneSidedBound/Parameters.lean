/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters

/-!
# Small nonsplit primes for one-sided prime sum parameters

The pair `(18480, 9239)` satisfies the parameter congruence. Every prime below `13` splits
for every parameter whose base modulus is divisible by `18480`. The pair `(18480, 138599)`
attains this lower bound.
-/

open TauCeti.OneSidedBound

/-- The half-modulus representative `9239 = 18480 / 2 - 1` is itself prime. -/
example : ∃ P : Parameters, P.q₀ = 18480 ∧ P.d = 9239 :=
  ⟨Parameters.ofModEq (q₀ := 18480) (d := 9239) (by decide) (by norm_num) (by decide),
    by simp, by simp⟩

/-- The smallest prime that can fail to split for a modulus divisible by `18480` is `13`. -/
example : IsLeast
    {p : ℕ | p.Prime ∧ ∃ P : Parameters, 18480 ∣ P.q₀ ∧ legendreSym P.d p ≠ 1} 13 := by
  constructor
  · let P := Parameters.ofModEq (q₀ := 18480) (d := 138599) (by decide) (by norm_num) (by decide)
    refine ⟨by decide, P, by simp [P], ?_⟩
    rw [jacobiSym.legendreSym.to_jacobiSym]
    norm_num [P]
  · rintro p ⟨hp, P, hq₀, hχ⟩
    apply P.thirteen_le_of_legendreSym_ne_one _ hp.ne_zero hχ
    exact P.legendreSym_eq_one_of_dvd_q₁ (s := 0)
      (((by decide : 11 ∣ 18480).trans hq₀).trans (P.q₀_dvd_q₁ 0))
