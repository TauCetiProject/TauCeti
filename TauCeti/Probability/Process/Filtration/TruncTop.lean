/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration

/-!
# Ending a filtration at the ambient σ-algebra

`ℱ.truncTop n` agrees with a filtration `ℱ` indexed by `ℕ` before time `n` and is the ambient
σ-algebra from time `n` on. Relative to it, every function is known at time `n`, so a
conditional expectation at that time can be taken to be the function itself. This closes a
finite martingale at its terminal value. It stays σ-finite whenever `ℱ` is.

## Main declarations

* `MeasureTheory.Filtration.truncTop`: the filtration ending at the ambient σ-algebra.
* `MeasureTheory.Filtration.truncTop_of_lt`, `MeasureTheory.Filtration.truncTop_of_le`: its
  levels before and from time `n`.
-/

public section

namespace MeasureTheory.Filtration

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The filtration that agrees with `ℱ` before time `n` and is the ambient σ-algebra from
time `n` on. -/
def truncTop (ℱ : Filtration ℕ m) (n : ℕ) : Filtration ℕ m where
  seq i := if i < n then ℱ i else m
  mono' i j hij := by
    beta_reduce
    split_ifs <;> first | exact ℱ.mono hij | exact ℱ.le _ | exact le_rfl | omega
  le' i := by
    split_ifs
    exacts [ℱ.le i, le_rfl]

/-- Level `i` of `ℱ.truncTop n` is `ℱ i` before time `n` and the ambient σ-algebra after. -/
theorem truncTop_apply (ℱ : Filtration ℕ m) (n i : ℕ) :
    ℱ.truncTop n i = if i < n then ℱ i else m := (rfl)

/-- Before time `n`, `ℱ.truncTop n` agrees with `ℱ`. -/
@[simp]
theorem truncTop_of_lt {ℱ : Filtration ℕ m} {n i : ℕ} (hi : i < n) : ℱ.truncTop n i = ℱ i := by
  rw [truncTop_apply, ite_eq_left hi]

/-- From time `n` on, `ℱ.truncTop n` is the ambient σ-algebra. -/
@[simp]
theorem truncTop_of_le {ℱ : Filtration ℕ m} {n i : ℕ} (hi : n ≤ i) : ℱ.truncTop n i = m := by
  rw [truncTop_apply, ite_eq_right (Nat.not_lt.mpr hi)]

/-- Ending a σ-finite filtration at the ambient σ-algebra keeps it σ-finite: the ambient
measure is σ-finite because already its trim to `ℱ 0` is. -/
instance {μ : Measure Ω} {ℱ : Filtration ℕ m} [SigmaFiniteFiltration μ ℱ] {n : ℕ} :
    SigmaFiniteFiltration μ (ℱ.truncTop n) := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le 0)
  have : SigmaFinite (μ.trim (le_rfl : m ≤ m)) := by rw [trim_eq_self]; infer_instance
  refine ⟨fun i ↦ ?_⟩
  by_cases hi : i < n
  · exact sigmaFiniteTrim_mono _ (truncTop_of_lt hi).ge
  · exact sigmaFiniteTrim_mono _ (truncTop_of_le (ℱ := ℱ) (Nat.not_lt.mp hi)).ge

end MeasureTheory.Filtration
