/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# Windows on a finite cycle

A window is the set of positions visited by a fixed number of consecutive steps, starting at
its given position. If the window wraps more than once, it counts each position only once.
-/

public section

namespace Fin

/-- The `l` consecutive positions starting at `t`, with indices taken modulo `n`. -/
def cyclicWindow {n : ℕ} (t : Fin n) (l : ℕ) : Finset (Fin n) :=
  (Finset.range l).image fun j ↦ ⟨(t.val + j) % n, Nat.mod_lt _ t.pos⟩

/-- Membership means lying at some offset less than the window length, modulo `n`. -/
@[simp] theorem mem_cyclicWindow {n : ℕ} {i t : Fin n} {l : ℕ} :
    i ∈ t.cyclicWindow l ↔ ∃ j < l, (t.val + j) % n = i.val := by
  simp [cyclicWindow, Fin.ext_iff]

/-- There are at most `l` distinct positions in a window of length `l`. -/
theorem card_cyclicWindow_le {n : ℕ} (t : Fin n) (l : ℕ) : (t.cyclicWindow l).card ≤ l := by
  simpa only [cyclicWindow, Finset.card_range] using Finset.card_image_le
    (s := Finset.range l) (f := fun j ↦ (⟨(t.val + j) % n, Nat.mod_lt _ t.pos⟩ : Fin n))

end Fin
