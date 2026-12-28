/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card

/-!
# Extended natural numbers as extended nonnegative reals

The `WithTop.recTopCoe` expression used for extended hitting-time means agrees with the
canonical coercion from `ℕ∞` to `ℝ≥0∞`, which commutes with finite sums
(`ENat.toENNReal_sum`). The `toReal` of an element `v` of `ℕ∞`, cast to `ℝ≥0∞`, is the real cast
of `v.toNat`. For a finite set `s`, casting `s.encard` to `ℝ≥0∞` agrees with the natural cast of
`s.ncard` (`Set.Finite.toENNReal_encard`).
-/

public section

open scoped ENNReal

namespace WithTop

/-- Sending infinity to infinity and natural numbers to their casts is `ENat.toENNReal`.
Use explicitly: as a global simp rule, this can leave a cast of `WithTop` infinity that
simp lemmas for `ENat` infinity do not match. -/
theorem recTopCoe_top_natCast_eq_toENNReal (t : WithTop ℕ) :
    t.recTopCoe (⊤ : ℝ≥0∞) (fun n => (n : ℝ≥0∞)) = ENat.toENNReal t := by
  induction t using WithTop.recTopCoe with
  | top => exact ENat.toENNReal_top.symm
  | coe n => exact (ENat.toENNReal_coe n).symm

end WithTop

namespace ENat

/-- The `toReal` of an element of `ℕ∞`, cast to `ℝ≥0∞`, is the real cast of its `toNat`; both are
`0` at `⊤`. -/
@[simp]
theorem toReal_toENNReal (v : ℕ∞) : (v : ℝ≥0∞).toReal = (v.toNat : ℝ) := by
  induction v using ENat.recTopCoe <;> simp

/-- The coercion from `ℕ∞` to `ℝ≥0∞` commutes with finite sums. -/
@[simp, norm_cast]
theorem toENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) :=
  map_sum toENNRealRingHom f s

end ENat

namespace Set

/-- For a finite set `s`, casting `s.encard` from `ℕ∞` to `ℝ≥0∞` equals the natural cast of
`s.ncard`. -/
theorem Finite.toENNReal_encard {α : Type*} {s : Set α} (hs : s.Finite) :
    (s.encard : ℝ≥0∞) = s.ncard := by
  rw [← hs.cast_ncard_eq, ENat.toENNReal_coe]

end Set
