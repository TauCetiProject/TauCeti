/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
import Mathlib.Basic.ENNReal.Inv

/-!
# Extended natural numbers as extended nonnegative reals

The `WithTop.recTopCoe` expression used for extended hitting-time means agrees with the
canonical coercion from `ℕ∞` to `ℝ≥0∞`, which commutes with finite sums
(`ENat.toENNReal_sum`). The `toReal` of an element `v` of `ℕ∞`, cast to `ℝ≥0∞`, is the real cast
of `v.toNat`. On `WithTop ℕ`, a synonym of `ℕ∞` with its own cast of `ℕ`, the coercion sends
casts and `⊤` to casts and `⊤` (`ENat.toENNReal_natCast_withTop`, `ENat.toENNReal_top_withTop`),
which gives rescaled finite times (`ENat.toENNReal_natCast_withTop_div_ofReal`) and compares their
gaps with real numbers (`ENat.toENNReal_natCast_withTop_div_ofReal_sub_lt_iff`). For a finite set
`s`, casting `s.encard` to `ℝ≥0∞` agrees with the natural cast of `s.ncard`
(`Set.Finite.toENNReal_encard`).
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

/-- `WithTop ℕ` is `ℕ∞` with its own cast of `ℕ`, which the coercion to `ℝ≥0∞` sends to the cast
of `ℕ` in `ℝ≥0∞`, as for `ℕ∞`. This is useful for `WithTop ℕ`-valued hitting times. -/
@[simp]
theorem toENNReal_natCast_withTop (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

/-- The coercion to `ℝ≥0∞` sends the top element of `WithTop ℕ`, that is of `ℕ∞`, to `⊤`. -/
@[simp]
theorem toENNReal_top_withTop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ :=
  ENat.toENNReal_top

/-- A finite time in `WithTop ℕ`, on the time scale `A > 0`, as an extended nonnegative real. -/
theorem toENNReal_natCast_withTop_div_ofReal (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ENat.toENNReal (n : WithTop ℕ) / ENNReal.ofReal A = ENNReal.ofReal (n / A) := by
  rw [ENNReal.ofReal_div_of_pos hA, ENNReal.ofReal_natCast, toENNReal_natCast_withTop]

/-- On the time scale `A > 0`, the rescaled gap between finite times `i` and `k` in `WithTop ℕ` is
less than `y > 0` if and only if `k - i < y A`. -/
theorem toENNReal_natCast_withTop_div_ofReal_sub_lt_iff (i k : ℕ) {A y : ℝ} (hA : 0 < A)
    (hy : 0 < y) :
    ENat.toENNReal (k : WithTop ℕ) / ENNReal.ofReal A -
        ENat.toENNReal (i : WithTop ℕ) / ENNReal.ofReal A < ENNReal.ofReal y ↔
      (k : ℝ) - i < y * A := by
  rw [toENNReal_natCast_withTop_div_ofReal _ hA,
    toENNReal_natCast_withTop_div_ofReal _ hA,
    ← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_lt_ofReal_iff hy, ← sub_div,
    div_lt_iff₀ hA]

end ENat

namespace Set

/-- For a finite set `s`, casting `s.encard` from `ℕ∞` to `ℝ≥0∞` equals the natural cast of
`s.ncard`. -/
theorem Finite.toENNReal_encard {α : Type*} {s : Set α} (hs : s.Finite) :
    (s.encard : ℝ≥0∞) = s.ncard := by
  rw [← hs.cast_ncard_eq, ENat.toENNReal_coe]

end Set
