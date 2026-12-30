/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# Translating lower bounds in `WithTop G`

For a linearly ordered additive commutative group `G`, translating an element `x : WithTop G`
by a finite `c : G` translates its finite lower bounds by the same amount. These are the
`WithTop` versions of `sub_le_iff_le_add` and `sub_le_sub_iff_right`, which do not apply
directly since `WithTop G` is not a group. It also records that `0 ≠ ⊤` in any nontrivial
linearly ordered additive commutative monoid with top, generalising the group version
`LinearOrderedAddCommGroupWithTop.zero_ne_top`. Equations for `x + c` are translated in the
same way, and a nonzero natural multiple preserves finite lower bounds.

## Main results

* `WithTop.coe_le_add_coe_iff`: `k ≤ x + c ↔ k - c ≤ x`.
* `WithTop.coe_lt_add_coe_iff`: `k < x + c ↔ k - c < x`.
* `WithTop.coe_sub_le_sub_coe_iff`: `k - c ≤ x - c ↔ k ≤ x`.
* `WithTop.add_coe_eq_coe_iff`: `x + c = k ↔ x = k - c`.
* `WithTop.coe_nsmul_le_nsmul_iff`: `n • k ≤ n • x ↔ k ≤ x` for `n ≠ 0`.
* `LinearOrderedAddCommMonoidWithTop.zero_ne_top`, `LinearOrderedAddCommMonoidWithTop.top_ne_zero`:
  `0 ≠ ⊤` in a nontrivial linearly ordered additive commutative monoid with top.
-/

public section

namespace WithTop

/-- The equation `x + c = k` with finite `c` and `k` determines `x`. -/
theorem add_coe_eq_coe_iff {G : Type*} [AddGroup G] {x : WithTop G} {k c : G} :
    x + c = k ↔ x = ((k - c : G) : WithTop G) := by
  cases x with
  | top => simp only [top_add, top_ne_coe]
  | coe x => rw [← coe_add, coe_inj, coe_inj, eq_sub_iff_add_eq]

/-- Multiplying both sides of a finite lower bound by a nonzero natural number preserves it. -/
theorem coe_nsmul_le_nsmul_iff {G : Type*} [AddMonoid G] [LinearOrder G] [AddLeftStrictMono G]
    [AddRightStrictMono G] {x : WithTop G} {k : G} {n : ℕ} (hn : n ≠ 0) :
    ((n • k : G) : WithTop G) ≤ n • x ↔ (k : WithTop G) ≤ x := by
  cases x with
  | top => simp only [nsmul_top_of_ne_zero hn, le_top]
  | coe x => rw [← coe_nsmul, coe_le_coe, coe_le_coe, nsmul_le_nsmul_iff_right hn]

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {x : WithTop G}
  {k c : G}

/-- A finite lower bound `k` of `x + c` is a lower bound `k - c` of `x`. -/
theorem coe_le_add_coe_iff : (k : WithTop G) ≤ x + c ↔ ((k - c : G) : WithTop G) ≤ x := by
  rw [← add_le_add_iff_left_of_ne_top (a := (c : WithTop G)) coe_ne_top
    (b := ((k - c : G) : WithTop G)), ← coe_add, sub_add_cancel]

/-- A finite strict lower bound `k` of `x + c` translates to the strict lower bound `k - c`
of `x`. -/
theorem coe_lt_add_coe_iff : (k : WithTop G) < x + c ↔ ((k - c : G) : WithTop G) < x := by
  rw [← add_lt_add_iff_left_of_ne_top (a := (c : WithTop G)) coe_ne_top
    (b := ((k - c : G) : WithTop G)), ← coe_add, sub_add_cancel]

/-- Subtracting a finite `c` from both sides of a finite lower bound preserves it. -/
theorem coe_sub_le_sub_coe_iff : ((k - c : G) : WithTop G) ≤ x - c ↔ (k : WithTop G) ≤ x := by
  rw [LinearOrderedAddCommGroup.coe_sub,
    LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top coe_ne_top]

end WithTop

namespace LinearOrderedAddCommMonoidWithTop

variable {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ] [Nontrivial Γ]

/-- In a nontrivial linearly ordered additive commutative monoid with top, `0 ≠ ⊤`. -/
@[simp]
theorem zero_ne_top : (0 : Γ) ≠ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (⊤ : Γ)
  exact hx (by rw [← add_zero x, h]; simp)

/-- In a nontrivial linearly ordered additive commutative monoid with top, `⊤ ≠ 0`. -/
@[simp]
theorem top_ne_zero : (⊤ : Γ) ≠ 0 :=
  zero_ne_top.symm

end LinearOrderedAddCommMonoidWithTop
