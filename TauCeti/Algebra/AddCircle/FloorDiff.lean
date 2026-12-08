/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# The integer parts `m_c` on `ℚ/ℤ` and their distribution relation

For an integer `c` and a point `x` of `AddCircle (1 : 𝕜)`, with representative `⟨x⟩ ∈ [0, 1)`,
`AddCircle.floorDiff c x` is the integer `m_c(x) = ⌊c⟨x⟩⌋ - ⌊c⟨-x⟩⌋`. Over `𝕜 = ℚ` these are the
exponents of the Stickelberger-type elements built from quotients of Gauss sums.

Hermite's identity for representatives says that the representatives of the `r` translates of
`x ∈ ℚ/ℤ` by the points `v b / r`, for a unit `v` mod `r`, add up to `⟨r x⟩ + ∑_{b < r} b / r`.
For `c` prime to `r` it gives the distribution relation `∑_{b mod r} m_c(x + v b / r) = m_c(r x)`.

## Main declarations

* `AddCircle.floorDiff`: the integer `m_c(x) = ⌊c⟨x⟩⌋ - ⌊c⟨-x⟩⌋`.
* `AddCircle.coe_equivIco_one_apply_coe`: the representative in `[0, 1)` of the class of `a` is
  `Int.fract a`.
* `AddCircle.fract_intCast_mul_equivIco`: the fractional part of `c⟨x⟩` is `⟨c x⟩`.
* `AddCircle.intCast_floorDiff`: `m_c(x) = (c⟨x⟩ - ⟨c x⟩) - (c⟨-x⟩ - ⟨-c x⟩)`.
* `AddCircle.sum_equivIco_add_toRatAddCircle`: Hermite's identity for the representatives of the
  translates `x + v b / r` in `ℚ/ℤ`.
* `AddCircle.sum_floorDiff_add_toRatAddCircle`: the distribution relation
  `∑_{b mod r} m_c(x + v b / r) = m_c(r x)` for `c` prime to `r`.

## References

Ported from `New.OddPart.floorDiff` and `New.OddPart.sum_floorDiff` in the file
`src/Lib/Cyclotomic/Stickelberger.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source works with its own model of `ℚ/ℤ`
and natural `c`; here `ℚ/ℤ` is `AddCircle (1 : ℚ)`, the points
`b / r` come from `ZMod.toRatAddCircle`, and `c` is any integer.
-/

@[expose] public section

open Finset

namespace AddCircle

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The integer `m_c(x) = ⌊c⟨x⟩⌋ - ⌊c⟨-x⟩⌋`, where `⟨y⟩ ∈ [0, 1)` is the representative of `y`
in `AddCircle (1 : 𝕜)`. -/
noncomputable def floorDiff (c : ℤ) (x : AddCircle (1 : 𝕜)) : ℤ :=
  ⌊c * (equivIco 1 0 x : 𝕜)⌋ - ⌊c * (equivIco 1 0 (-x) : 𝕜)⌋

/-- The representative in `[0, 1)` of the class of `a` in `AddCircle (1 : 𝕜)` is `Int.fract a`. -/
theorem coe_equivIco_one_apply_coe (a : 𝕜) :
    (equivIco 1 0 (a : AddCircle (1 : 𝕜)) : 𝕜) = Int.fract a := by
  rw [coe_equivIco_mk_apply, div_one, mul_one]

/-- The fractional part of `c` times the representative of `x` is the representative of `c • x`. -/
theorem fract_intCast_mul_equivIco (c : ℤ) (x : AddCircle (1 : 𝕜)) :
    Int.fract (c * (equivIco 1 0 x : 𝕜)) = equivIco 1 0 (c • x) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← coe_zsmul, zsmul_eq_mul, coe_equivIco_one_apply_coe, coe_equivIco_one_apply_coe]
  have h : (c : 𝕜) * Int.fract a = c * a - ((c * ⌊a⌋ : ℤ) : 𝕜) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Int.fract_sub_intCast]

/-- `m_c(x) = (c⟨x⟩ - ⟨c x⟩) - (c⟨-x⟩ - ⟨-c x⟩)`, where `⟨y⟩` is the representative of `y` in
`[0, 1)`. -/
theorem intCast_floorDiff (c : ℤ) (x : AddCircle (1 : 𝕜)) :
    (floorDiff c x : 𝕜) = c * equivIco 1 0 x - equivIco 1 0 (c • x) -
      (c * equivIco 1 0 (-x) - equivIco 1 0 (-(c • x))) := by
  rw [floorDiff, Int.cast_sub, ← smul_neg, ← fract_intCast_mul_equivIco,
    ← fract_intCast_mul_equivIco, Int.self_sub_fract, Int.self_sub_fract]

/-- **Hermite's identity** in `ℚ/ℤ`: for a unit `v` modulo `r ≠ 0`, the representatives in `[0, 1)`
of the translates `x + v b / r`, `b ∈ ℤ/r`, add up to `∑_{b < r} b / r` plus the representative
of `r x`. -/
theorem sum_equivIco_add_toRatAddCircle {r : ℕ} [NeZero r] (x : AddCircle (1 : ℚ)) {v : ZMod r}
    (hv : IsUnit v) :
    ∑ b : ZMod r, (equivIco 1 0 (x + ZMod.toRatAddCircle r (v * b)) : ℚ) =
      ∑ b : ZMod r, (b.val : ℚ) / r + equivIco 1 0 (r • x) := by
  -- Reindex by `b ↦ v b`, write `x = a`, and each representative as `y - ⌊y⌋`.
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Fintype.sum_equiv hv.unit.mulLeft (fun b ↦ (equivIco 1 0 ((a : AddCircle (1 : ℚ)) +
    ZMod.toRatAddCircle r (v * b)) : ℚ)) (fun b ↦ (equivIco 1 0 ((a : AddCircle (1 : ℚ)) +
    ZMod.toRatAddCircle r b) : ℚ)) fun _ ↦ by simp]
  have hsum : ∑ b : ZMod r, ⌊a + (b.val : ℚ) / r⌋ = ∑ i ∈ range r, ⌊a + (i : ℚ) / r⌋ := by
    rw [Finset.sum_range]
    refine (Fintype.sum_bijective (fun i : Fin r ↦ ((i : ℕ) : ZMod r)) ?_ _ _ fun i ↦ ?_).symm
    · refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h ↦ Fin.ext ?_, by simp⟩
      simpa [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt] using congrArg ZMod.val h
    · simp [ZMod.val_cast_of_lt i.isLt]
  simp only [ZMod.toRatAddCircle_apply, ← coe_add, ← coe_nsmul, coe_equivIco_one_apply_coe,
    Int.fract, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  -- The floors add up to `⌊r a⌋` by Mathlib's Hermite identity.
  rw [← Int.cast_sum, hsum, Int.sum_floor_add_div]
  ring

/-- **Distribution relation** for `m_c`: for `r ≠ 0`, an integer `c` prime to `r` and a unit `v`
modulo `r`, `∑_{b ∈ ℤ/r} m_c(x + v b / r) = m_c(r x)` for every `x ∈ ℚ/ℤ`. -/
theorem sum_floorDiff_add_toRatAddCircle {r : ℕ} [NeZero r] {c : ℤ} (hc : IsUnit (c : ZMod r))
    (x : AddCircle (1 : ℚ)) {v : ZMod r} (hv : IsUnit v) :
    ∑ b : ZMod r, floorDiff c (x + ZMod.toRatAddCircle r (v * b)) = floorDiff c (r • x) := by
  have h1 (b : ZMod r) : c • (x + ZMod.toRatAddCircle r (v * b)) =
      c • x + ZMod.toRatAddCircle r (c * v * b) := by
    rw [smul_add, ← map_zsmul, zsmul_eq_mul, mul_assoc]
  have h2 (y : AddCircle (1 : ℚ)) (w b : ZMod r) :
      -(y + ZMod.toRatAddCircle r (w * b)) = -y + ZMod.toRatAddCircle r (-w * b) := by
    rw [neg_add, ← map_neg, neg_mul]
  -- Expand each `m_c` through `intCast_floorDiff` and apply Hermite's identity with the units
  -- `v`, `-v`, `c v` and `-(c v)`; the sums `∑ b / r` cancel.
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, intCast_floorDiff, h1, h2, sum_sub_distrib, ← mul_sum,
    sum_equivIco_add_toRatAddCircle _ hv, sum_equivIco_add_toRatAddCircle _ hv.neg,
    sum_equivIco_add_toRatAddCircle _ (hc.mul hv),
    sum_equivIco_add_toRatAddCircle _ (hc.mul hv).neg, smul_neg, smul_comm r c x]
  ring

end AddCircle
