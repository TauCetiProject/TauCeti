/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Representatives in `[0, 1)` on `AddCircle (1 : 𝕜)` as fractional parts

On `AddCircle (1 : 𝕜)` over a linearly ordered floor field, the representative in `[0, 1)` given
by `AddCircle.equivIco 1 0` is the fractional part of any lift.

## Main declarations

* `AddCircle.coe_equivIco_one_apply_coe`: the representative in `[0, 1)` of the class of `a` is
  `Int.fract a`.
* `AddCircle.fract_intCast_mul_equivIco`: the fractional part of `c⟨x⟩` is `⟨c x⟩`, where `⟨y⟩` is
  the representative of `y`.
-/

public section

namespace AddCircle

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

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

end AddCircle
