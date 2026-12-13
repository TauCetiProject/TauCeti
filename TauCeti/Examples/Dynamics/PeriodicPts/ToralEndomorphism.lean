/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism

/-!
# Worked examples: periodic points of the cat map and of the doubling map

The cat map `TauCeti.catMap = !![2, 1; 1, 1]` has determinant `1` and `det (1 - catMap ^ n) < 0`
for every `n ≠ 0` (`TauCeti.det_one_sub_catMap_pow_neg`), so the periodic points of its toral
automorphism are exactly the points of finite order of the two-torus
(`TauCeti.mem_periodicPts_toralEndomorphism_catMap_iff`). Its square has
`|det (1 - catMap ^ 2)| = |det !![-4, -3; -3, -1]| = 5` fixed points
(`TauCeti.natCard_fixedPoints_iterate_two_toralEndomorphism_catMap`).

The hypothesis `det A = ±1` cannot be dropped from
`TauCeti.mem_periodicPts_toralEndomorphism_iff_isOfFinAddOrder`. The `1 × 1` matrix `(2)` induces
the doubling map of the circle, and no power of `2` is `1`, but the point `1/2` has order `2` and is
not periodic: the doubling map sends it to the fixed point `0`
(`TauCeti.exists_isOfFinAddOrder_notMem_periodicPts_toralEndomorphism_two`).
-/

public section

open Function

namespace TauCeti

/-- **Periodic points of the cat map.** The periodic points of the toral automorphism of the cat
map `!![2, 1; 1, 1]` are exactly the points of finite order of the two-torus. -/
theorem mem_periodicPts_toralEndomorphism_catMap_iff (x : UnitAddTorus (Fin 2)) :
    x ∈ periodicPts (toralEndomorphism catMap) ↔ IsOfFinAddOrder x :=
  mem_periodicPts_toralEndomorphism_iff_isOfFinAddOrder (by simp [det_catMap])
    (fun _ hn ↦ (det_one_sub_catMap_pow_neg hn.ne').ne) x

/-- **Check.** The square of the toral automorphism of the cat map has `5` fixed points. -/
theorem natCard_fixedPoints_iterate_two_toralEndomorphism_catMap :
    Nat.card (fixedPoints (⇑(toralEndomorphism catMap))^[2]) = 5 := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism, catMap_def]
  decide

/-- **Check.** The doubling map of the circle, the toral endomorphism of the `1 × 1` matrix `(2)`,
has a point of finite order that is not periodic: the point `1/2`, sent to the fixed point `0`. -/
theorem exists_isOfFinAddOrder_notMem_periodicPts_toralEndomorphism_two :
    ∃ x : UnitAddTorus (Fin 1), IsOfFinAddOrder x ∧
      x ∉ periodicPts (toralEndomorphism !![(2 : ℤ)]) := by
  set x : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have h2x : (2 : ℕ) • x = 0 := by
    ext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul]
    norm_num
  have hfx : toralEndomorphism !![(2 : ℤ)] x = 0 := by
    ext i
    norm_num [x, ← AddCircle.coe_zsmul]
  -- The class of `1/2` has order `2`, so it is not `0`.
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := congr_fun h 0
    have hhalf := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (n := 2) two_pos
    rw [Nat.cast_ofNat, h0, addOrderOf_zero] at hhalf
    omega
  refine ⟨x, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, h2x⟩, fun ⟨n, hn, hxn⟩ ↦ hx0 ?_⟩
  -- Every positive iterate sends `x` to the fixed point `0`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [← hxn.eq, zero_add, iterate_succ_apply, hfx, iterate_fixed (map_zero _)]

end TauCeti
