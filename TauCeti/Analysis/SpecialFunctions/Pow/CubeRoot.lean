/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# The real cube root

The real cube root `TauCeti.cubeRoot y = |y|^{1/3} sign(y)` is the inverse of the cube map
`x ↦ x³` on `ℝ` (`TauCeti.pow_three_cubeRoot`, `TauCeti.cubeRoot_pow_three`,
`TauCeti.cubeRoot_eq_iff`, bundled as `TauCeti.cubeEquiv`). It is odd, strictly monotone (so it
preserves order and sign: `TauCeti.cubeRoot_le_cubeRoot`, `TauCeti.cubeRoot_pos_iff`, ...), agrees
with `y ^ (1/3)` for `y ≥ 0`, and is `1/3`-Hölder with constant `2` (`TauCeti.holderWith_cubeRoot`):
it is the signed power `|x|^β sign(x)` of `TauCeti.holderWith_abs_rpow_mul_sign_pow` with `β = 1/3`.
Since `(∛y)³ = y`, the chain rule shows that it is not differentiable at `0`
(`TauCeti.not_differentiableAt_cubeRoot_zero`).
-/

public section

namespace TauCeti

/-- `(x ^ (1/3)) ^ 3 = x` for `x ≥ 0`. -/
private theorem rpow_one_div_three_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx three_ne_zero

/-- The real cube root, `y ↦ |y|^{1/3} sign(y)`. -/
noncomputable def cubeRoot (y : ℝ) : ℝ :=
  |y| ^ (1 / 3 : ℝ) * Real.sign y

/-- The defining formula of `cubeRoot`. -/
theorem cubeRoot_def (y : ℝ) : cubeRoot y = |y| ^ (1 / 3 : ℝ) * Real.sign y := by
  rw [cubeRoot]

/-- The cube of the cube root is the identity. -/
@[simp]
theorem pow_three_cubeRoot (y : ℝ) : cubeRoot y ^ 3 = y := by
  have h := rpow_one_div_three_pow (abs_nonneg y)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [cubeRoot_def, Real.sign_of_neg hy, mul_pow, h, abs_of_neg hy]
    norm_num
  · simp [cubeRoot_def]
  · rw [cubeRoot_def, Real.sign_of_pos hy, mul_pow, h, abs_of_pos hy]
    norm_num

/-- The cube root of a cube is the original number. -/
@[simp]
theorem cubeRoot_pow_three (x : ℝ) : cubeRoot (x ^ 3) = x :=
  (Odd.strictMono_pow (R := ℝ) (by decide)).injective (pow_three_cubeRoot (x ^ 3))

/-- The cube root of `y` is the unique `x` with `x ^ 3 = y`. -/
theorem cubeRoot_eq_iff {x y : ℝ} : cubeRoot y = x ↔ x ^ 3 = y := by
  constructor
  · rintro rfl
    exact pow_three_cubeRoot y
  · rintro rfl
    exact cubeRoot_pow_three x

/-- The cubing bijection `x ↦ x ^ 3` on `ℝ`, bundled as an equivalence `ℝ ≃ ℝ` whose inverse is
the real cube root `TauCeti.cubeRoot`. -/
noncomputable def cubeEquiv : ℝ ≃ ℝ where
  toFun x := x ^ 3
  invFun := cubeRoot
  left_inv := cubeRoot_pow_three
  right_inv := pow_three_cubeRoot

/-- Evaluating `cubeEquiv` at `x` returns `x ^ 3`. -/
@[simp]
theorem cubeEquiv_apply (x : ℝ) : cubeEquiv x = x ^ 3 :=
  (rfl)

/-- `cubeEquiv` maps `0` to `0`. -/
theorem cubeEquiv_zero : cubeEquiv 0 = 0 := by
  simp

/-- Evaluating `cubeEquiv.symm` at `y` returns the real cube root `cubeRoot y`. -/
@[simp]
theorem cubeEquiv_symm_apply (y : ℝ) : cubeEquiv.symm y = cubeRoot y :=
  (rfl)

/-- The cube root is strictly monotone. -/
theorem strictMono_cubeRoot : StrictMono cubeRoot := fun a b h ↦
  (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).lt_iff_lt.1 (by simpa using h)

/-- The cube root of `0` is `0`. -/
@[simp]
theorem cubeRoot_zero : cubeRoot 0 = 0 := by
  simp [cubeRoot_def]

/-- The cube root is injective. -/
theorem cubeRoot_injective : Function.Injective cubeRoot :=
  strictMono_cubeRoot.injective

/-- Cube roots are equal exactly when their arguments are. -/
@[simp]
theorem cubeRoot_inj {a b : ℝ} : cubeRoot a = cubeRoot b ↔ a = b :=
  cubeRoot_injective.eq_iff

/-- The cube root preserves `≤`. -/
@[simp]
theorem cubeRoot_le_cubeRoot {a b : ℝ} : cubeRoot a ≤ cubeRoot b ↔ a ≤ b :=
  strictMono_cubeRoot.le_iff_le

/-- The cube root preserves `<`. -/
@[simp]
theorem cubeRoot_lt_cubeRoot {a b : ℝ} : cubeRoot a < cubeRoot b ↔ a < b :=
  strictMono_cubeRoot.lt_iff_lt

/-- The cube root of `y` vanishes exactly when `y = 0`. -/
@[simp]
theorem cubeRoot_eq_zero {y : ℝ} : cubeRoot y = 0 ↔ y = 0 := by
  simpa only [cubeRoot_zero] using @cubeRoot_inj y 0

/-- The cube root of `y` is positive exactly when `y` is. -/
@[simp]
theorem cubeRoot_pos_iff {y : ℝ} : 0 < cubeRoot y ↔ 0 < y := by
  simpa only [cubeRoot_zero] using @cubeRoot_lt_cubeRoot 0 y

/-- The cube root of `y` is nonnegative exactly when `y` is. -/
@[simp]
theorem cubeRoot_nonneg_iff {y : ℝ} : 0 ≤ cubeRoot y ↔ 0 ≤ y := by
  simpa only [cubeRoot_zero] using @cubeRoot_le_cubeRoot 0 y

/-- The cube root of `y` is negative exactly when `y` is. -/
@[simp]
theorem cubeRoot_neg_iff {y : ℝ} : cubeRoot y < 0 ↔ y < 0 := by
  simpa only [cubeRoot_zero] using @cubeRoot_lt_cubeRoot y 0

/-- The cube root of `y` is nonpositive exactly when `y` is. -/
@[simp]
theorem cubeRoot_nonpos_iff {y : ℝ} : cubeRoot y ≤ 0 ↔ y ≤ 0 := by
  simpa only [cubeRoot_zero] using @cubeRoot_le_cubeRoot y 0

/-- The cube root is odd. -/
@[simp]
theorem cubeRoot_neg (y : ℝ) : cubeRoot (-y) = -cubeRoot y := by
  rw [← cubeRoot_pow_three (-cubeRoot y), Odd.neg_pow (by decide), pow_three_cubeRoot]

/-- On nonnegative inputs the cube root is the real power `y ^ (1/3)`. -/
theorem cubeRoot_eq_rpow_of_nonneg {y : ℝ} (hy : 0 ≤ y) : cubeRoot y = y ^ (1 / 3 : ℝ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · rw [cubeRoot_def, Real.sign_of_pos hy, abs_of_pos hy, mul_one]

open scoped NNReal in
/-- The cube root is `1/3`-Hölder with constant `2`: `|∛a - ∛b| ≤ 2 |a - b|^{1/3}`. -/
theorem holderWith_cubeRoot : HolderWith 2 (1 / 3) cubeRoot := by
  have hexp : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  simpa only [hexp, pow_one, ← cubeRoot_def] using
    holderWith_abs_rpow_mul_sign_pow (β := 1 / 3) (div_le_one_of_le₀ (by norm_num) (by simp)) 1

/-- The cube root is continuous. -/
@[continuity, fun_prop]
theorem continuous_cubeRoot : Continuous cubeRoot :=
  holderWith_cubeRoot.continuous (by norm_num)

/-- **The cube root is not differentiable at `0`.** -/
theorem not_differentiableAt_cubeRoot_zero : ¬ DifferentiableAt ℝ cubeRoot 0 := by
  -- Otherwise the chain rule applied to `(∛y)³ = y` would give `1 = 3 (∛0)² · ∛'(0) = 0`.
  intro h
  have hcomp : HasDerivAt (fun y ↦ cubeRoot y ^ 3)
      ((3 : ℕ) * cubeRoot 0 ^ (3 - 1) * deriv cubeRoot 0) 0 :=
    h.hasDerivAt.pow 3
  have hid : HasDerivAt (fun y ↦ cubeRoot y ^ 3) 1 0 := by
    simpa only [pow_three_cubeRoot] using hasDerivAt_id' (0 : ℝ)
  have := hcomp.unique hid
  simp at this

end TauCeti
