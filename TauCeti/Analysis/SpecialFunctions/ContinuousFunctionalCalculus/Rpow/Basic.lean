/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Real powers in the continuous functional calculus

For nonnegative real exponents, `a ^ (x + y) = a ^ x * a ^ y` without any invertibility
assumption (`CFC.rpow_add_of_nonneg`). For `k : ℕ` and `k ≤ s`,
the power `a ^ s` factors as `a ^ k * a ^ (s - k)`
(`CFC.rpow_eq_pow_mul_rpow_sub`), including at noninvertible elements.

For a nonnegative element `a` of an algebra with a continuous functional calculus and a real
number `c ≥ 0`, the real powers of `c • a` split as `(c • a) ^ y = c ^ y • a ^ y`
(`CFC.smul_rpow`), the operator version of `Real.mul_rpow`. It is what makes real powers of
positively homogeneous families of operators again positively homogeneous.

For `c p : ℝ≥0`, `CFC.smul_nnrpow` gives `(c • a) ^ p = c ^ (p : ℝ) • a ^ p`
even in a nonunital algebra.

In particular the image `algebraMap ℝ≥0 A r = (r : ℝ) • 1` of a nonnegative real
(`TauCeti.algebraMap_nnreal_eq_smul_one`) has the scalar powers
`(algebraMap ℝ≥0 A r) ^ y = (r : ℝ) ^ y • 1` (`CFC.rpow_algebraMap_eq_smul_one`).

For nonnegative `a`, `CFC.rpow_rpow_inv_of_exponent_pos` inverts a positive power even when
`a` is not invertible.
-/

public section

open scoped NNReal

namespace TauCeti

/-- The image of a nonnegative real `r` in a real algebra is the real multiple `(r : ℝ) • 1` of
the unit. -/
theorem algebraMap_nnreal_eq_smul_one {A : Type*} [Semiring A] [Algebra ℝ A] (r : ℝ≥0) :
    algebraMap ℝ≥0 A r = (r : ℝ) • (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one, NNReal.smul_def]

end TauCeti

namespace CFC

variable {B : Type*} [PartialOrder B] [NonUnitalRing B] [TopologicalSpace B] [StarRing B]
  [Module ℝ B] [SMulCommClass ℝ B B] [IsScalarTower ℝ B B] [StarOrderedRing B]
  [NonUnitalContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [IsSemitopologicalRing B] [T2Space B]

/-- Taking the `p`-th power of a nonnegative multiple raises the scalar to the `p`-th power. -/
theorem smul_nnrpow {p : ℝ≥0} (c : ℝ≥0) {x : B} (hx : 0 ≤ x) :
    (c • x) ^ p = (c ^ (p : ℝ)) • x ^ p := by
  rcases eq_zero_or_pos p with rfl | hp
  · simp
  have h0 : NNReal.nnrpow 0 p = 0 := NNReal.zero_rpow (by positivity : (p : ℝ) ≠ 0)
  rw [CFC.nnrpow_def, CFC.nnrpow_def,
    ← cfcₙ_comp_const_mul _ _ _ (NNReal.continuous_nnrpow_const p).continuousOn h0 hx,
    ← cfcₙ_const_mul _ _ _ (NNReal.continuous_nnrpow_const p).continuousOn h0]
  exact cfcₙ_congr fun t _ ↦ NNReal.mul_rpow

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- Real powers with nonnegative exponents satisfy the addition law even at nonunits.
If `a` is not nonnegative, all three powers are zero by definition. -/
theorem rpow_add_of_nonneg (a : A) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  by_cases ha : 0 ≤ a
  · rw [rpow_def, rpow_def, rpow_def, ← cfc_mul _ _ a]
    exact cfc_congr fun z _ ↦ NNReal.rpow_add_of_nonneg z hx hy
  · simp [rpow_def, cfc_apply_of_not_predicate _ ha]

/-- Factor an integer power out of a real power with at least that exponent.
If `a` is not nonnegative, both real powers are zero by definition. -/
theorem rpow_eq_pow_mul_rpow_sub (a : A) {s : ℝ} {k : ℕ} (hks : k ≤ s) :
    a ^ s = a ^ k * a ^ (s - k) := by
  by_cases ha : 0 ≤ a
  · rw [← rpow_natCast a k ha, ← rpow_add_of_nonneg a k.cast_nonneg (sub_nonneg.mpr hks),
      add_sub_cancel]
  · simp [rpow_def, cfc_apply_of_not_predicate _ ha]

/-- Real powers of a nonnegative multiple of a nonnegative element:
`(c • a) ^ y = c ^ y • a ^ y` for `0 ≤ c`. -/
theorem smul_rpow [IsSemitopologicalRing A] [T2Space A] {c : ℝ} (hc : 0 ≤ c) (a : A) (y : ℝ)
    (ha : 0 ≤ a := by cfc_tac) : (c • a) ^ y = c ^ y • a ^ y := by
  lift c to ℝ≥0 using hc
  rcases eq_or_ne c 0 with rfl | hc
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [rpow_zero a ha, rpow_zero (0 : A)]
    · simpa [Real.zero_rpow hy] using zero_rpow (A := A) hy
  -- For `c ≠ 0`, scaling by `c` is a homeomorphism of `ℝ≥0` that the power `f` turns into a
  -- nonzero multiple, so `f` is continuous on the spectrum of `c • a` exactly when it is on that
  -- of `a`. Otherwise both sides are junk values of the functional calculus.
  set f : ℝ≥0 → ℝ≥0 := fun x ↦ x ^ y
  have hf : f ∘ (c • ·) = fun x ↦ c ^ y • f x := funext fun x ↦ by simp [f, NNReal.mul_rpow]
  have hcont : ContinuousOn f ((c • ·) '' spectrum ℝ≥0 a) ↔ ContinuousOn f (spectrum ℝ≥0 a) := by
    exact ((Homeomorph.smulOfNeZero c hc).isInducing.continuousOn_image_iff (g := f)).trans <|
      (congrArg (ContinuousOn · _) hf).to_iff.trans
      (continuousOn_const_smul_iff₀ (NNReal.rpow_pos (pos_iff_ne_zero.2 hc)).ne')
  have hspec : spectrum ℝ≥0 (c • a) = (c • ·) '' spectrum ℝ≥0 a := by
    rw [← cfc_smul_id (R := ℝ≥0) c a, cfc_map_spectrum _ a]
  rw [← NNReal.smul_def, ← NNReal.coe_rpow, ← NNReal.smul_def, rpow_def, rpow_def]
  by_cases h : ContinuousOn f (spectrum ℝ≥0 a)
  · rw [← cfc_comp_smul c f a (hcont.2 h), ← cfc_smul (c ^ y) f a h]
    exact cfc_congr fun x _ ↦ congrFun hf x
  · rw [cfc_apply_of_not_continuousOn _ (hspec ▸ mt hcont.1 h),
      cfc_apply_of_not_continuousOn _ h, smul_zero]

/-- Real powers of the image of a nonnegative real `r` are the scalars
`(algebraMap ℝ≥0 A r) ^ y = (r : ℝ) ^ y • 1`. -/
theorem rpow_algebraMap_eq_smul_one (r : ℝ≥0) (y : ℝ) :
    algebraMap ℝ≥0 A r ^ y = ((r : ℝ) ^ y) • (1 : A) := by
  rw [rpow_algebraMap, TauCeti.algebraMap_nnreal_eq_smul_one, NNReal.coe_rpow]

/-- Real powers of an element that is not nonnegative have the junk value `0`. -/
theorem rpow_of_not_nonneg {a : A} (y : ℝ) (ha : ¬0 ≤ a) : a ^ y = 0 := by
  rw [rpow_def, cfc_apply_of_not_predicate a ha]

/-- For nonnegative `a` and `0 < x`, the power `x⁻¹` inverts the power `x`. Mathlib's
`CFC.rpow_rpow_inv` allows negative `x` for strictly positive `a`. -/
theorem rpow_rpow_inv_of_exponent_pos [IsSemitopologicalRing A] [T2Space A] {a : A} {x : ℝ}
    (hx : 0 < x) (ha : 0 ≤ a := by cfc_tac) : (a ^ x) ^ x⁻¹ = a := by
  rw [rpow_rpow_of_exponent_nonneg a x x⁻¹ hx.le (by positivity) ha, mul_inv_cancel₀ hx.ne',
    rpow_one a ha]

end CFC
