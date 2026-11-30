/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# The geometric mean of two positive elements

For a strictly positive element `a` of a unital algebra carrying a continuous functional calculus
and a nonnegative element `b`, the *geometric mean*

`geometricMean a b = √a * √(√a⁻¹ * b * √a⁻¹) * √a`

is the unique nonnegative solution `x` of the Riccati equation `x * a⁻¹ * x = b`. For positive
definite matrices, and for positive operators on a real Hilbert space, this is the classical
geometric mean. The element `geometricMean a⁻¹ b`, characterised here as the unique nonnegative
solution of `x * a * x = b`, is the linear map transporting a centred Gaussian law of covariance
`a` to one of covariance `b`, that is, the linear Brenier map from a nondegenerate source Gaussian
to a possibly degenerate target Gaussian.

The definition is phrased through Mathlib's `CFC.conjSqrt`, so all of the identities below reduce
to associativity together with `CFC.sqrt_mul_sqrt_self` and the uniqueness of nonnegative square
roots (`CFC.sqrt_unique`).

## Main declarations

* `TauCeti.geometricMean`: the geometric mean of two elements.
* `TauCeti.geometricMean_eq_sqrt_mul_mul`: the explicit square-root formula.
* `TauCeti.geometricMean_mul_ringInverse_mul_geometricMean`: it solves `x * a⁻¹ * x = b`.
* `TauCeti.eq_geometricMean_of_mul_ringInverse_mul`: it is the only nonnegative solution.
* `TauCeti.geometricMean_eq_iff`: the resulting characterisation.
* `TauCeti.isStrictlyPositive_geometricMean_iff`: for strictly positive `a`, it is strictly
  positive exactly when `b` is.
* `TauCeti.geometricMean_comm`: the geometric mean is symmetric in its two arguments.
* `TauCeti.geometricMean_ringInverse_ringInverse`: it commutes with inversion.
* `TauCeti.geometricMean_add_geometricMean_le`: the arithmetic--geometric mean inequality.
* `TauCeti.eq_geometricMean_ringInverse_of_mul_mul`: the transport form `x * a * x = b`.
* `TauCeti.le_geometricMean_of_mul_ringInverse_mul_le` and
  `IsStrictlyPositive.isGreatest_geometricMean_setOf_mul_ringInverse_mul_le`: in a C⋆-algebra,
  the geometric mean lies above every self-adjoint `x` with `x * a⁻¹ * x ≤ b`, and it is the
  greatest nonnegative such `x`.

## References

* T. Ando, *Topics on operator inequalities*, Hokkaido University, 1978.
* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, Prop. 36.7 and
  Thm. 36.9.
* W. Pusz and S. L. Woronowicz, *Functional calculus for sesquilinear forms and the purification
  map*, Rep. Math. Phys. **8** (1975), 159--170.
-/

public section

noncomputable section

open CFC Ring

namespace TauCeti

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A]

variable {a b x : A}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul A]

/-- Conjugation by a square root preserves nonnegativity. -/
theorem conjSqrt_nonneg (c : A) (hb : 0 ≤ b := by cfc_tac) : 0 ≤ conjSqrt c b := by
  simpa using conjSqrt_monotone (c := c) hb

/-- Conjugation by a square root preserves self-adjointness. -/
theorem isSelfAdjoint_conjSqrt (c : A) (hb : IsSelfAdjoint b := by cfc_tac) :
    IsSelfAdjoint (conjSqrt c b) := by
  rw [conjSqrt_apply]
  exact hb.conjugate_self (sqrt_nonneg c).isSelfAdjoint

/-- A factor between two square-root conjugations by `c` moves inside a single conjugation by
`c`, where it is itself conjugated by `c`. -/
theorem conjSqrt_mul_mul_conjSqrt (c y w z : A) :
    conjSqrt c y * w * conjSqrt c z = conjSqrt c (y * conjSqrt c w * z) := by
  simp only [conjSqrt_apply, mul_assoc]

/-- The geometric mean `geometricMean a b = √a * √(√a⁻¹ * b * √a⁻¹) * √a` of two elements of a
unital algebra with a continuous functional calculus. The intended range of the definition is `a`
strictly positive and `b` nonnegative; the value is `0` whenever `a` fails to be nonnegative. -/
def geometricMean (a b : A) : A := conjSqrt a (sqrt (conjSqrt a⁻¹ʳ b))

theorem geometricMean_def (a b : A) :
    geometricMean a b = conjSqrt a (sqrt (conjSqrt a⁻¹ʳ b)) := (rfl)

@[simp]
theorem geometricMean_nonneg (a b : A) : 0 ≤ geometricMean a b :=
  conjSqrt_nonneg _ (sqrt_nonneg _)

/-- Outside the intended range, the geometric mean takes the junk value `0`. -/
theorem geometricMean_of_not_nonneg (ha : ¬0 ≤ a) (b : A) : geometricMean a b = 0 := by
  rw [geometricMean_def, conjSqrt_of_not_nonneg ha]

@[simp]
theorem geometricMean_zero (a : A) : geometricMean a 0 = 0 := by
  simp [geometricMean_def]

@[simp]
theorem zero_geometricMean (b : A) : geometricMean 0 b = 0 := by
  simp [geometricMean_def, conjSqrt_apply]

end SeparatelyContinuousMul

variable [IsSemitopologicalRing A] [T2Space A]

/-- The geometric mean written out through square roots rather than through `CFC.conjSqrt`. -/
theorem geometricMean_eq_sqrt_mul_mul (a b : A) :
    geometricMean a b = sqrt a * sqrt ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) * sqrt a := by
  rw [geometricMean_def, conjSqrt_apply, conjSqrt_apply, sqrt_ringInverse]

@[simp]
theorem one_geometricMean (b : A) : geometricMean 1 b = sqrt b := by
  simp [geometricMean_def, conjSqrt_apply]

@[simp]
theorem geometricMean_one (ha : IsStrictlyPositive a := by cfc_tac) :
    geometricMean a 1 = sqrt a := by
  rw [geometricMean_def, conjSqrt_one _ ha.ringInverse.nonneg, sqrt_ringInverse, conjSqrt_apply,
    inverse_mul_cancel_right _ _ (ha.isUnit_cfcSqrt a)]

@[simp]
theorem geometricMean_self (ha : IsStrictlyPositive a := by cfc_tac) :
    geometricMean a a = a := by
  rw [geometricMean_def, conjSqrt_ringInverse_self a ha, sqrt_one, conjSqrt_one a ha.nonneg]

/-- The geometric mean of `a` and `b` solves the Riccati equation `x * a⁻¹ * x = b`. -/
theorem geometricMean_mul_ringInverse_mul_geometricMean (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) : geometricMean a b * a⁻¹ʳ * geometricMean a b = b := by
  have h1 : conjSqrt a a⁻¹ʳ = 1 := by
    simpa [inverse_inverse ha.isUnit] using conjSqrt_ringInverse_self a⁻¹ʳ ha.ringInverse
  rw [geometricMean_def, conjSqrt_mul_mul_conjSqrt, h1, mul_one,
    sqrt_mul_sqrt_self _ (conjSqrt_nonneg _ hb), conjSqrt_conjSqrt_ringInverse a b ha]

/-- The Riccati equation `x * a⁻¹ * x = b` has at most one nonnegative solution. -/
theorem eq_geometricMean_of_mul_ringInverse_mul (h : x * a⁻¹ʳ * x = b)
    (ha : IsStrictlyPositive a := by cfc_tac) (hx : 0 ≤ x := by cfc_tac) :
    x = geometricMean a b := by
  have hy : conjSqrt a⁻¹ʳ x * conjSqrt a⁻¹ʳ x = conjSqrt a⁻¹ʳ b := by
    have hmul := conjSqrt_mul_mul_conjSqrt a⁻¹ʳ x 1 x
    rwa [mul_one, conjSqrt_one _ ha.ringInverse.nonneg, h] at hmul
  rw [geometricMean_def, sqrt_unique hy (conjSqrt_nonneg _ hx),
    conjSqrt_conjSqrt_ringInverse a x ha]

/-- The geometric mean of `a` and `b` is characterised as the nonnegative solution of the Riccati
equation `x * a⁻¹ * x = b`. -/
theorem geometricMean_eq_iff (ha : IsStrictlyPositive a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac)
    (hx : 0 ≤ x := by cfc_tac) : geometricMean a b = x ↔ x * a⁻¹ʳ * x = b :=
  ⟨fun h => h ▸ geometricMean_mul_ringInverse_mul_geometricMean ha hb,
    fun h => (eq_geometricMean_of_mul_ringInverse_mul h ha hx).symm⟩

@[simp]
theorem geometricMean_ringInverse_self (ha : IsStrictlyPositive a := by cfc_tac) :
    geometricMean a a⁻¹ʳ = 1 :=
  (eq_geometricMean_of_mul_ringInverse_mul (by rw [one_mul, mul_one]) ha zero_le_one).symm

/-- For strictly positive `a`, the geometric mean of `a` and `b` is strictly positive exactly when
`b` is. -/
@[simp, grind =]
theorem isStrictlyPositive_geometricMean_iff (ha : IsStrictlyPositive a := by cfc_tac) :
    IsStrictlyPositive (geometricMean a b) ↔ IsStrictlyPositive b := by
  rw [geometricMean_def, isStrictlyPositive_conjSqrt_iff a _ ha,
    ← isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse]
  exact ⟨fun h => isUnit_sqrt_iff_isStrictlyPositive.mp h.isUnit, fun h => h.sqrt⟩

/-- The inverse of the geometric mean conjugates `a` onto `b⁻¹`. -/
private theorem conjugate_geometricMean_ringInverse (ha : IsStrictlyPositive a)
    (hb : IsStrictlyPositive b) :
    (geometricMean a b)⁻¹ʳ * a * (geometricMean a b)⁻¹ʳ = b⁻¹ʳ := by
  have hu := ((isStrictlyPositive_geometricMean_iff ha).mpr hb).isUnit
  conv_rhs => rw [← geometricMean_mul_ringInverse_mul_geometricMean ha hb.nonneg]
  rw [Ring.inverse_mul (.inr hu), Ring.inverse_mul (.inl hu), inverse_inverse ha.isUnit, mul_assoc]

/-- The geometric mean is symmetric in its two arguments. -/
theorem geometricMean_comm (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : geometricMean a b = geometricMean b a := by
  have hu := ((isStrictlyPositive_geometricMean_iff ha).mpr hb).isUnit
  refine eq_geometricMean_of_mul_ringInverse_mul ?_ hb (geometricMean_nonneg a b)
  rw [← conjugate_geometricMean_ringInverse ha hb]
  simp [mul_assoc, inverse_mul_cancel _ hu, mul_inverse_cancel_left _ _ hu]

/-- The geometric mean commutes with inversion. -/
theorem geometricMean_ringInverse_ringInverse (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) :
    geometricMean a⁻¹ʳ b⁻¹ʳ = (geometricMean a b)⁻¹ʳ := by
  refine (eq_geometricMean_of_mul_ringInverse_mul ?_ ha.ringInverse
    ((isStrictlyPositive_geometricMean_iff ha).mpr hb).ringInverse.nonneg).symm
  rw [inverse_inverse ha.isUnit]
  exact conjugate_geometricMean_ringInverse ha hb

/-- The **arithmetic--geometric mean inequality** for positive elements:
`geometricMean a b + geometricMean a b ≤ a + b`. -/
theorem geometricMean_add_geometricMean_le (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : 0 ≤ b := by cfc_tac) : geometricMean a b + geometricMean a b ≤ a + b := by
  set c := conjSqrt a⁻¹ʳ b with hc
  have hkey : sqrt c + sqrt c ≤ 1 + c := by
    have h := ((IsSelfAdjoint.one A).sub (sqrt_nonneg c).isSelfAdjoint).mul_self_nonneg
    have hexp : (1 - sqrt c) * (1 - sqrt c) = 1 + c - (sqrt c + sqrt c) := by
      rw [sub_mul, mul_sub, mul_sub, sqrt_mul_sqrt_self c (conjSqrt_nonneg _ hb)]
      noncomm_ring
    exact sub_nonneg.mp (hexp ▸ h)
  calc geometricMean a b + geometricMean a b = conjSqrt a (sqrt c + sqrt c) := by
        rw [geometricMean_def, map_add]
    _ ≤ conjSqrt a (1 + c) := by gcongr
    _ = a + b := by rw [map_add, conjSqrt_one a ha.nonneg, hc, conjSqrt_conjSqrt_ringInverse a b ha]

/-- The **transport identity**: `geometricMean a⁻¹ b` solves `x * a * x = b`. Read through the
covariances of two centred Gaussian laws, this is the linear Brenier map from the first to the
second. -/
theorem geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    geometricMean a⁻¹ʳ b * a * geometricMean a⁻¹ʳ b = b := by
  have h := geometricMean_mul_ringInverse_mul_geometricMean ha.ringInverse hb
  rwa [inverse_inverse ha.isUnit] at h

/-- The equation `x * a * x = b` has at most one nonnegative solution. -/
theorem eq_geometricMean_ringInverse_of_mul_mul (h : x * a * x = b)
    (ha : IsStrictlyPositive a := by cfc_tac) (hx : 0 ≤ x := by cfc_tac) :
    x = geometricMean a⁻¹ʳ b := by
  refine eq_geometricMean_of_mul_ringInverse_mul ?_ ha.ringInverse hx
  rwa [inverse_inverse ha.isUnit]

end TauCeti

/-! ### Maximality in a C⋆-algebra -/

namespace TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b x : A}

/-- **Maximality of the geometric mean.** In a C⋆-algebra, every self-adjoint `x` with
`x * a⁻¹ * x ≤ b` lies below the geometric mean of `a` and `b`, for strictly positive `a`. -/
theorem le_geometricMean_of_mul_ringInverse_mul_le (h : x * a⁻¹ʳ * x ≤ b)
    (ha : IsStrictlyPositive a := by cfc_tac) (hx : IsSelfAdjoint x := by cfc_tac) :
    x ≤ geometricMean a b := by
  -- Conjugating by `√a⁻¹` turns the hypothesis into `y * y ≤ √a⁻¹ * b * √a⁻¹`; then
  -- `y ≤ |y| = √(y * y)`, and the square root is operator monotone.
  set y := conjSqrt a⁻¹ʳ x
  have hys : IsSelfAdjoint y := by
    simpa only [y, conjSqrt_apply] using
      hx.conjugate_self (sqrt_nonneg a⁻¹ʳ).isSelfAdjoint
  have hy : y * y ≤ conjSqrt a⁻¹ʳ b := by
    have hmul := conjSqrt_mul_mul_conjSqrt a⁻¹ʳ x 1 x
    rw [mul_one, conjSqrt_one _ ha.ringInverse.nonneg] at hmul
    exact hmul ▸ conjSqrt_le_conjSqrt h
  have hyabs : y ≤ sqrt (y * y) := by
    have habs := CFC.abs_sub_self y hys
    rw [CFC.abs, hys.star_eq] at habs
    exact sub_nonneg.mp (habs ▸ smul_nonneg zero_le_two (CFC.negPart_nonneg y))
  calc x = conjSqrt a y := (conjSqrt_conjSqrt_ringInverse a x ha).symm
    _ ≤ geometricMean a b := conjSqrt_le_conjSqrt (hyabs.trans (sqrt_le_sqrt _ _ hy))

end TauCeti

namespace IsStrictlyPositive

open TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A}

/-- **The geometric mean as a greatest element.** In a C⋆-algebra, for strictly positive `a` and
nonnegative `b`, the geometric mean of `a` and `b` is the greatest nonnegative `x` with
`x * a⁻¹ * x ≤ b`. -/
theorem isGreatest_geometricMean_setOf_mul_ringInverse_mul_le
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    IsGreatest {x | 0 ≤ x ∧ x * a⁻¹ʳ * x ≤ b} (geometricMean a b) :=
  ⟨⟨geometricMean_nonneg a b, (geometricMean_mul_ringInverse_mul_geometricMean ha hb).le⟩,
    fun _ hx => le_geometricMean_of_mul_ringInverse_mul_le hx.2 ha hx.1.isSelfAdjoint⟩

end IsStrictlyPositive
