/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

/-!
# Operator means and the weighted geometric mean

For a real function `f`, a strictly positive element `a` and a self-adjoint element `b` of a
unital algebra carrying a continuous functional calculus, the *operator mean*

`opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a`

is the element obtained by applying `f` through the functional calculus to the congruence of `b`
by the inverse square root of `a`, and congruencing back. For positive definite matrices this is
the formula mean `A^{1/2} f(A^{-1/2} B A^{-1/2}) A^{1/2}` of Kubo and Ando. The *weighted
geometric mean* `wgm t a b` is the operator mean of the power function `x ↦ x ^ t`; at weight
`1 / 2` it is the geometric mean `TauCeti.geometricMean a b`.

The definition is phrased through Mathlib's `CFC.conjSqrt`, like `TauCeti.geometricMean`.

## Main declarations

* `TauCeti.opMean`: the operator mean of two elements for a real function `f`.
* `TauCeti.opMean_eq_sqrt_mul_mul`: the explicit square-root formula.
* `TauCeti.opMean_eq_cfc_sqrt_mul_mul`: for strictly positive `a`, the same formula with the
  square root and the inverse square root of `a` written through the real functional calculus.
* `TauCeti.opMean_nonneg`, `TauCeti.opMean_self`: positivity, and `opMean f a a = f 1 • a`.
* `TauCeti.opMean_sqrt`: the operator mean of the square root is the geometric mean.
* `TauCeti.wgm`: the weighted geometric mean `a #ₜ b`.
* `TauCeti.wgm_zero`, `TauCeti.wgm_one`, `TauCeti.wgm_self`: the endpoint weights and the
  diagonal.
* `TauCeti.wgm_half_eq_geometricMean`: at weight `1 / 2` the weighted geometric mean is
  `TauCeti.geometricMean`.

## References

* F. Kubo and T. Ando, *Means of positive linear operators*, Math. Ann. **246** (1980), 205--224.
* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, (36.9), Prop. 37.5.
-/

public section

noncomputable section

open CFC Ring

namespace TauCeti

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A]

variable {f : ℝ → ℝ} {a b : A}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul A]

/-- The operator mean `opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a` of two elements for a real
function `f`, where `f` acts through the continuous functional calculus. The intended range of the
definition is `a` strictly positive and `b` nonnegative; the value is `0` whenever `a` fails to
be nonnegative. -/
def opMean (f : ℝ → ℝ) (a b : A) : A := conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b))

theorem opMean_def (f : ℝ → ℝ) (a b : A) :
    opMean f a b = conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b)) := (rfl)

/-- Outside the intended range, the operator mean takes the junk value `0`. -/
theorem opMean_of_not_nonneg (f : ℝ → ℝ) (ha : ¬0 ≤ a) (b : A) : opMean f a b = 0 := by
  rw [opMean_def, conjSqrt_of_not_nonneg ha]

@[simp]
theorem zero_opMean (f : ℝ → ℝ) (b : A) : opMean f 0 b = 0 := by
  simp [opMean_def, conjSqrt_apply]

/-- The operator mean of a nonnegative element for a function that is nonnegative on `[0, ∞)`
is nonnegative. -/
theorem opMean_nonneg (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hb : 0 ≤ b) : 0 ≤ opMean f a b :=
  conjSqrt_nonneg _ <| cfc_nonneg fun _ hx ↦
    hf _ <| spectrum_nonneg_of_nonneg (conjSqrt_nonneg _ hb) hx

/-- The weighted geometric mean `wgm t a b = a #ₜ b = √a * (√a⁻¹ * b * √a⁻¹) ^ t * √a`, the
operator mean of the power function `x ↦ x ^ t`. The intended range of the definition is `a`
strictly positive and `b` nonnegative. -/
def wgm (t : ℝ) (a b : A) : A := opMean (fun x ↦ x ^ t) a b

theorem wgm_def (t : ℝ) (a b : A) : wgm t a b = opMean (fun x ↦ x ^ t) a b := (rfl)

@[simp]
theorem wgm_nonneg (t : ℝ) (hb : 0 ≤ b) : 0 ≤ wgm t a b :=
  opMean_nonneg (fun _ hx ↦ Real.rpow_nonneg hx t) hb

end SeparatelyContinuousMul

variable [IsSemitopologicalRing A] [T2Space A]

/-- The operator mean written out through square roots rather than through `CFC.conjSqrt`. -/
theorem opMean_eq_sqrt_mul_mul (f : ℝ → ℝ) (a b : A) :
    opMean f a b = sqrt a * cfc f ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) * sqrt a := by
  rw [opMean_def, conjSqrt_apply, conjSqrt_apply, sqrt_ringInverse]

/-- For strictly positive `a`, the operator mean is
`√a * f(a^{-1/2} * b * a^{-1/2}) * √a` with the square root `√a` and the inverse square root
`a^{-1/2}` of `a` both taken in the real functional calculus. -/
theorem opMean_eq_cfc_sqrt_mul_mul (f : ℝ → ℝ) (b : A)
    (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a b = cfc Real.sqrt a *
      cfc f (cfc (fun x ↦ (√x)⁻¹) a * b * cfc (fun x ↦ (√x)⁻¹) a) * cfc Real.sqrt a := by
  have hsqrt : sqrt a = cfc Real.sqrt a := by
    rw [sqrt_eq_real_sqrt a ha.nonneg, cfcₙ_eq_cfc]
  have hinv : cfc (fun x ↦ (√x)⁻¹) a = (cfc Real.sqrt a)⁻¹ʳ :=
    cfc_inv _ _ fun _ hx ↦ (Real.sqrt_pos.2 (ha.spectrum_pos hx)).ne'
  rw [opMean_eq_sqrt_mul_mul, hinv, hsqrt]

@[simp]
theorem one_opMean (f : ℝ → ℝ) (b : A) : opMean f 1 b = cfc f b := by
  simp [opMean_def, conjSqrt_apply]

/-- The operator mean of a strictly positive element with itself is `f 1 • a`. -/
theorem opMean_self (f : ℝ → ℝ) (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a a = f 1 • a := by
  rw [opMean_def, conjSqrt_ringInverse_self a ha, ← map_one (algebraMap ℝ A), cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, map_smul, conjSqrt_one a ha.nonneg]

/-- The operator mean of the real square root is the geometric mean, for nonnegative `b`. -/
theorem opMean_sqrt (a : A) (hb : 0 ≤ b := by cfc_tac) :
    opMean Real.sqrt a b = geometricMean a b := by
  rw [opMean_def, geometricMean_def, sqrt_eq_real_sqrt _ (conjSqrt_nonneg _ hb), cfcₙ_eq_cfc]

/-- At weight `0` the weighted geometric mean of a nonnegative `a` and a self-adjoint `b` is
`a`. -/
theorem wgm_zero (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 0 a b = a := by
  have hc := isSelfAdjoint_conjSqrt a⁻¹ʳ hb
  simp only [wgm_def, opMean_def, Real.rpow_zero, cfc_const_one ℝ _ hc, conjSqrt_one a ha]

/-- At weight `1` the weighted geometric mean of a strictly positive `a` and a self-adjoint `b`
is `b`. -/
theorem wgm_one (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 1 a b = b := by
  have hc := isSelfAdjoint_conjSqrt a⁻¹ʳ hb
  simp only [wgm_def, opMean_def, Real.rpow_one, cfc_id' ℝ _ hc,
    conjSqrt_conjSqrt_ringInverse a b ha]

/-- The weighted geometric mean of a strictly positive element with itself is that element, at
every weight. -/
theorem wgm_self (t : ℝ) (ha : IsStrictlyPositive a := by cfc_tac) : wgm t a a = a := by
  rw [wgm_def, opMean_self _ ha, Real.one_rpow, one_smul]

/-- At weight `1 / 2` the weighted geometric mean of `a` and a nonnegative `b` is the geometric
mean `TauCeti.geometricMean a b`. -/
theorem wgm_half_eq_geometricMean (a : A) (hb : 0 ≤ b := by cfc_tac) :
    wgm (1 / 2) a b = geometricMean a b := by
  have hf : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt := funext fun x ↦ (Real.sqrt_eq_rpow x).symm
  rw [wgm_def, hf, opMean_sqrt a hb]

end TauCeti
