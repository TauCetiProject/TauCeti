/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.UnitInterval

/-!
# The full rotation of a complex normed space

The **full rotation** `t ↦ e^{2πit}` of a complex normed space `E`, read as a loop of real-linear
operators (`TauCeti.rotationLoop`), is a continuous closed loop
(`TauCeti.continuous_rotationLoop`, `TauCeti.rotationLoop_zero_eq_one`). On a complex inner
product space it preserves the inner product (`TauCeti.inner_rotationLoop_apply`), so it is a loop
of linear symplectic maps for `Im ⟪·, ·⟫`; it normalizes the Maslov index of such loops.

More generally, for `k ∈ ℤ` the rotations `t ↦ e^{2πikt}` of winding number `k`, parametrized by
`t ∈ ℝ` (`TauCeti.windingRotationLoop`; the full rotation is the case `k = 1`,
`TauCeti.rotationLoop_eq_windingRotationLoop_one`), form a smooth `1`-periodic loop of invertible
operators (`TauCeti.contDiff_windingRotationLoop`, `TauCeti.periodic_windingRotationLoop`,
`TauCeti.isInvertible_windingRotationLoop`), with derivative `2πik e^{2πikt}`
(`TauCeti.hasDerivAt_windingRotationLoop`).
-/

public section

noncomputable section

open Real
open scoped InnerProductSpace unitInterval

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (E) in
/-- The **full rotation** `t ↦ e^{2πit}` of a complex normed space, as a loop of real-linear
maps. -/
def rotationLoop (t : I) : E →L[ℝ] E :=
  (Complex.exp ((2 * π * t : ℝ) * Complex.I) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- The full rotation at time `t` is multiplication by `e^{2πit}`. -/
@[simp]
theorem rotationLoop_apply (t : I) (z : E) :
    rotationLoop E t z = Complex.exp ((2 * π * t : ℝ) * Complex.I) • z :=
  (rfl)

variable (E) in
/-- The full rotation is a continuous family of operators. -/
theorem continuous_rotationLoop : Continuous (rotationLoop E) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp (by fun_prop)

variable (E) in
/-- The full rotation is a closed loop. -/
theorem rotationLoop_zero_eq_one : rotationLoop E 0 = rotationLoop E 1 := by
  ext z
  simp only [rotationLoop_apply, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

end Normed

/-! ### Rotations of winding number `k` -/

section Winding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (E) in
/-- The loop of rotations `t ↦ e^{2π i k t}` of winding number `k` of a complex normed space,
parametrized by `t ∈ ℝ`, as real-linear maps. -/
def windingRotationLoop (k : ℤ) (t : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E) (Complex.exp (t * (k * (2 * π * Complex.I))))

/-- The rotation of winding number `k` at time `t` is multiplication by `e^{2π i k t}`. -/
@[simp]
theorem windingRotationLoop_apply (k : ℤ) (t : ℝ) (z : E) :
    windingRotationLoop E k t z = Complex.exp (t * (k * (2 * π * Complex.I))) • z :=
  (rfl)

variable (E) in
/-- The rotation of winding number `k` at time `0` is the identity. -/
@[simp]
theorem windingRotationLoop_zero_right (k : ℤ) :
    windingRotationLoop E k 0 = ContinuousLinearMap.id ℝ E := by
  ext z
  simp

variable (E) in
/-- The full rotation is the rotation of winding number `1`, restricted to `[0, 1]`. -/
theorem rotationLoop_eq_windingRotationLoop_one (t : I) :
    rotationLoop E t = windingRotationLoop E 1 t := by
  ext z
  simp only [rotationLoop_apply, windingRotationLoop_apply]
  push_cast
  ring_nf

/-- The rotations are complex-linear. -/
theorem windingRotationLoop_apply_smul (k : ℤ) (t : ℝ) (a : ℂ) (z : E) :
    windingRotationLoop E k t (a • z) = a • windingRotationLoop E k t z := by
  simp only [windingRotationLoop_apply, smul_comm a]

/-- The derivative of the loop of rotations `t ↦ e^{2π i k t}` is `t ↦ 2π i k e^{2π i k t}`. -/
theorem hasDerivAt_windingRotationLoop (k : ℤ) (t : ℝ) :
    HasDerivAt (windingRotationLoop E k) ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E)
      (Complex.exp (t * (k * (2 * π * Complex.I))) * (k * (2 * π * Complex.I)))) t := by
  have hg : HasDerivAt (fun r : ℝ ↦ Complex.exp (r * (k * (2 * π * Complex.I))))
      (Complex.exp (t * (k * (2 * π * Complex.I))) * (k * (2 * π * Complex.I))) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (k * (2 * π * Complex.I))).cexp
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t hg

variable (E) in
/-- The loop of rotations of winding number `k` is smooth. -/
theorem contDiff_windingRotationLoop (k : ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (windingRotationLoop E k) :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] E →L[ℝ] E).contDiff.comp
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)

variable (E) in
/-- The loop of rotations of winding number `k` is `1`-periodic. -/
theorem periodic_windingRotationLoop (k : ℤ) : Function.Periodic (windingRotationLoop E k) 1 :=
  fun t ↦ by simp [windingRotationLoop, add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]

/-- The rotation by `e^{2π i k t}` is inverted by the rotation by `e^{-2π i k t}`. -/
theorem windingRotationLoop_comp_neg (k : ℤ) (t : ℝ) :
    (windingRotationLoop E k t).comp (windingRotationLoop E (-k) t) =
      ContinuousLinearMap.id ℝ E := by
  ext v
  simp [windingRotationLoop, smul_smul, ← Complex.exp_add]

/-- The rotation by `e^{-2π i k t}` is inverted by the rotation by `e^{2π i k t}`. -/
theorem windingRotationLoop_neg_comp (k : ℤ) (t : ℝ) :
    (windingRotationLoop E (-k) t).comp (windingRotationLoop E k t) =
      ContinuousLinearMap.id ℝ E := by
  simpa using windingRotationLoop_comp_neg (E := E) (-k) t

/-- The rotations are invertible. -/
theorem isInvertible_windingRotationLoop (k : ℤ) (t : ℝ) :
    (windingRotationLoop E k t).IsInvertible :=
  .of_inverse (windingRotationLoop_comp_neg k t) (windingRotationLoop_neg_comp k t)

end Winding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The full rotation preserves the inner product, so in particular the symplectic form
`Im ⟪·, ·⟫`. -/
theorem inner_rotationLoop_apply (t : I) (x y : E) :
    ⟪rotationLoop E t x, rotationLoop E t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [rotationLoop_apply, rotationLoop_apply, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow, one_mul]

end TauCeti
