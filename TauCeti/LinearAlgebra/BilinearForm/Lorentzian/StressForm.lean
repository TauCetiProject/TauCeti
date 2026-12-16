/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone

/-!
# The energy–momentum tensor of a wave at a point

Let `b` be a real bilinear form on `V`, the value of a Lorentzian metric `g` at a point. For a
real wave `u` with gradient `w = grad u` and mass term `s = m u` at that point, the
*energy–momentum tensor* (or stress–energy tensor) of the Klein–Gordon field is the symmetric
bilinear form
`T(X, Y) = b(w, X) b(w, Y) − ½ b(X, Y) (b(w, w) + s²)`
(`LinearMap.BilinForm.stressForm`). With `X = ∂ₜ` on Minkowski space it is the energy density
`½(u_t² + |∇ₓu|² + m²u²)` (`TauCeti.stressForm_minkowskiForm_one_zero`).

For a Lorentzian form, `T` satisfies the **dominant energy condition**: `T(X, Y) ≥ 0` for causal
`X`, `Y` in the closure of one time cone
(`LinearMap.BilinForm.IsLorentzian.stressForm_nonneg`). In a timelike direction `X` the energy
density `T(X, X)` vanishes only when `w = 0` and `s = 0`
(`LinearMap.BilinForm.IsLorentzian.stressForm_self_eq_zero_iff`). For `b(X, X) = −1` it is
`½(h_X(w, w) + s²)` with `h_X = b + 2 X^♭ ⊗ X^♭`
(`LinearMap.BilinForm.stressForm_self_of_eq_neg_one`), and `h_X` is positive definite
(`LinearMap.BilinForm.IsLorentzian.posDef_add_two_smul_linMulLin`). These are the pointwise
inputs of the energy estimates for wave equations: integrated over a spacelike hypersurface, the
dominant energy condition makes the energy flux nonnegative, and positivity of the energy density
makes the energy control the wave.

The proof of the dominant energy condition uses the reverse Cauchy–Schwarz inequality
`b(V, V) b(Z, Z) ≤ b(V, Z)²` for `V = X + Y` and
`Z = b(w, Y) X + b(w, X) Y − b(X, Y) w`, which satisfies `b(Z, X) = b(w, Y) b(X, X)` and
`b(Z, Y) = b(w, X) b(Y, Y)`. When `b(X, Y) = 0`, the vectors `X`, `Y` are proportional null
vectors.

## Main definitions

* `LinearMap.BilinForm.stressForm`: the energy–momentum tensor
  `T(X, Y) = b(w, X) b(w, Y) − ½ b(X, Y) (b(w, w) + s²)`.

## Main results

* `LinearMap.BilinForm.IsLorentzian.stressForm_nonneg`: the dominant energy condition.
* `LinearMap.BilinForm.stressForm_self_of_eq_neg_one`: the energy density in a unit timelike
  direction.
* `LinearMap.BilinForm.IsLorentzian.apply_mul_apply_lt_two_mul_sq` and
  `LinearMap.BilinForm.IsLorentzian.posDef_add_two_smul_linMulLin`: for timelike `X` and `w ≠ 0`,
  `b(X, X) b(w, w) < 2 b(X, w)²`, so `b + 2 X^♭ ⊗ X^♭` is positive definite when `b(X, X) = −1`.
* `LinearMap.BilinForm.IsLorentzian.stressForm_self_eq_zero_iff`: the energy density in a
  timelike direction vanishes only for `w = 0` and `s = 0`.

## References

* S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge
  University Press, 1973, §4.3 (the dominant energy condition).
* D. Christodoulou, *The Action Principle and Partial Differential Equations*, Annals of
  Mathematics Studies 146, Princeton University Press, 2000.
* S. Alinhac, *Geometric Analysis of Hyperbolic Differential Equations: An Introduction*, London
  Mathematical Society Lecture Note Series 374, Cambridge University Press, 2010.
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V} {e w X Y : V}

/-- The **energy–momentum tensor** of a real wave at a point,
`T(X, Y) = b(w, X) b(w, Y) − ½ b(X, Y) (b(w, w) + s²)`, where `b` is the metric at the point,
`w = grad u` the gradient of the wave and `s = m u` its mass term. -/
noncomputable def stressForm (b : LinearMap.BilinForm ℝ V) (w : V) (s : ℝ) :
    LinearMap.BilinForm ℝ V :=
  linMulLin (b w) (b w) - ((1 / 2) * (b w w + s ^ 2)) • b

@[simp]
theorem stressForm_apply (b : LinearMap.BilinForm ℝ V) (w : V) (s : ℝ) (X Y : V) :
    b.stressForm w s X Y = b w X * b w Y - (1 / 2) * b X Y * (b w w + s ^ 2) := by
  simp only [stressForm, LinearMap.sub_apply, LinearMap.smul_apply, linMulLin_apply, smul_eq_mul]
  ring

/-- The energy–momentum tensor of a symmetric form is symmetric. -/
theorem IsSymm.isSymm_stressForm (hb : b.IsSymm) (w : V) (s : ℝ) : (b.stressForm w s).IsSymm :=
  ⟨fun X Y ↦ by simp only [stressForm_apply, hb.eq X Y]; ring⟩

/-- **The energy density in a unit timelike direction.** For `b(X, X) = −1`,
`T(X, X) = ½(b(w, w) + 2 b(w, X)² + s²)`, that is, `½(h_X(w, w) + s²)` with
`h_X = b + 2 X^♭ ⊗ X^♭`. -/
theorem stressForm_self_of_eq_neg_one (b : LinearMap.BilinForm ℝ V) (hX : b X X = -1) (w : V)
    (s : ℝ) : b.stressForm w s X X = (1 / 2) * (b w w + 2 * b w X ^ 2 + s ^ 2) := by
  rw [stressForm_apply, hX]
  ring

namespace IsLorentzian

/-- The quadratic part of the dominant energy condition when `b(X, Y) < 0`: with
`V = X + Y` and `Z = b(w, Y) X + b(w, X) Y − b(X, Y) w`, the reverse Cauchy–Schwarz inequality
`b(V, V) b(Z, Z) ≤ b(V, Z)²` gives `b(X, Y) b(V, V) T ≥ 0` for the `s = 0` part `T` of the
energy–momentum tensor. -/
private theorem mul_sub_mul_apply_self_nonneg (hb : b.IsLorentzian) (hXX : b X X ≤ 0)
    (hYY : b Y Y ≤ 0) (hXY : b X Y < 0) (w : V) :
    0 ≤ b w X * b w Y - (1 / 2) * b X Y * b w w := by
  have hD : b (X + Y) (X + Y) < 0 := by
    rw [hb.isSymm.apply_add_self]
    linarith
  have h := hb.apply_mul_apply_le_sq hD.le (b w Y • X + b w X • Y - b X Y • w)
  rw [hb.isSymm.apply_add_self] at h hD
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul,
    hb.isSymm.eq Y X, hb.isSymm.eq X w, hb.isSymm.eq Y w] at h
  -- `h` rearranges to `-2 b(X, Y) b(V, V) T ≤ -b(X, X) b(Y, Y) (a - c)² - 2 b(X, Y) (c² b(X, X)
  -- + a² b(Y, Y))` with `a = b(w, X)`, `c = b(w, Y)`, whose right side is nonpositive.
  have h₁ : 0 ≤ b X X * b Y Y * (b w X - b w Y) ^ 2 :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hXX hYY) (sq_nonneg _)
  have h₂ : 0 ≤ b X Y * (b w Y ^ 2 * b X X + b w X ^ 2 * b Y Y) :=
    mul_nonneg_of_nonpos_of_nonpos hXY.le (by nlinarith [sq_nonneg (b w X), sq_nonneg (b w Y)])
  have h₃ : 0 ≤ b X Y * (b X X + b Y Y + 2 * b X Y) *
      (b w X * b w Y - (1 / 2) * b X Y * b w w) := by
    nlinarith
  exact nonneg_of_mul_nonneg_right h₃ (mul_pos_of_neg_of_neg hXY hD)

/-- **The dominant energy condition.** For a Lorentzian form, the energy–momentum tensor
satisfies `T(X, Y) ≥ 0` for causal `X`, `Y` in the closure of the time cone of a timelike `e`. -/
theorem stressForm_nonneg (hb : b.IsLorentzian) (he : b.IsTimelike e) (hX : b.IsCausal X)
    (hY : b.IsCausal Y) (hXe : b e X < 0) (hYe : b e Y < 0) (w : V) (s : ℝ) :
    0 ≤ b.stressForm w s X Y := by
  have hXX := (isCausal_iff.mp hX).1
  have hYY := (isCausal_iff.mp hY).1
  have hXY := hb.apply_nonpos_of_apply_neg_of_apply_neg he hXX hYY hXe hYe
  have hs : 0 ≤ -(1 / 2) * b X Y * s ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg s)
  suffices h : 0 ≤ b w X * b w Y - (1 / 2) * b X Y * b w w by
    rw [stressForm_apply]
    linarith
  rcases hXY.lt_or_eq with hXY | hXY
  · exact hb.mul_sub_mul_apply_self_nonneg hXX hYY hXY w
  · -- Orthogonal causal vectors of one closed time cone are positive multiples of a null vector.
    obtain ⟨-, -, hYX⟩ :=
      (hb.apply_eq_zero_iff_of_apply_neg_of_apply_neg he hXX hYY hXe hYe).mp hXY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hYX
    rw [hXY]
    simp only [map_smul, smul_eq_mul] at hYe ⊢
    have hc : 0 < c := pos_of_mul_neg_left hYe hXe.le
    nlinarith [sq_nonneg (b w X)]

/-- **The energy density dominates the gradient.** For a Lorentzian form, a timelike `X` and
`w ≠ 0`, `b(X, X) b(w, w) < 2 b(X, w)²`: the form `b − (2 / b(X, X)) X^♭ ⊗ X^♭` is positive
definite. -/
theorem apply_mul_apply_lt_two_mul_sq (hb : b.IsLorentzian) (hX : b.IsTimelike X) (hw : w ≠ 0) :
    b X X * b w w < 2 * b X w ^ 2 := by
  rw [isTimelike_iff] at hX
  rcases eq_or_ne (b X w) 0 with h | h
  · rw [h]
    nlinarith [hb.apply_self_pos_of_apply_eq_zero hX h hw]
  · nlinarith [hb.apply_mul_apply_le_sq hX.le w, sq_pos_of_ne_zero h]

/-- **The metric `h_X` is Riemannian.** For a Lorentzian form and `b(X, X) = −1`, the form
`h_X = b + 2 X^♭ ⊗ X^♭` is positive definite. -/
theorem posDef_add_two_smul_linMulLin (hb : b.IsLorentzian) (hX : b X X = -1) :
    (b + (2 : ℝ) • linMulLin (b X) (b X)).toQuadraticMap.PosDef := by
  intro w hw
  have h := hb.apply_mul_apply_lt_two_mul_sq (isTimelike_iff.mpr (by linarith)) hw
  simp only [BilinMap.toQuadraticMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    linMulLin_apply, smul_eq_mul]
  rw [hX] at h
  nlinarith

/-- **The energy density in a timelike direction.** For a Lorentzian form and a timelike `X`,
`T(X, X) = 0` exactly when `w = 0` and `s = 0`. -/
theorem stressForm_self_eq_zero_iff (hb : b.IsLorentzian) (hX : b.IsTimelike X) (w : V)
    (s : ℝ) : b.stressForm w s X X = 0 ↔ w = 0 ∧ s = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hs⟩ ↦ by simp [hw, hs]⟩
  have hXX := isTimelike_iff.mp hX
  rw [stressForm_apply, hb.isSymm.eq w X] at h
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [map_zero, mul_zero, zero_add, zero_sub, neg_eq_zero, mul_eq_zero,
      pow_eq_zero_iff two_ne_zero] at h
    exact ⟨rfl, h.resolve_left (by norm_num [hXX.ne])⟩
  · have hs : 0 ≤ -(1 / 2) * b X X * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
    nlinarith [hb.apply_mul_apply_lt_two_mul_sq hX hw]

end IsLorentzian

end LinearMap.BilinForm

namespace TauCeti

open LinearMap.BilinForm

/-- **The energy density on Minkowski space.** For the Minkowski form and the unit time vector
`∂ₜ = (1, 0)`, `T(∂ₜ, ∂ₜ) = ½(w.1² + ‖w.2‖² + s²)`; for `w = grad u = (-∂ₜu, ∇ₓu)` and `s = m u`
this is the energy density `½(u_t² + |∇ₓu|² + m²u²)` of the Klein–Gordon field. -/
theorem stressForm_minkowskiForm_one_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : ℝ × E) (s : ℝ) :
    (minkowskiForm E).stressForm w s (1, 0) (1, 0) = (1 / 2) * (w.1 ^ 2 + ‖w.2‖ ^ 2 + s ^ 2) := by
  rw [stressForm_self_of_eq_neg_one _ (by simp), minkowskiForm_apply_self]
  simp only [minkowskiForm_apply, mul_one, inner_zero_right, add_zero]
  ring

end TauCeti
