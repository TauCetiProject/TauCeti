/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Splitting quadratic algebras

A quadratic algebra whose defining polynomial has roots `r` and `s` with unit difference
is isomorphic to `R × R`. The two coordinates evaluate its generator at those roots.
The construction reuses Mathlib's change of generator and the elementary splitting of
`QuadraticAlgebra R 0 1`, whose generator is idempotent.

When `2` is invertible and `a` is the square of a unit `u`, the roots of
`QuadraticAlgebra R a 0` are `u` and `-u`. Its inverse splitting uses the half-sum and
rescaled half-difference. None of these maps requires a field hypothesis on `R`. Under these
splittings the norm becomes the product of the two coordinates; under the unit-square splitting
the trace becomes their sum, and the quadratic involution exchanges them.
-/

public section

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The quadratic algebra with an idempotent generator is the product algebra. -/
def algEquivProdOfIdempotent : QuadraticAlgebra R 0 1 ≃ₐ[R] R × R where
  toFun z := (z.re + z.im, z.re)
  invFun z := ⟨z.2, z.1 - z.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext <;> simp
    ring
  map_add' z w := by
    ext <;> simp
    ring
  map_smul' r z := by ext <;> simp [mul_add]

/-- Evaluation of the idempotent-generator algebra at the roots `1` and `0`. -/
@[simp]
theorem algEquivProdOfIdempotent_apply (z : QuadraticAlgebra R 0 1) :
    algEquivProdOfIdempotent z = (z.re + z.im, z.re) := by
  simp [algEquivProdOfIdempotent]

/-- The inverse idempotent splitting recovers the constant and generator coefficients. -/
@[simp]
theorem algEquivProdOfIdempotent_symm_apply (z : R × R) :
    (algEquivProdOfIdempotent (R := R)).symm z = ⟨z.2, z.1 - z.2⟩ := by
  simp [algEquivProdOfIdempotent]

/-- A quadratic algebra splits by evaluation at two roots whose difference is a unit. -/
noncomputable def algEquivProdOfRoots {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) :
    QuadraticAlgebra R a b ≃ₐ[R] R × R :=
  (changeGeneratorEquiv 0 1 h.unit s
    (by rw [h.unit_spec, ha]; ring) (by rw [h.unit_spec, hb]; ring)).trans
    algEquivProdOfIdempotent

/-- Splitting evaluates each element at the two roots. -/
@[simp]
theorem algEquivProdOfRoots_apply {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) (z : QuadraticAlgebra R a b) :
    algEquivProdOfRoots r s h ha hb z = (z.re + r * z.im, z.re + s * z.im) := by
  ext <;> simp [algEquivProdOfRoots] <;> ring

/-- The inverse splitting divides the coordinate difference and interpolation numerator by
the unit root difference. -/
@[simp]
theorem algEquivProdOfRoots_symm_apply {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) (z : R × R) :
    (algEquivProdOfRoots r s h ha hb).symm z =
      ⟨(r * z.2 - s * z.1) * (h.unit⁻¹ : Rˣ), (z.1 - z.2) * (h.unit⁻¹ : Rˣ)⟩ := by
  rw [AlgEquiv.symm_apply_eq, algEquivProdOfRoots_apply]
  ext
  · linear_combination -z.1 * h.mul_val_inv
  · linear_combination -z.2 * h.mul_val_inv

/-- In the splitting by two roots, the norm is the product of the two coordinates. -/
theorem norm_eq_fst_mul_snd_algEquivProdOfRoots {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) (z : QuadraticAlgebra R a b) :
    norm z = (algEquivProdOfRoots r s h ha hb z).1 * (algEquivProdOfRoots r s h ha hb z).2 := by
  rw [algEquivProdOfRoots_apply, norm_def]
  linear_combination (-z.im * z.im) * ha + (z.re * z.im) * hb

/-- With `2` invertible, `QuadraticAlgebra R a 0` with `a = u²` for a unit `u` splits by
sending its square-root generator to `(u, -u)`. -/
noncomputable def algEquivProdOfSq [Invertible (2 : R)] {a : R}
    (u : Rˣ) (ha : a = (u : R) ^ 2) : QuadraticAlgebra R a 0 ≃ₐ[R] R × R :=
  algEquivProdOfRoots (u : R) (-(u : R))
    (by convert (isUnit_of_invertible (2 : R)).mul u.isUnit using 1; ring)
    (by rw [ha]; ring) (by simp)

/-- The unit-square specialization evaluates at the two opposite square roots. -/
@[simp]
theorem algEquivProdOfSq_apply [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    algEquivProdOfSq u ha z = (z.re + (u : R) * z.im, z.re - (u : R) * z.im) := by
  simp [algEquivProdOfSq, sub_eq_add_neg]

/-- The inverse splitting map recovers the half-sum and rescaled half-difference. -/
@[simp]
theorem algEquivProdOfSq_symm_apply [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : R × R) :
    (algEquivProdOfSq u ha).symm z =
      ⟨⅟(2 : R) * (z.1 + z.2), (u⁻¹ : Rˣ) * ⅟(2 : R) * (z.1 - z.2)⟩ := by
  rw [AlgEquiv.symm_apply_eq, algEquivProdOfSq_apply]
  ext <;> simp only [mul_assoc, Units.mul_inv_cancel_left]
  · linear_combination -z.1 * invOf_mul_self (2 : R)
  · linear_combination -z.2 * invOf_mul_self (2 : R)

/-- In the unit-square splitting, the norm is the product of the two coordinates. -/
theorem norm_eq_fst_mul_snd_algEquivProdOfSq [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    norm z = (algEquivProdOfSq u ha z).1 * (algEquivProdOfSq u ha z).2 := by
  rw [algEquivProdOfSq_apply, norm_def]
  linear_combination (-z.im * z.im) * ha

/-- In the unit-square splitting, the trace is the sum of the two coordinates. -/
theorem trace_eq_fst_add_snd_algEquivProdOfSq [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    trace z = (algEquivProdOfSq u ha z).1 + (algEquivProdOfSq u ha z).2 := by
  rw [algEquivProdOfSq_apply, trace_def]
  ring

/-- The unit-square splitting turns the quadratic involution into the exchange of the two
factors. -/
theorem algEquivProdOfSq_star [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    algEquivProdOfSq u ha (star z) = (algEquivProdOfSq u ha z).swap := by
  ext <;> simp [sub_eq_add_neg]

end QuadraticAlgebra
