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
rescaled half-difference. None of these maps requires a field hypothesis on `R`. Under any
splitting `QuadraticAlgebra R a b ≃ₐ[R] R × R`, the norm becomes the product of the two
coordinates, the trace becomes their sum, and the quadratic involution exchanges them.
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

/-- With `2` invertible, `QuadraticAlgebra R a 0` with `a = u²` for a unit `u` splits by
sending its square-root generator to `(u, -u)`. -/
def algEquivProdOfSq [Invertible (2 : R)] {a : R}
    (u : Rˣ) (ha : a = (u : R) ^ 2) : QuadraticAlgebra R a 0 ≃ₐ[R] R × R :=
  (changeGeneratorEquiv 0 1 (unitOfInvertible (2 : R) * u) (-(u : R))
    (by rw [Units.val_mul, val_unitOfInvertible, ha]; ring)
    (by rw [Units.val_mul, val_unitOfInvertible]; ring)).trans
    algEquivProdOfIdempotent

/-- The unit-square specialization evaluates at the two opposite square roots. -/
@[simp]
theorem algEquivProdOfSq_apply [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    algEquivProdOfSq u ha z = (z.re + (u : R) * z.im, z.re - (u : R) * z.im) := by
  ext <;> simp [algEquivProdOfSq] <;> ring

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

private theorem algEquiv_prod_apply {a b : R} (e : QuadraticAlgebra R a b ≃ₐ[R] R × R)
    (z : QuadraticAlgebra R a b) :
    e z = (z.re + (e ω).1 * z.im, z.re + (e ω).2 * z.im) := by
  rw [← re_smul_add_im_smul z, map_add, map_smul, map_smul, map_one]
  ext <;> simp [mul_comm]

private theorem eq_roots_of_algEquiv_prod {a b : R} (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    a = -((e ω).1 * (e ω).2) ∧ b = (e ω).1 + (e ω).2 := by
  have hunit : ((e ω).1 - (e ω).2) * (e.symm (1, 0)).im = 1 := by
    have h10 := algEquiv_prod_apply e (e.symm (1, 0))
    rw [AlgEquiv.apply_symm_apply] at h10
    linear_combination congrArg Prod.fst h10.symm - congrArg Prod.snd h10.symm
  have hsq : e (ω * ω) = e (a • 1 + b • ω) := congrArg e omega_mul_omega_eq_add
  rw [map_mul, map_add, map_smul, map_smul, map_one] at hsq
  have hr : (e ω).1 * (e ω).1 = a + b * (e ω).1 := by
    simpa [mul_comm] using congrArg Prod.fst hsq
  have hs : (e ω).2 * (e ω).2 = a + b * (e ω).2 := by
    simpa [mul_comm] using congrArg Prod.snd hsq
  have hb : b = (e ω).1 + (e ω).2 := by
    linear_combination ((e ω).1 + (e ω).2 - b) * hunit - (e.symm (1, 0)).im * (hr - hs)
  exact ⟨by linear_combination -hr - (e ω).1 * hb, hb⟩

/-- Under any splitting `QuadraticAlgebra R a b ≃ₐ[R] R × R`, the norm is the product of the
two coordinates. -/
theorem norm_eq_fst_mul_snd_of_algEquiv_prod {a b : R} (e : QuadraticAlgebra R a b ≃ₐ[R] R × R)
    (z : QuadraticAlgebra R a b) :
    norm z = (e z).1 * (e z).2 := by
  obtain ⟨ha, hb⟩ := eq_roots_of_algEquiv_prod e
  rw [algEquiv_prod_apply e z, norm_def]
  linear_combination (-z.im * z.im) * ha + (z.re * z.im) * hb

/-- Under any splitting `QuadraticAlgebra R a b ≃ₐ[R] R × R`, the trace is the sum of the
two coordinates. -/
theorem trace_eq_fst_add_snd_of_algEquiv_prod {a b : R} (e : QuadraticAlgebra R a b ≃ₐ[R] R × R)
    (z : QuadraticAlgebra R a b) :
    trace z = (e z).1 + (e z).2 := by
  obtain ⟨_, hb⟩ := eq_roots_of_algEquiv_prod e
  rw [algEquiv_prod_apply e z, trace_def]
  linear_combination z.im * hb

/-- Any splitting `QuadraticAlgebra R a b ≃ₐ[R] R × R` turns the quadratic involution into
exchanging the two factors. -/
theorem algEquiv_prod_star_eq_swap {a b : R} (e : QuadraticAlgebra R a b ≃ₐ[R] R × R)
    (z : QuadraticAlgebra R a b) :
    e (star z) = (e z).swap := by
  rw [star_eq, map_sub, AlgEquiv.commutes, trace_eq_fst_add_snd_of_algEquiv_prod e z]
  ext <;> simp

end QuadraticAlgebra
