/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Interval

/-!
# Periodic polynomial functions and their periods

Identifying the endpoints of the polynomial interval imposes `p(0) = p(1)` on functions, while every
polynomial one-form `q dt` is allowed. Over a field of characteristic zero, this file computes the
resulting two-term complex: the kernel of the derivative consists of constants, and integration
identifies its cokernel with the coefficient field. It supplies the algebraic circle computation for
polynomial forms, without identifying this complex with the compatible-family algebra of a
simplicial set.
-/

public section

open Polynomial TrivSqZeroExt

namespace TauCeti.PolynomialCircle

section Functions

variable (R : Type*) [CommSemiring R]

/-- Polynomial functions whose values agree at the two endpoints. -/
noncomputable def functions : Subalgebra R R[X] :=
  AlgHom.equalizer (aeval (0 : R)) (aeval (1 : R))

variable {R}

@[simp]
theorem mem_functions (p : R[X]) : p ∈ functions R ↔ p.eval 0 = p.eval 1 := by
  simp only [functions, AlgHom.mem_equalizer, aeval_def, Algebra.algebraMap_self, eval₂_id]

end Functions

section Derivative

variable (R : Type*) [CommSemiring R]

/-- The derivative of a periodic polynomial, as the coefficient of its one-form. -/
noncomputable def differential : functions R →ₗ[R] R[X] :=
  (derivative' (R := R)).toLinearMap.comp (functions R).val.toLinearMap

variable {R}

@[simp]
theorem differential_apply (p : functions R) : differential R p = derivative (p : R[X]) := by
  simp [differential]

/-- The only periodic functions with zero derivative are constants, when multiplication by each
nonzero natural number is injective on `R`, as over a field of characteristic zero. -/
theorem differential_eq_zero_iff [HasUniqueDiv R] (p : functions R) :
    differential R p = 0 ↔ ∃ c : R, (p : R[X]) = C c := by
  constructor
  · intro hp
    have hp' : derivative (p : R[X]) = 0 := by
      simpa only [differential_apply] using hp
    exact ⟨(p : R[X]).coeff 0, eq_C_of_derivative_eq_zero hp'⟩
  · rintro ⟨c, hc⟩
    rw [differential_apply, hc, derivative_C]

end Derivative

section Period

variable (K : Type*) [Field K]

/-- Integration of a polynomial one-form over the identified interval. In characteristic `p`, a
monomial `t ^ n dt` with `p ∣ n + 1` has value `0`, because division by zero gives `0`. -/
noncomputable def period : K[X] →ₗ[K] K where
  toFun q := PolynomialInterval.integral 0 1 (inr q)
  map_add' p q := by rw [inr_add, map_add]
  map_smul' c q := by rw [inr_smul, map_smul, RingHom.id_apply]

variable {K}

/-- Period is integration of the corresponding one-form over the polynomial interval. -/
theorem period_apply (q : K[X]) :
    period K q = PolynomialInterval.integral 0 1 (inr q) := by
  rw [period]
  rfl

@[simp]
theorem period_one : period K 1 = 1 := by
  rw [period_apply, ← PolynomialInterval.inl_mul_dt, TrivSqZeroExt.inl_one, one_mul,
    PolynomialInterval.integral_dt, sub_zero]

@[simp]
theorem period_C (c : K) : period K (C c) = c := by
  have h : (C c : K[X]) = c • (1 : K[X]) := by simp [smul_eq_C_mul]
  rw [h, map_smul, period_one, smul_eq_mul, mul_one]

/-- Every scalar is the period of a constant one-form. -/
theorem period_surjective : Function.Surjective (period K) := fun c ↦ ⟨C c, period_C c⟩

variable [CharZero K]

/-- In characteristic zero, exact one-forms on the circle have period zero. -/
@[simp]
theorem period_derivative (p : functions K) : period K (derivative (p : K[X])) = 0 := by
  rw [period_apply]
  rw [PolynomialInterval.integral_inr_derivative, ← (mem_functions _).mp p.property, sub_self]

/-- In characteristic zero, a polynomial one-form has a periodic primitive exactly when its period
vanishes. -/
theorem exists_primitive_iff (q : K[X]) :
    (∃ p : functions K, differential K p = q) ↔ period K q = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    simpa only [differential_apply] using period_derivative p
  · intro hq
    obtain ⟨p, hp⟩ := derivative_surjective q
    have he : p.eval 0 = p.eval 1 := by
      have h : p.eval 1 - p.eval 0 = 0 := by
        rw [← PolynomialInterval.integral_inr_derivative, hp, ← period_apply]
        exact hq
      exact (sub_eq_zero.mp h).symm
    exact ⟨⟨p, he⟩, hp⟩

/-- In characteristic zero, integration detects precisely the quotient by derivatives of periodic
functions. -/
theorem range_differential_eq_ker_period :
    LinearMap.range (differential K) = LinearMap.ker (period K) := by
  ext q
  exact exists_primitive_iff q

/-- In characteristic zero, every one-form is a periodic derivative plus its period times `dt`. -/
theorem exists_primitive_add_period (q : K[X]) :
    ∃ p : functions K, q = differential K p + C (period K q) := by
  have h : period K (q - C (period K q)) = 0 := by simp
  obtain ⟨p, hp⟩ := (exists_primitive_iff _).mpr h
  exact ⟨p, by rw [hp, sub_add_cancel]⟩

/-- In characteristic zero, period is the canonical coordinate on the one-dimensional cokernel of
the derivative. -/
noncomputable def cohomologyOneEquiv :
    (K[X] ⧸ LinearMap.range (differential K)) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq
      (LinearMap.range (differential K))
      (LinearMap.ker (period K))
      range_differential_eq_ker_period).trans
    ((period K).quotKerEquivOfSurjective period_surjective)

/-- In characteristic zero, the cokernel coordinate of a one-form is its period. -/
@[simp]
theorem cohomologyOneEquiv_mk (q : K[X]) :
    cohomologyOneEquiv (K := K) (Submodule.Quotient.mk q) = period K q := by
  simp [cohomologyOneEquiv]

end Period

end TauCeti.PolynomialCircle
