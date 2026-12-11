/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.CayleyDickson.Imaginary
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of the Cayley–Dickson double of the quaternions are skew for the norm

Over any commutative ring `R`, a derivation `D` of `CayleyDickson ℍ[R]` has imaginary values
(`trace (D x) = 0`), commutes with conjugation, and is skew-adjoint for the norm bilinear form:
`trace (D x * star y) = -trace (x * star (D y))`.

Adapted from `TauCeti.Algebra.Octonion.Derivation`, which proves the same results for the split
octonions `ℍ[R, 0, 1, 1]` using the Zorn-matrix idempotent. Here the second component of the
Cayley–Dickson pair plays the analogous role.

## Main results

* `TauCeti.CayleyDickson.trace_derivation_apply_eq_zero`: trace-zero values.
* `TauCeti.CayleyDickson.derivation_apply_mem_imaginary`: image lies in `imaginary R`.
* `TauCeti.CayleyDickson.derivation_apply_star`: commutation with conjugation.
* `TauCeti.CayleyDickson.trace_mul_star_derivation_apply_self_eq_zero`:
  quadratic skewness `trace (x * star (D x)) = 0`.
* `TauCeti.CayleyDickson.trace_derivation_apply_mul_star_eq_neg`:
  polarized skewness `trace (D x * star y) = −trace (x * star (D y))`.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Ch. III, §8, pp. 79–80.
* `TauCeti.Algebra.Octonion.Derivation` for the split-octonion counterpart.
-/

public section

namespace TauCeti

namespace CayleyDickson

open scoped Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### Norm identity applied to conjugate products -/

/-- `self_add_star` applied at `x * star y`:
`x * star y + y * star x = trace (x * star y) • 1`. -/
theorem mul_star_add_mul_star (x y : CayleyDickson ℍ[R]) :
    x * star y + y * star x = trace (x * star y) • (1 : CayleyDickson ℍ[R]) := by
  simpa only [star_mul, star_star] using self_add_star (x * star y)

/-! ### Auxiliary lemmas -/

/-- `r • 1 = 0 → r = 0` in `CayleyDickson ℍ[R]`, via the injectivity of `algebraMap R ℍ[R]`
applied to the first component. -/
private theorem eq_zero_of_smul_one_eq_zero {r : R}
    (h : r • (1 : CayleyDickson ℍ[R]) = 0) : r = 0 := by
  have := congr_arg CayleyDickson.fst h
  simp only [smul_fst, one_fst, zero_fst] at this
  exact Quaternion.algebraMap_injective (by rwa [Algebra.algebraMap_eq_smul_one, map_zero])

/-- A linear functional `f` with `f y • y = c y • 1` for all `y` vanishes. The proof evaluates
at `⟨0, 1⟩` and polarizes. -/
private theorem eq_zero_of_forall_smul_self_eq_smul_one
    {f : CayleyDickson ℍ[R] →ₗ[R] R} {c : CayleyDickson ℍ[R] → R}
    (h : ∀ y, f y • y = c y • (1 : CayleyDickson ℍ[R])) : f = 0 := by
  have hsnd : ∀ y : CayleyDickson ℍ[R], f y • y.snd = 0 := fun y => by
    have := congrArg CayleyDickson.snd (h y)
    simp only [smul_snd, one_snd, smul_zero] at this; exact this
  have hfz : f ⟨0, 1⟩ = 0 := by
    have h₁ := hsnd ⟨0, 1⟩
    have h₂ := congrArg QuaternionAlgebra.re h₁
    simpa using h₂
  ext y
  have hyz := h (y + ⟨0, 1⟩)
  rw [map_add, hfz, add_zero, smul_add] at hyz
  have hy := h y
  have key : f y • (⟨0, 1⟩ : CayleyDickson ℍ[R]) =
      (c (y + ⟨0, 1⟩) - c y) • (1 : CayleyDickson ℍ[R]) := by
    linear_combination (norm := module) hyz - hy
  have h₃ := congrArg (fun z => z.snd.re) key
  simpa using h₃

/-! ### The key identity -/

variable (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))

/-- `D (star x) = −D x`. -/
theorem derivation_apply_star_eq_neg (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      -(D : Module.End R (CayleyDickson ℍ[R])) x := by
  rw [star_eq_trace_smul_one_sub, map_sub, _root_.map_smul,
    derivationLieAlgebra.apply_one_eq_zero, smul_zero, zero_sub]

/-- `trace (D x) • x = trace (x * star (D x)) • 1`. -/
private theorem trace_derivation_apply_smul_eq_smul_one (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) • x =
      trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) •
        (1 : CayleyDickson ℍ[R]) := by
  set d := (D : Module.End R (CayleyDickson ℍ[R])) x with hd
  have h₁ : d * x + x * d = trace x • d := by
    have h := derivationLieAlgebra.leibniz D x x
    rw [mul_self, map_sub, _root_.map_smul, _root_.map_smul,
      derivationLieAlgebra.apply_one_eq_zero, smul_zero, sub_zero, ← hd] at h
    exact h.symm
  have h₂ := mul_star_add_mul_star x d
  conv at h₂ => lhs; rw [star_eq_trace_smul_one_sub d, star_eq_trace_smul_one_sub x]
  simp only [mul_sub, mul_smul_comm, mul_one] at h₂
  linear_combination (norm := module) h₂ + h₁

/-! ### Derivations are imaginary-valued and skew -/

/-- **Trace-zero values**: `trace (D x) = 0`. -/
theorem trace_derivation_apply_eq_zero (x : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x) = 0 := by
  have h := eq_zero_of_forall_smul_self_eq_smul_one
    (f := trace ∘ₗ (D : Module.End R (CayleyDickson ℍ[R])))
    (c := fun y => trace (y * star ((D : Module.End R (CayleyDickson ℍ[R])) y)))
    (trace_derivation_apply_smul_eq_smul_one D)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h x

/-- **Imaginary values**: `D x ∈ imaginary R`. -/
theorem derivation_apply_mem_imaginary (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) x ∈ imaginary R :=
  mem_imaginary.mpr (trace_derivation_apply_eq_zero D x)

/-- **Commutation with conjugation**: `D (star x) = star (D x)`. -/
@[simp]
theorem derivation_apply_star (x : CayleyDickson ℍ[R]) :
    (D : Module.End R (CayleyDickson ℍ[R])) (star x) =
      star ((D : Module.End R (CayleyDickson ℍ[R])) x) := by
  rw [derivation_apply_star_eq_neg,
    mem_imaginary_iff_star_eq_neg.mp (derivation_apply_mem_imaginary D x)]

/-- **Quadratic skewness**: `trace (x * star (D x)) = 0`. -/
theorem trace_mul_star_derivation_apply_self_eq_zero (x : CayleyDickson ℍ[R]) :
    trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) x)) = 0 := by
  have h := trace_derivation_apply_smul_eq_smul_one D x
  rw [trace_derivation_apply_eq_zero, zero_smul] at h
  exact eq_zero_of_smul_one_eq_zero h.symm

/-- **Polarized skewness**: `trace (D x * star y) = −trace (x * star (D y))`. -/
theorem trace_derivation_apply_mul_star_eq_neg (x y : CayleyDickson ℍ[R]) :
    trace ((D : Module.End R (CayleyDickson ℍ[R])) x * star y) =
      -trace (x * star ((D : Module.End R (CayleyDickson ℍ[R])) y)) := by
  have h₁ := trace_derivation_apply_eq_zero D (x * star y)
  rw [derivationLieAlgebra.leibniz, derivation_apply_star, map_add] at h₁
  linear_combination h₁

end CayleyDickson

end TauCeti
