/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Ring.Invertible
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.LinearCombination

/-!
# Basic facts about the Hamilton quaternions

This file collects elementary facts about the Hamilton quaternions `ℍ[R]`, and more generally the
quaternion algebras `ℍ[R,c₁,c₂,c₃]`, over a commutative ring `R`, including the rank of their
self-adjoint part.

## Main results

* `QuaternionAlgebra.instStarModule`: scalars from a ring with trivial star commute with the
  quaternion conjugation, so for example `ℍ` is a real star module.
* `QuaternionAlgebra.instInvertibleTwo`: `2` is invertible in `ℍ[R,c₁,c₂,c₃]` whenever `2` is
  invertible in `R`.
* `QuaternionAlgebra.coe_basisOneIJK`: Mathlib's basis `QuaternionAlgebra.basisOneIJK` is the
  quadruple `1, i, j, k`.
* `QuaternionAlgebra.mul_sub_mul_eq_im_mul_im_sub`: the commutator of two quaternions is the
  commutator of their imaginary parts; `Quaternion.im_mul_sub_mul` is the same for the imaginary
  part of the commutator.
* `TauCeti.QuaternionAlgebra.j_sq_ne_zero_of_isDomain`: if `ℍ[R,c₁,c₂,c₃]` has no zero divisors,
  then `c₃` is not zero.
* `QuaternionAlgebra.selfAdjointEquiv`, `QuaternionAlgebra.finrank_selfAdjoint`: over a domain
  of characteristic zero with trivial star, the self-adjoint elements of `ℍ[R,c₁,c₂,c₃]` form a
  free module of rank one, identified with `R` by the real part. The Hamilton specializations are
  `Quaternion.selfAdjointEquiv` and `Quaternion.finrank_selfAdjoint`.
* `Quaternion.isLeftRegular_two`: if `ℍ[R]` has no zero divisors then `2` is left regular in `R`,
  because the quaternion `r + r i` squares to `2 r² i`.
* `Quaternion.normSq_mk_div`: the norm of `(a + b i + c j + d k) / e` is
  `(a² + b² + c² + d²) / e²`.
* `Quaternion.normSq_mk_div_two`: the norm of `(a + b i + c j + d k) / 2` is
  `(a² + b² + c² + d²) / 4`, as used for quaternions with half-integer coordinates.
* `Quaternion.re_mul_star_pos`: over an ordered ring, `(a * star a).re > 0` for a nonzero
  quaternion `a`.
* `Quaternion.exists_star_mul_mul_eq_neg_smul_of_star_eq_neg`: over an ordered field, every pure
  quaternion `a` is carried to a negative multiple of itself by a congruence `a ↦ star γ * a * γ`.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] [Star R] [TrivialStar R] {c₁ c₂ c₃ : R}

/-- Quaternion conjugation commutes with scalars from a ring with trivial star. -/
instance : StarModule R ℍ[R,c₁,c₂,c₃] where
  star_smul r a := by rw [QuaternionAlgebra.star_smul, star_trivial r]

end QuaternionAlgebra

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}

/-- `2` is invertible in a quaternion algebra whenever `2` is invertible in the base ring. -/
instance instInvertibleTwo [Invertible (2 : R)] : Invertible (2 : ℍ[R,c₁,c₂,c₃]) :=
  TauCeti.invertibleTwoOfRingHom (algebraMap R ℍ[R,c₁,c₂,c₃])

/-- The basis `1, i, j, k` of `ℍ[R,c₁,c₂,c₃]` as a quadruple of quaternions. -/
theorem coe_basisOneIJK :
    ⇑(basisOneIJK c₁ c₂ c₃) = ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] := by
  ext1 i
  fin_cases i <;> ext <;> simp [basisOneIJK]

/-- The commutator of two quaternions is the commutator of their imaginary parts, because the real
parts are central. -/
theorem mul_sub_mul_eq_im_mul_im_sub (p q : ℍ[R,c₁,c₂,c₃]) :
    p * q - q * p = p.im * q.im - q.im * p.im := by
  ext <;> simp <;> ring

variable (c₁ c₂ c₃) in
/-- In a quaternion algebra without zero divisors the square `c₃` of the generator `j` is not zero.
-/
theorem _root_.TauCeti.QuaternionAlgebra.j_sq_ne_zero_of_isDomain [IsDomain ℍ[R,c₁,c₂,c₃]] :
    c₃ ≠ 0 := by
  rintro rfl
  have : Nontrivial R := Module.nontrivial R ℍ[R,c₁,c₂,0]
  have hj : (⟨0, 0, 1, 0⟩ : ℍ[R,c₁,c₂,0]) * ⟨0, 0, 1, 0⟩ = 0 := by ext <;> simp
  simpa using congrArg imJ (mul_self_eq_zero.1 hj)

variable [NoZeroDivisors R] [CharZero R] [Star R] [TrivialStar R]

/-- The real part identifies the self-adjoint elements of a quaternion algebra with its scalars. -/
def selfAdjointEquiv (c₁ c₂ c₃ : R) : selfAdjoint ℍ[R,c₁,c₂,c₃] ≃ₗ[R] R where
  toFun x := x.val.re
  invFun r := ⟨(r : ℍ[R,c₁,c₂,c₃]), star_coe r⟩
  left_inv x := Subtype.ext (star_eq_self.mp x.property).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem selfAdjointEquiv_apply (x : selfAdjoint ℍ[R,c₁,c₂,c₃]) :
    selfAdjointEquiv c₁ c₂ c₃ x = x.val.re := by
  rfl

@[simp]
theorem coe_selfAdjointEquiv_symm_apply (r : R) :
    ((selfAdjointEquiv c₁ c₂ c₃).symm r : ℍ[R,c₁,c₂,c₃]) = (r : ℍ[R,c₁,c₂,c₃]) := by
  rfl

/-- The self-adjoint part of a quaternion algebra over a domain of characteristic zero
with trivial star has rank one. -/
theorem finrank_selfAdjoint (c₁ c₂ c₃ : R) :
    Module.finrank R (selfAdjoint ℍ[R,c₁,c₂,c₃]) = 1 := by
  rw [(selfAdjointEquiv c₁ c₂ c₃).finrank_eq, Module.finrank_self]

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

/-- The imaginary part of a commutator of Hamilton quaternions is the commutator of the imaginary
parts: such a commutator has no real part. -/
theorem im_mul_sub_mul (p q : ℍ[R]) : (p * q - q * p).im = p.im * q.im - q.im * p.im := by
  ext <;> simp <;> ring

/-- If `ℍ[R]` has no zero divisors then `2` is left regular in `R`: for `2 * r = 0` the quaternion
`r + r i` squares to `2 r² i = 0`. -/
theorem isLeftRegular_two [NoZeroDivisors ℍ[R]] : IsLeftRegular (2 : R) := by
  intro a b (h : 2 * a = 2 * b)
  have hsq : (⟨a - b, a - b, 0, 0⟩ : ℍ[R]) * ⟨a - b, a - b, 0, 0⟩ = 0 := by
    ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_zero, imI_zero, imJ_zero, imK_zero]
    · ring
    · linear_combination (a - b) * h
    all_goals ring
  exact sub_eq_zero.mp (congrArg QuaternionAlgebra.re (mul_self_eq_zero.mp hsq))

/-- The norm of the quaternion `(a + b i + c j + d k) / e` is `(a² + b² + c² + d²) / e²`. -/
theorem normSq_mk_div {K : Type*} [Field K] (a b c d e : K) :
    normSq (⟨a / e, b / e, c / e, d / e⟩ : ℍ[K]) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / e ^ 2 := by
  simp only [normSq_def', div_pow, add_div]

/-- The norm of the quaternion `(a + b i + c j + d k) / 2` is `(a² + b² + c² + d²) / 4`. -/
theorem normSq_mk_div_two {K : Type*} [Field K] (a b c d : K) :
    normSq (⟨a / 2, b / 2, c / 2, d / 2⟩ : ℍ[K]) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 4 := by
  rw [normSq_mk_div]
  norm_num

/-- Over an ordered ring, the real part of `a * star a`, the norm of `a`, is positive for a
nonzero quaternion `a`. -/
theorem re_mul_star_pos [LinearOrder R] [IsStrictOrderedRing R] {a : ℍ[R]} (ha : a ≠ 0) :
    0 < (a * star a).re := by
  rw [self_mul_star, re_coe]
  exact normSq_nonneg.lt_of_ne' (normSq_ne_zero.mpr ha)

/-- Over an ordered field, every pure quaternion `a` (that is, `star a = -a`) is carried to a
negative multiple of itself by a congruence `a ↦ star γ * a * γ`: for `a = b i + c j + d k` take
`γ = -c i + b j`, orthogonal to `a`, which gives `star γ * a * γ = -((b² + c²) • a)`, or `γ = i`
when `b = c = 0`. -/
theorem exists_star_mul_mul_eq_neg_smul_of_star_eq_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a : ℍ[K]) (ha : star a = -a) :
    ∃ γ : ℍ[K], γ ≠ 0 ∧ ∃ s : K, 0 < s ∧ star γ * a * γ = -(s • a) := by
  have hre : a.re = 0 := by
    have := congrArg QuaternionAlgebra.re ha
    simp at this
    linarith
  by_cases h : a.imI = 0 ∧ a.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0, 1,
      one_pos, ?_⟩
    ext <;> simp [h.1, h.2, hre]
  · refine ⟨⟨0, -a.imJ, a.imI, 0⟩, fun h0 => h ?_, a.imI ^ 2 + a.imJ ^ 2, ?_, ?_⟩
    · exact ⟨by simpa using congrArg QuaternionAlgebra.imJ h0,
        by simpa using congrArg QuaternionAlgebra.imI h0⟩
    · rcases not_and_or.1 h with h | h <;> positivity
    · ext <;> simp [hre] <;> ring

/-- The `R`-linear equivalence between self-adjoint quaternions over `R` and `R`. -/
def selfAdjointEquiv (R : Type*) [CommRing R] [NoZeroDivisors R] [CharZero R]
    [Star R] [TrivialStar R] : selfAdjoint ℍ[R] ≃ₗ[R] R :=
  QuaternionAlgebra.selfAdjointEquiv (-1 : R) 0 (-1)

@[simp]
theorem selfAdjointEquiv_apply [NoZeroDivisors R] [CharZero R] [Star R] [TrivialStar R]
    (x : selfAdjoint ℍ[R]) : selfAdjointEquiv R x = x.val.re :=
  QuaternionAlgebra.selfAdjointEquiv_apply x

@[simp]
theorem coe_selfAdjointEquiv_symm_apply [NoZeroDivisors R] [CharZero R] [Star R] [TrivialStar R]
    (r : R) : ((selfAdjointEquiv R).symm r : ℍ[R]) = (r : ℍ[R]) :=
  QuaternionAlgebra.coe_selfAdjointEquiv_symm_apply r

/-- The self-adjoint quaternions over a commutative domain of characteristic zero with trivial
star form a `1`-dimensional module (`Module.finrank R (selfAdjoint ℍ[R]) = 1`). -/
theorem finrank_selfAdjoint (R : Type*) [CommRing R] [NoZeroDivisors R] [CharZero R] [Star R]
    [TrivialStar R] : Module.finrank R (selfAdjoint ℍ[R]) = 1 :=
  QuaternionAlgebra.finrank_selfAdjoint (-1 : R) 0 (-1)

end Quaternion
