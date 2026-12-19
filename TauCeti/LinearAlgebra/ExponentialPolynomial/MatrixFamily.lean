/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Interpolation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A multiplicative family extending the powers of a matrix

A family of rectangular complex matrices with regular entries is determined by
its values at the natural powers of `generator`. Every polynomial relation among
the entries at those samples holds throughout the family.

For square matrices, multiplicativity on the samples extends to all of `Point`.
In particular, `exists_isRegularMatrixFamily` extends the powers of an invertible
complex matrix to a monoid homomorphism with regular entries.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3 and
  Theorem 4.3.4, pp. 131–132, for the real Jordan factors in an algebraic group.
  The interpolation argument here uses exponential polynomials.
-/

public section

namespace TauCeti.ExponentialPolynomial

variable {ι κ : Type*}

/-- Regular dependence of each matrix entry on the parameter. -/
def IsRegularMatrixFamily (F : Point → Matrix ι κ ℂ) : Prop :=
  ∀ i j, Regular (fun z ↦ F z i j)

/-- The entrywise criterion for regularity of a matrix family. -/
theorem isRegularMatrixFamily_iff {F : Point → Matrix ι κ ℂ} :
    IsRegularMatrixFamily F ↔ ∀ i j, Regular (fun z ↦ F z i j) :=
  Iff.rfl

namespace IsRegularMatrixFamily

variable {F : Point → Matrix ι κ ℂ}

theorem const (M : Matrix ι κ ℂ) : IsRegularMatrixFamily (fun _ ↦ M) :=
  fun _ _ ↦ Regular.const _

theorem translate (hF : IsRegularMatrixFamily F) (w : Point) :
    IsRegularMatrixFamily (fun z ↦ F (z * w)) :=
  fun i j ↦ (hF i j).translate w

/-- Agreement at the natural powers of `generator` determines the entire family. -/
theorem eq_of_forall_generator_pow {G : Point → Matrix ι κ ℂ}
    (hF : IsRegularMatrixFamily F) (hG : IsRegularMatrixFamily G)
    (h : ∀ n : ℕ, F (generator ^ n) = G (generator ^ n)) (z : Point) : F z = G z :=
  Matrix.ext fun i j ↦ (hF i j).eq_of_forall_generator_pow (hG i j)
    (fun n ↦ congrArg (fun M ↦ M i j) (h n)) z

section Polynomial

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Evaluating a polynomial in the matrix entries gives another regular function. -/
theorem regular_eval₂Hom (hF : IsRegularMatrixFamily F) (φ : R →+* ℂ)
    (p : MvPolynomial (ι × κ) R) :
    Regular (fun z ↦ eval₂Hom φ (Function.uncurry (F z)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval₂Hom_C] using Regular.const (φ r)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval₂Hom_X', Function.uncurry] using hp.mul (hF i.1 i.2)

/-- The whole family satisfies every polynomial equation satisfied by its natural samples. -/
theorem eval₂Hom_eq_zero_of_forall_generator_pow (hF : IsRegularMatrixFamily F)
    {φ : R →+* ℂ} {p : MvPolynomial (ι × κ) R}
    (hp : ∀ n : ℕ, eval₂Hom φ (Function.uncurry (F (generator ^ n))) p = 0) (z : Point) :
    eval₂Hom φ (Function.uncurry (F z)) p = 0 :=
  (hF.regular_eval₂Hom φ p).eq_zero_of_forall_generator_pow hp z

end Polynomial

/-- A product of regular families is regular when the shared index type is finite. -/
theorem mul {ν : Type*} [Fintype κ] {G : Point → Matrix κ ν ℂ}
    (hF : IsRegularMatrixFamily F) (hG : IsRegularMatrixFamily G) :
    IsRegularMatrixFamily (fun z ↦ F z * G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Regular.sum _ (fun k _ ↦ (hF i k).mul (hG k j))

end IsRegularMatrixFamily

section Square

variable [Fintype ι]

/-- Multiplicativity on the natural powers of `generator` extends to all pairs of points. -/
theorem IsRegularMatrixFamily.map_mul {F : Point → Matrix ι ι ℂ}
    (hF : IsRegularMatrixFamily F)
    (hs : ∀ m n : ℕ, F (generator ^ (m + n)) = F (generator ^ m) * F (generator ^ n))
    (z w : Point) : F (z * w) = F z * F w := by
  refine (hF.translate w).eq_of_forall_generator_pow (hF.mul (.const (F w))) (fun m ↦ ?_) z
  rw [mul_comm (generator ^ m) w]
  refine (hF.translate _).eq_of_forall_generator_pow ((const _).mul hF) (fun n ↦ ?_) w
  rw [← pow_add generator, Nat.add_comm, hs]

/-- The powers of an invertible complex matrix extend to a multiplicative
matrix family with regular entries. -/
theorem exists_isRegularMatrixFamily [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    ∃ F : Point →* Matrix ι ι ℂ, IsRegularMatrixFamily F ∧ F generator = A := by
  have hinj : Function.Injective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using Matrix.mulVec_injective_of_isUnit hA
  choose f hf he using fun i j : ι ↦
    exists_regular_pow_apply hinj (LinearMap.proj i) (Pi.single j 1)
  let F : Point → Matrix ι ι ℂ := fun z ↦ Matrix.of fun i j ↦ f i j z
  have hF : IsRegularMatrixFamily F := by
    simpa only [isRegularMatrixFamily_iff, F, Matrix.of_apply] using hf
  have hs (n : ℕ) : F (generator ^ n) = A ^ n := by
    ext i j
    simp only [F, Matrix.of_apply, he, LinearMap.proj_apply, ← Matrix.mulVecLin_pow,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  have hmul := hF.map_mul (fun m n ↦ by simp only [hs, pow_add A])
  have hone : F 1 = 1 := by simpa only [pow_zero generator, pow_zero A] using hs 0
  have hgen : F generator = A := by simpa only [pow_one generator, pow_one A] using hs 1
  exact ⟨{ toFun := F, map_one' := hone, map_mul' := hmul }, hF, hgen⟩

end Square

end TauCeti.ExponentialPolynomial
