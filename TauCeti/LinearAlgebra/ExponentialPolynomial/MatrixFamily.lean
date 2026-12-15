/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Interpolation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A multiplicative family extending the powers of a matrix

The powers of an invertible complex matrix extend to a multiplicative family
with regular entries. Evaluating this family at the phase, dilation and
translation parameters supplies the factors for real Jordan decomposition.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3 and
  Theorem 4.3.4, pp. 131–132, for the real Jordan factors in an algebraic group.
  The interpolation argument here uses exponential polynomials.
-/

public section

open Matrix

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Regular dependence of each matrix entry on the parameter. -/
def IsRegularMatrixFamily (F : Point → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Regular (fun z ↦ F z i j)

omit [Fintype ι] [DecidableEq ι] in
theorem isRegularMatrixFamily_iff {F : Point → Matrix ι ι ℂ} :
    IsRegularMatrixFamily F ↔ ∀ i j, Regular (fun z ↦ F z i j) :=
  Iff.rfl

namespace IsRegularMatrixFamily

variable {F G : Point → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem const (M : Matrix ι ι ℂ) : IsRegularMatrixFamily (fun _ ↦ M) :=
  fun _ _ ↦ Regular.const _

omit [DecidableEq ι] in
theorem mul (hF : IsRegularMatrixFamily F) (hG : IsRegularMatrixFamily G) :
    IsRegularMatrixFamily (fun z ↦ F z * G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Regular.sum _ (fun k _ ↦ (hF i k).mul (hG k j))

omit [Fintype ι] [DecidableEq ι] in
theorem translate (hF : IsRegularMatrixFamily F) (w : Point) :
    IsRegularMatrixFamily (fun z ↦ F (z * w)) :=
  fun i j ↦ (hF i j).translate w

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_forall_generator_pow (hF : IsRegularMatrixFamily F) (hG : IsRegularMatrixFamily G)
    (h : ∀ n : ℕ, F (generator ^ n) = G (generator ^ n)) (z : Point) : F z = G z :=
  Matrix.ext fun i j ↦ (hF i j).eq_of_forall_generator_pow (hG i j)
    (fun n ↦ congrArg (fun M ↦ M i j) (h n)) z

variable {A : Matrix ι ι ℂ}

/-- A regular family that agrees with matrix powers at the samples is multiplicative. -/
theorem map_mul (hF : IsRegularMatrixFamily F)
    (hs : ∀ n : ℕ, F (generator ^ n) = A ^ n)
    (z w : Point) : F (z * w) = F z * F w := by
  have he (n : ℕ) (w : Point) : F (generator ^ n * w) = F (generator ^ n) * F w := by
    rw [mul_comm (generator ^ n) w]
    refine (hF.translate _).eq_of_forall_generator_pow ((const _).mul hF) (fun k ↦ ?_) w
    rw [← pow_add generator, hs, hs, hs, Nat.add_comm k n, pow_add A]
  exact (hF.translate _).eq_of_forall_generator_pow (hF.mul (const _)) (fun n ↦ he n w) z

section Polynomial

open MvPolynomial

variable {R : Type*} [CommSemiring R]

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluating a polynomial in the matrix entries gives another regular function. -/
theorem regular_eval₂Hom (hF : IsRegularMatrixFamily F) (φ : R →+* ℂ)
    (p : MvPolynomial (ι × ι) R) :
    Regular (fun z ↦ eval₂Hom φ (Function.uncurry (F z)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂Hom_C]; exact Regular.const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [_root_.map_mul, eval₂Hom_X']
    exact hp.mul (hF i.1 i.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The whole family satisfies every polynomial equation satisfied by its natural samples.
This applies in particular at the dilation parameter of a real Jordan decomposition. -/
theorem eval₂Hom_eq_zero_of_forall_generator_pow (hF : IsRegularMatrixFamily F)
    {φ : R →+* ℂ} {p : MvPolynomial (ι × ι) R}
    (hp : ∀ n : ℕ, eval₂Hom φ (Function.uncurry (F (generator ^ n))) p = 0) (z : Point) :
    eval₂Hom φ (Function.uncurry (F z)) p = 0 :=
  (hF.regular_eval₂Hom φ p).eq_zero hp z

end Polynomial

end IsRegularMatrixFamily

private theorem exists_regular_entry {A : Matrix ι ι ℂ} (hA : IsUnit A) (i j : ι) :
    ∃ f : Point → ℂ, Regular f ∧ ∀ n : ℕ, f (generator ^ n) = (A ^ n) i j := by
  let L := Algebra.lmul ℂ (Matrix ι ι ℂ)
  have hinj : Function.Injective (L A) := hA.mul_right_injective
  obtain ⟨f, hf, he⟩ := exists_regular_pow_apply hinj (Matrix.entryLinearMap ℂ ℂ i j) 1
  refine ⟨f, hf, fun n ↦ ?_⟩
  rw [he, ← map_pow]
  -- Here `L` acts by left multiplication and the linear form reads entry `(i, j)`.
  change (A ^ n * (1 : Matrix ι ι ℂ)) i j = _
  rw [mul_one]

/-- The powers of an invertible complex matrix extend to a multiplicative
matrix family with regular entries. -/
theorem exists_regular_matrix_family {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    ∃ F : Point →* Matrix ι ι ℂ, IsRegularMatrixFamily F ∧ F generator = A := by
  choose f hf he using exists_regular_entry hA
  let F : Point → Matrix ι ι ℂ := fun z ↦ Matrix.of fun i j ↦ f i j z
  have hF : IsRegularMatrixFamily F := hf
  have hs (n : ℕ) : F (generator ^ n) = A ^ n :=
    Matrix.ext fun i j ↦ he i j n
  refine ⟨⟨⟨F, ?_⟩, hF.map_mul hs⟩, hF, ?_⟩
  · simpa only [pow_zero generator, pow_zero A] using hs 0
  · have he := hs 1
    rw [pow_one generator, pow_one] at he
    exact he

end

end TauCeti.ExponentialPolynomial
