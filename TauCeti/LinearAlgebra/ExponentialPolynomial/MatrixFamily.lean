/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Interpolation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A multiplicative family extending the powers of a matrix

Interpolate each matrix entry by a regular function. The multiplication
law extends from the natural samples by uniqueness in each variable.
-/

@[expose] public section

open Matrix

namespace ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Embed real matrices in complex matrices entry by entry. -/
def complexify : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

@[simp]
theorem complexify_apply (A : Matrix ι ι ℝ) (i j : ι) : complexify A i j = (A i j : ℂ) := rfl

theorem complexify_injective : Function.Injective (complexify (ι := ι)) := by
  intro A B h
  exact Matrix.ext fun i j ↦ Complex.ofReal_injective (congrArg (fun M ↦ M i j) h)

/-- Regular dependence of each matrix entry on the parameter. -/
def RegularMatrix (F : Point → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Regular (fun z ↦ F z i j)

namespace RegularMatrix

variable {F G : Point → Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem const (M : Matrix ι ι ℂ) : RegularMatrix (fun _ ↦ M) := fun _ _ ↦ Regular.const _

omit [DecidableEq ι] in
theorem mul (hF : RegularMatrix F) (hG : RegularMatrix G) :
    RegularMatrix (fun z ↦ F z * G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Regular.sum _ (fun k _ ↦ (hF i k).mul (hG k j))

omit [Fintype ι] [DecidableEq ι] in
theorem translate (hF : RegularMatrix F) (w : Point) : RegularMatrix (fun z ↦ F (z * w)) :=
  fun i j ↦ (hF i j).translate w

omit [Fintype ι] [DecidableEq ι] in
theorem ext (hF : RegularMatrix F) (hG : RegularMatrix G)
    (h : ∀ n : ℕ, F (generator ^ n) = G (generator ^ n)) (z : Point) : F z = G z :=
  Matrix.ext fun i j ↦ (hF i j).ext (hG i j) (fun n ↦ congrArg (fun M ↦ M i j) (h n)) z

variable {A : Matrix ι ι ℂ}

theorem map_mul (hF : RegularMatrix F) (hs : ∀ n : ℕ, F (generator ^ n) = A ^ n)
    (z w : Point) : F (z * w) = F z * F w := by
  have he (n : ℕ) (w : Point) : F (generator ^ n * w) = F (generator ^ n) * F w := by
    rw [mul_comm (generator ^ n) w]
    refine (hF.translate _).ext ((const _).mul hF) (fun k ↦ ?_) w
    rw [← pow_add generator, hs, hs, hs, Nat.add_comm k n, pow_add A]
  exact (hF.translate _).ext (hF.mul (const _)) (fun n ↦ he n w) z

end RegularMatrix

private theorem exists_regular_entry {A : Matrix ι ι ℂ} (hA : IsUnit A) (i j : ι) :
    ∃ f : Point → ℂ, Regular f ∧ ∀ n : ℕ, f (generator ^ n) = (A ^ n) i j := by
  let L := Algebra.lmul ℂ (Matrix ι ι ℂ)
  have hinj : Function.Injective (L A) := hA.mul_right_injective
  obtain ⟨f, hf, he⟩ := exists_regular_pow_apply hinj (Matrix.entryLinearMap ℂ ℂ i j) 1
  refine ⟨f, hf, fun n ↦ ?_⟩
  rw [he, ← map_pow]
  change (A ^ n * (1 : Matrix ι ι ℂ)) i j = _
  rw [mul_one]

/-- The powers of an invertible real matrix extend to a multiplicative
matrix family with regular entries. -/
theorem exists_regular_matrix_family (g : GeneralLinearGroup ι ℝ) :
    ∃ F : Point →* Matrix ι ι ℂ, RegularMatrix F ∧ F generator = complexify g.val := by
  choose f hf he using exists_regular_entry (g.isUnit.map complexify)
  let F : Point → Matrix ι ι ℂ := fun z ↦ Matrix.of fun i j ↦ f i j z
  have hF : RegularMatrix F := hf
  have hs (n : ℕ) : F (generator ^ n) = complexify g.val ^ n :=
    Matrix.ext fun i j ↦ he i j n
  refine ⟨⟨⟨F, ?_⟩, hF.map_mul hs⟩, hF, ?_⟩
  · simpa only [pow_zero generator, pow_zero (complexify g.val)] using hs 0
  · have he := hs 1
    rw [pow_one generator, pow_one] at he
    exact he

end

end ExponentialPolynomial
