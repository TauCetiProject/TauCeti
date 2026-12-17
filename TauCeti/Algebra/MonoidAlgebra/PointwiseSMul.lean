/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.MonoidAlgebra.PointwiseSMul

/-!
# Finitely supported convolution on arbitrary coefficient families

Mathlib's scoped `AddMonoidAlgebra` action convolves a finitely supported scalar family
with an arbitrary function on an additive action space. The lemmas below expose additivity
in the scalar family and the action of one monomial. Only the scalar family has finite support.
-/

public section

open scoped MonoidAlgebra

namespace AddMonoidAlgebra

variable {G P R M : Type*} [AddGroup G] [AddAction G P]
  [Semiring R] [AddCommMonoid M]

/-- Convolution by the sum of two scalar families is the sum of their convolutions. -/
@[simp]
theorem add_smul_apply [Module R M]
    (g h : AddMonoidAlgebra R G) (f : P → M) (p : P) :
    ((g + h) • f) p = (g • f) p + (h • f) p := by
  rw [smul_apply_addAction, smul_apply_addAction, smul_apply_addAction]
  have e : (g.coeff + h.coeff).sum (fun k a ↦ a • f ((-k) +ᵥ p)) =
      g.coeff.sum (fun k a ↦ a • f ((-k) +ᵥ p)) +
        h.coeff.sum (fun k a ↦ a • f ((-k) +ᵥ p)) :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)
  unfold Finsupp.sum at e
  simpa only [coeff_add] using e

/-- Convolution by one monomial is a translated scalar action; no scalar additivity is needed. -/
@[simp]
theorem single_smul_apply [SMulWithZero R M]
    (k : G) (a : R) (f : P → M) (p : P) :
    (single k a • f) p = a • f ((-k) +ᵥ p) := by
  rw [smul_apply_addAction, coeff_single]
  have e : (Finsupp.single k a).sum (fun j b ↦ b • f ((-j) +ᵥ p)) =
      a • f ((-k) +ᵥ p) :=
    Finsupp.sum_single_index (zero_smul R _)
  unfold Finsupp.sum at e
  exact e

end AddMonoidAlgebra
