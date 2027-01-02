/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import TauCeti.Analysis.CStarAlgebra.Module.Semidef
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.Module.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Gram matrices in right Hilbert C⋆-modules

A right Hilbert `A`-module is represented, following Mathlib's convention, as
`CStarModule Aᵐᵒᵖ E`: the right action `x a` is `MulOpposite.op a • x` and the `A`-valued inner
product is `MulOpposite.unop (inner Aᵐᵒᵖ x y)`. For a finite family `x : n → E`, its Gram matrix
`CStarMatrix.gram A x` has entries `⟨x i, x j⟩_A` and lies in the C⋆-algebra
`CStarMatrix n n A`.

The Gram matrix is positive. Its quadratic forms are the inner products of the corresponding
combinations, `∑ i j, (a i)⋆ ⟨x i, x j⟩_A (b j) = ⟨∑ i, x i a i, ∑ j, x j b j⟩_A`, so this follows
from the quadratic-form criterion `CStarMatrix.nonneg_iff_forall_sum_nonneg`. Positivity of Gram
matrices is the basic input for positivity of the inner products on interior tensor products and
for the comparison between finite frames and projections.

## Main declarations

* `CStarMatrix.gram`: the Gram matrix of a finite family in a right Hilbert C⋆-module.
* `CStarMatrix.sum_star_mul_gram_mul`: the quadratic forms of a Gram matrix are inner products.
* `CStarMatrix.gram_nonneg`: Gram matrices are positive.
* `CStarMatrix.gram_map_le`: Paschke's inequality `gram (S ∘ x) ≤ ‖S‖ ^ 2 gram x` for a
  bounded `A`-linear map `S`.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Lemma 4.2.
* I. Raeburn and D. P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Lemma 2.65.
-/

public section

open MulOpposite
open TauCeti (PosSemidefCStarModule IsPosSemidefCStarModuleAlong)

namespace CStarMatrix

variable {A E n : Type*}

/-- The Gram matrix `(⟨x i, x j⟩_A)_(i,j)` of a family `x` of vectors in a right Hilbert
`A`-module `E`, given as `CStarModule Aᵐᵒᵖ E`. -/
def gram (A : Type*) [Inner Aᵐᵒᵖ E] (x : n → E) : CStarMatrix n n A :=
  ofMatrix (Matrix.of fun i j => unop (inner Aᵐᵒᵖ (x i) (x j)))

@[simp]
lemma gram_apply [Inner Aᵐᵒᵖ E] (x : n → E) (i j : n) :
    gram A x i j = unop (inner Aᵐᵒᵖ (x i) (x j)) := (rfl)

section Algebraic

variable [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A] [PartialOrder A]
  [AddCommGroup E] [Module ℂ E] [SMul Aᵐᵒᵖ E] [Norm E] [PosSemidefCStarModule Aᵐᵒᵖ E]

/-- The quadratic forms of a Gram matrix are the inner products of the corresponding right
linear combinations. This only uses the algebraic axioms of a positive semidefinite module, so the
coefficients need not form a complete C⋆-algebra. -/
lemma sum_star_mul_gram_mul [Fintype n] (x : n → E) (a b : n → A) :
    ∑ i, ∑ j, star (a i) * gram A x i j * b j =
      unop (inner Aᵐᵒᵖ (∑ i, op (a i) • x i) (∑ j, op (b j) • x j)) := by
  rw [Finset.sum_comm]
  simp only [gram_apply,
    IsPosSemidefCStarModuleAlong.inner_sum_right (NonUnitalStarAlgHom.id ℂ Aᵐᵒᵖ),
    PosSemidefCStarModule.inner_smul_right,
    IsPosSemidefCStarModuleAlong.inner_sum_left (NonUnitalStarAlgHom.id ℂ Aᵐᵒᵖ),
    IsPosSemidefCStarModuleAlong.inner_smul_left (NonUnitalStarAlgHom.id ℂ Aᵐᵒᵖ),
    NonUnitalStarAlgHom.coe_id, id_eq, Finset.unop_sum, unop_mul, unop_star, unop_op,
    mul_assoc]

end Algebraic

section Positive

variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [SMul Aᵐᵒᵖ E] [Norm E] [PosSemidefCStarModule Aᵐᵒᵖ E]

/-- The Gram matrix of a finite family in a positive semidefinite right module over a C⋆-algebra
is positive. -/
theorem gram_nonneg [Fintype n] (x : n → E) : 0 ≤ gram A x :=
  nonneg_iff_forall_sum_nonneg.mpr fun a => by
    rw [sum_star_mul_gram_mul, unop_nonneg]
    exact PosSemidefCStarModule.inner_self_nonneg

/-- A finite Gram matrix factors entrywise as a sum of products of coefficients. -/
theorem exists_inner_eq_sum_star_mul [Fintype n] (x : n → E) :
    ∃ R : CStarMatrix n n A, ∀ i j, unop (inner Aᵐᵒᵖ (x i) (x j)) = ∑ k, star (R k i) * R k j := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (gram_nonneg (A := A) x)
  refine ⟨R, fun i j => ?_⟩
  rw [← gram_apply, hR, mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [star_apply]

end Positive

section Bounded

variable {F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]

/-- Paschke's inequality for Gram matrices: a bounded `A`-linear map `S` satisfies
`gram (S ∘ x) ≤ ‖S‖ ^ 2 gram x`. No adjointability or completeness is needed. -/
theorem gram_map_le [Fintype n] (S : E →L[ℂ] F) (hS : ∀ (a : Aᵐᵒᵖ) (x : E), S (a • x) = a • S x)
    (x : n → E) : gram A (fun i => S (x i)) ≤ ((‖S‖ ^ 2 : ℝ) : ℂ) • gram A x := by
  rw [← sub_nonneg, nonneg_iff_forall_sum_nonneg]
  intro a
  have h := unop_le_unop.mpr
    (CStarModule.inner_map_map_le_norm_sq_smul S hS (∑ i, op (a i) • x i))
  simp only [unop_smul, map_sum, hS] at h
  rw [← sum_star_mul_gram_mul, ← sum_star_mul_gram_mul, ← sub_nonneg] at h
  simp only [CStarMatrix.sub_apply, CStarMatrix.smul_apply]
  simpa only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.smul_sum, smul_mul_assoc,
    mul_smul_comm, Complex.coe_smul] using h

end Bounded

end CStarMatrix
