/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift.Basic

/-!
# Weight supports of matrix products

A square matrix `M` indexed by `ι` is *supported in weight `p`* for a weight function `w : ι → Γ`
into an additive group when `M a b = 0` unless `w a - w b = p`. The product of a matrix supported
in weight `p` with one supported in weight `q` is supported in weight `p + q`. This is the
singleton case of `Matrix.HasWeightShift.mul`.
This is the grading of matrices by weight differences, in the form used for
the raising and lowering matrices of a minuscule weight table
(`TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.Basic`), whose nonzero entries sit at the
weight differences given by a column of the Cartan matrix; the weights may be integers or vectors
of integers.

## Main results

* `Matrix.hasWeightShift_singleton_iff`: a matrix shifts weights into a singleton exactly when
  its entries vanish off that weight difference.
* `Matrix.mul_apply_eq_zero_of_sub_ne_add`: the product of matrices supported in weights `p` and
  `q` vanishes off the entries of weight difference `p + q`.
-/

public section

namespace Matrix

variable {ι α Γ : Type*}

/-- A matrix shifts weights into `{p}` exactly when it vanishes off the weight difference `p`. -/
theorem hasWeightShift_singleton_iff [Sub Γ] [Zero α] {w : ι → Γ} {p : Γ}
    {M : Matrix ι ι α} :
    HasWeightShift w {p} M ↔ ∀ a b, w a - w b ≠ p → M a b = 0 :=
  hasWeightShift_iff.trans <| forall₂_congr fun _ _ ↦ by
    rw [Set.mem_singleton_iff]
    exact not_imp_comm

variable [Fintype ι] [NonUnitalNonAssocSemiring α] [AddGroup Γ]

/-- If `M` vanishes off the entries whose weight difference is `p` and `N` off those whose weight
difference is `q`, then `M * N` vanishes off the entries whose weight difference is `p + q`. -/
theorem mul_apply_eq_zero_of_sub_ne_add (w : ι → Γ) (p q : Γ) (M N : Matrix ι ι α)
    (hM : ∀ a b, w a - w b ≠ p → M a b = 0) (hN : ∀ a b, w a - w b ≠ q → N a b = 0) (a b : ι)
    (h : w a - w b ≠ p + q) : (M * N) a b = 0 := by
  have hp : HasWeightShift w {p} M := hasWeightShift_singleton_iff.mpr hM
  have hq : HasWeightShift w {q} N := hasWeightShift_singleton_iff.mpr hN
  apply (hp.mul hq).apply_eq_zero
  rw [Set.singleton_add_singleton, Set.mem_singleton_iff]
  exact h

end Matrix
