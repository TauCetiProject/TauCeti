/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Determinant.KernelDivisibility
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.Row

/-!
# Determinant divisibility and simple-root kernels of matrix polynomials

For a square matrix polynomial `A : Matrix n n K[X]` over a field `K` and a scalar `a : K`, the
linear factor `(X - C a) ^ dim ker A(a)` divides `A.det`
(`Matrix.X_sub_C_pow_finrank_ker_dvd_det`). In particular, at a simple root of `A.det`
(`A.det.rootMultiplicity a = 1`), the evaluation matrix `A(a)` has a one-dimensional kernel
(`Matrix.finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one`).

## Main results

* `Matrix.X_sub_C_pow_finrank_ker_dvd_det`: `(X - C a) ^ dim ker A(a)` divides `A.det`.
* `Matrix.finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one`: if `A.det.rootMultiplicity a = 1`,
  then `dim ker A(a) = 1`.
* `Matrix.exists_matrix_mem_range_eval_iff_of_finrank_ker_eq_one` represents corank-one
  evaluation images by row kernels.
* `Matrix.exists_gl_mem_range_eval_iff_of_finrank_ker_eq_one` gives an invertible matrix
  of defining rows when the images have trivial intersection.
-/

public section

open Polynomial

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The polynomial `(X - C a) ^ dim ker A(a)` divides `A.det`. -/
theorem X_sub_C_pow_finrank_ker_dvd_det (A : Matrix n n K[X]) (a : K) :
    (X - C a) ^ Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) ∣ A.det := by
  rw [← coe_evalRingHom a]
  exact pow_finrank_ker_map_dvd_det (f := evalRingHom a) (ker_evalRingHom a).le
    (fun c => ⟨C c, eval_C⟩) A

/-- A simple root of `A.det` has a one-dimensional kernel `ker A(a)`. -/
theorem finrank_ker_eval_eq_one_of_rootMultiplicity_eq_one {A : Matrix n n K[X]} {a : K}
    (hmul : A.det.rootMultiplicity a = 1) :
    Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) = 1 := by
  obtain ⟨hdet, hr⟩ := rootMultiplicity_pos'.mp (hmul ▸ Nat.zero_lt_one)
  have hle : Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) ≤ 1 := by
    rw [← hmul]
    exact (le_rootMultiplicity_iff hdet).mpr (X_sub_C_pow_finrank_ker_dvd_det A a)
  have hne : LinearMap.ker (A.map (eval a)).mulVecLin ≠ ⊥ := by
    rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, Matrix.det_mulVecLin]
    rwa [IsRoot.def, eval_det, matPolyEquiv_eval_eq_map] at hr
  have hpos : 0 < Module.finrank K (LinearMap.ker (A.map (eval a)).mulVecLin) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  omega

omit [DecidableEq n] in
/-- Corank-one evaluations admit a simultaneous description by row kernels. -/
theorem exists_matrix_mem_range_eval_iff_of_finrank_ker_eq_one (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, Module.finrank K (LinearMap.ker (A.map (eval (z i))).mulVecLin) = 1) :
    ∃ C : Matrix n n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (C *ᵥ x) i = 0 := by
  apply exists_matrix_mulVec_apply_eq_zero_iff_of_finrank_quotient_eq_one
  intro i
  rw [LinearMap.finrank_quotient_range_eq_finrank_ker]
  exact hz i

/-- If the evaluation images intersect trivially, the defining rows form a basis. -/
theorem exists_gl_mem_range_eval_iff_of_finrank_ker_eq_one (A : Matrix n n K[X]) (z : n → K)
    (hz : ∀ i, Module.finrank K (LinearMap.ker (A.map (eval (z i))).mulVecLin) = 1)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥) :
    ∃ V : GL n K, ∀ i x,
      x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin ↔ (V.val *ᵥ x) i = 0 := by
  obtain ⟨C, hC⟩ := exists_matrix_mem_range_eval_iff_of_finrank_ker_eq_one A z hz
  exact ⟨((isUnit_iff_iInf_eq_bot_of_mulVec_apply_eq_zero C _ hC).mpr h).unit, hC⟩

end Matrix
