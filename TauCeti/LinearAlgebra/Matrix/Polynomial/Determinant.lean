/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.LinearAlgebra.Matrix.Determinant.KernelDivisibility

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

end Matrix
