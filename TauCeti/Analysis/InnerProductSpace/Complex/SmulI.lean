/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Multiplication by `i` is skew-adjoint

On a complex inner product space with a real inner product for the same norm, such as the real part
of the complex one (`InnerProductSpace.rclikeToReal`), multiplication by `i`, as the real continuous
linear equivalence `Complex.smulIEquiv`, is skew-adjoint for the real inner product
(`Complex.real_inner_smulIEquiv_left`).
-/

public section

namespace Complex

/-- On a space carrying both a complex and a real inner product for the same norm, multiplication
by `i` is skew-adjoint for the real inner product: `⟪i x, y⟫ = -⟪x, i y⟫`. -/
theorem real_inner_smulIEquiv_left {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [InnerProductSpace ℝ E] [IsScalarTower ℝ ℂ E] (x y : E) :
    inner ℝ (smulIEquiv E x) y = -inner ℝ x (smulIEquiv E y) := by
  rw [smulIEquiv_apply, smulIEquiv_apply]
  exact TauCeti.real_inner_I_smul_left (TauCeti.real_inner_smul_smul_of_norm_eq_one norm_I) x y

end Complex
