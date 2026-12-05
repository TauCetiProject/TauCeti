/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Normed.Operator.NormedSpace

/-!
# The continuous bilinear Gram operator

Two continuous endomorphisms of a real inner product space induce a bilinear form by pairing
their values. This construction has operator norm at most one as a bilinear map in the two
operators.
-/

public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace TauCeti.OperatorNorm

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The continuous bilinear operator that pairs the values of two endomorphisms. -/
def innerProductGramForm := precompL X (precompR X (innerSL ℝ (E := X)))

/-- Evaluating the Gram operator on two maps gives the inner product pulled back by them. -/
@[simp]
theorem innerProductGramForm_apply (A B : X →L[ℝ] X) :
    innerProductGramForm A B = (innerSL ℝ).bilinearComp A B := by
  ext u v
  simp only [innerProductGramForm, precompL_apply, precompR_apply, compL_apply, comp_apply,
    bilinearComp_apply]

/-- The operator norm of the bilinear Gram construction is at most one. -/
theorem norm_innerProductGramForm_le :
    @Norm.norm _ ContinuousLinearMap.hasOpNorm (innerProductGramForm (X := X)) ≤ 1 := by
  let R : X →L[ℝ] (X →L[ℝ] X) →L[ℝ] X →L[ℝ] ℝ := precompR X (innerSL ℝ)
  exact (norm_precompL_le X R).trans ((norm_precompR_le X (innerSL ℝ)).trans
    (norm_innerSL_le ℝ))

end TauCeti
