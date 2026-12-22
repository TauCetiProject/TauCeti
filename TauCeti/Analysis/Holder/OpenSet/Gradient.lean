/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Holder.OpenSet.Comp.Left
public import TauCeti.Analysis.Holder.OpenSet.FDeriv

/-!
# The gradient on the Hölder space of an open set

The gradient of a scalar function on a real inner product space is obtained by applying the
inverse Riesz isometry to its Fréchet derivative. On an open set this yields a continuous
linear map from `C^{k+1,α}` to vector-valued `C^{k,α}`.
-/

public noncomputable section

open InnerProductSpace TopologicalSpace
open scoped NNReal Gradient

namespace TauCeti.CkHolderSpaceOn

variable {k : ℕ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {Ω : Opens E}

variable (k α Ω) in
/-- The gradient as a continuous linear map between Hölder spaces. -/
def gradientL : CkHolderSpaceOn (k + 1) α Ω ℝ →L[ℝ] CkHolderSpaceOn k α Ω E :=
  compLeftL (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L fderivL k α Ω ℝ

/-- In the domain the gradient agrees pointwise with the gradient of the extension. -/
@[simp]
theorem gradientL_apply (u : CkHolderSpaceOn (k + 1) α Ω ℝ) (x : Ω) :
    gradientL k α Ω u x = ∇ u.extend x := by
  simp only [gradientL, ContinuousLinearMap.comp_apply, compLeftL_apply, fderivL_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, gradient]

end TauCeti.CkHolderSpaceOn
