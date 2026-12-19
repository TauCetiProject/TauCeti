/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Signature of a family of real bilinear forms

For a family of symmetric nondegenerate real bilinear forms on a fixed vector space,
assume each evaluation at a pair of vectors is continuous on a preconnected parameter set.
Then both inertia indices (`IsPreconnected.sigNeg_eq` and `IsPreconnected.sigPos_eq`) and
their difference (`IsPreconnected.sigPos_sub_sigNeg_eq`) are constant there.

This extends `ContinuousLinearMap.sigNeg_toBilinForm_eq_of_isPreconnected` to algebraic
bilinear forms without choosing a topology on the vector space in the statement.
Negating the family exchanges the two indices. In infinite dimension both indices
are zero by convention.
-/

public section

namespace IsPreconnected

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] {s : Set X}
    (hs : IsPreconnected s) {B : X → LinearMap.BilinForm ℝ E}
    (hc : ∀ u v, ContinuousOn (fun t ↦ B t u v) s)
    (hsymm : ∀ t ∈ s, (B t).IsSymm) (hnd : ∀ t ∈ s, (B t).Nondegenerate)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s)

include hs hc hsymm hnd hx hy

/-- The negative index of a pointwise continuous family of symmetric nondegenerate
real bilinear forms is constant on a preconnected set. -/
theorem sigNeg_eq :
    sigNeg (B x).toQuadraticMap = sigNeg (B y).toQuadraticMap := by
  by_cases hE : FiniteDimensional ℝ E
  case neg => simp [QuadraticForm.sigNeg_eq_zero_of_not_finite _ hE]
  -- A coordinate norm lets us apply the negative-index theorem for continuous bilinear maps.
  let e := (Module.finBasis ℝ E).equivFun
  let := NormedAddCommGroup.induced _ _ e e.injective
  let := NormedSpace.induced ℝ _ _ e
  have hcont : ContinuousOn (fun t ↦ (B t).toContinuousBilinearMap) s := by
    simpa only [continuousOn_clm_apply, LinearMap.toContinuousBilinearMap_apply] using hc
  have h := ContinuousLinearMap.sigNeg_toBilinForm_eq_of_isPreconnected hs hcont
    (x := x) (y := y)
  simp only [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap] at h
  exact h hsymm hnd hx hy

/-- The positive index of a pointwise continuous family of symmetric nondegenerate
real bilinear forms is constant on a preconnected set. -/
theorem sigPos_eq :
    sigPos (B x).toQuadraticMap = sigPos (B y).toQuadraticMap := by
  simpa only [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] using
    hs.sigNeg_eq (B := fun t ↦ -B t)
      (fun u v ↦ by simpa only [LinearMap.neg_apply, Pi.neg_def] using (hc u v).neg)
      (fun t ht ↦ (hsymm t ht).neg)
      (fun t ht ↦ TauCeti.BilinForm.nondegenerate_neg_iff.mpr (hnd t ht)) hx hy

/-- On a preconnected parameter set, a pointwise continuous family of symmetric
nondegenerate real bilinear forms has constant signature. -/
theorem sigPos_sub_sigNeg_eq :
    (sigPos (B x).toQuadraticMap : ℤ) - sigNeg (B x).toQuadraticMap =
      (sigPos (B y).toQuadraticMap : ℤ) - sigNeg (B y).toQuadraticMap := by
  rw [hs.sigPos_eq hc hsymm hnd hx hy, hs.sigNeg_eq hc hsymm hnd hx hy]

end IsPreconnected
