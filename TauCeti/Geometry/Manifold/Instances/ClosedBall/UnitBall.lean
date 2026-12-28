/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# The inclusion of the open unit ball into the closed ball

The inclusion preserves the underlying vector. For the standard manifold structure on the
closed unit ball it is an analytic local diffeomorphism at every point of the open ball.
-/

public section

open Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The inclusion of the open unit ball into the closed unit ball. -/
def unitBallToClosedBall (x : unitBallOpens E) : closedBall (0 : E) 1 :=
  Set.inclusion (unitBallOpens_subset_closedBall E) x

/-- The inclusion preserves the ambient vector. -/
@[simp]
theorem coe_unitBallToClosedBall (x : unitBallOpens E) :
    (unitBallToClosedBall x : E) = x := (rfl)

/-- The open unit ball is an open subset of the closed unit ball. -/
theorem isOpenEmbedding_unitBallToClosedBall : IsOpenEmbedding (unitBallToClosedBall (E := E)) := by
  exact IsOpenEmbedding.inclusion (unitBallOpens_subset_closedBall E)
    ((unitBallOpens E).isOpen.preimage continuous_subtypeVal)

variable {n : ℕ} [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)]

/-- The open unit ball includes analytically into the closed unit ball as a local
diffeomorphism. -/
theorem isLocalDiffeomorph_unitBallToClosedBall :
    IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) ω (unitBallToClosedBall (E := E)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hf : ContMDiff 𝓘(ℝ, E) (𝓡∂ (n + 1)) ω unitBallToClosedBall :=
    contMDiff_iff_comp_subtypeVal_closedBall.2 contMDiff_subtypeVal
  intro x
  refine isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ
    (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) ?_ ?_
  · exact injective_mfderiv_of_injective_mfderiv_comp (f := unitBallToClosedBall)
      (g := (Subtype.val : closedBall (0 : E) 1 → E))
      ((contMDiff_subtypeVal_closedBall (n := n + 1) (k := ω) (E := E)).contMDiffAt
        (x := unitBallToClosedBall x) |>.mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp))
      (bijective_mfderiv_subtype_val (I := 𝓘(ℝ, E)) x).injective
  · simpa using (Fact.out : Module.finrank ℝ E = n + 1)

end TauCeti
