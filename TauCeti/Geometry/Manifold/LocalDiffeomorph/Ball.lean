/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus


/-!
# Local diffeomorphisms onto open balls

The radial parametrization `OpenPartialHomeomorph.univBall` is a local diffeomorphism onto its
open-ball subtype.
-/

public section

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial parametrization is a local diffeomorphism into its open-ball codomain. -/
theorem isLocalDiffeomorph_univBallToOpenBall {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (univBallToOpenBall (E := E) hr) := by
  have hΘ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (OpenPartialHomeomorph.univBall (0 : E) r) := by
    intro x
    exact OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn (n := ∞)
      (OpenPartialHomeomorph.univBall (0 : E) r)
      ((contMDiffOn_iff_contDiffOn (n := ∞)).2 OpenPartialHomeomorph.contDiff_univBall.contDiffOn)
      (by rw [OpenPartialHomeomorph.univBall_target (0 : E) hr]
          exact (contMDiffOn_iff_contDiffOn (n := ∞)).2
            OpenPartialHomeomorph.contDiffOn_univBall_symm)
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ x)
  intro x
  apply IsLocalDiffeomorphAt.of_comp_left (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    (K := 𝓘(ℝ, E)) (f := (Subtype.val : ballOpens E r → E))
    (e := univBallToOpenBall hr)
  · simpa only [Function.comp_def, coe_univBallToOpenBall] using hΘ x
  · exact TauCeti.isLocalDiffeomorph_subtype_val _
  · exact (isEmbedding_univBallToOpenBall hr).continuous.continuousAt


end TauCeti
