/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.BoundaryIntersectionForm
public import TauCeti.LowDimTopology.Plumbing.SpinC

/-!
# The boundary cokernel of a marked plumbing form

The algebraic cokernel of a plumbing graph describes the first homology of a
collared boundary whenever the given oriented four-manifold has vanishing first
homology and its intersection form, in the supplied basis, has the graph matrix.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set Topology

namespace TauCeti.PlumbingGraph

variable {X M N : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] {ι : M → X} {f : N → X}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F N]
  (o : HomologicalOrientation M E 4) (hn : finrank ℝ E = 4) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) (hF : finrank ℝ F + 1 = 4)
  {V : Type} [Fintype V] [DecidableEq V] (G : PlumbingGraph V)
  (b : Basis V ℤ (singularHomologyModule ℤ (ULift.{0} ℤ) X 2))

/-- A marked manifold whose intersection matrix is the plumbing graph matrix has first
boundary homology isomorphic to the graph's intersection cokernel. -/
def intersectionCokernelEquivBoundaryHomologyOne
    (h₁ : IsZero (singularHomologyModule ℤ (ULift.{0} ℤ) X 1))
    (hQ : o.boundaryIntersectionMatrix hn hι hιf hf b = G.intersectionMatrix) :
    G.intersectionCokernel ≃ₗ[ℤ]
      singularHomologyModule ℤ (ULift.{0} ℤ) ↥((range ι)ᶜ : Set X) 1 := by
  change ((V → ℤ) ⧸ G.intersectionMatrix.mulVecLin.range) ≃ₗ[ℤ] _
  rw [← hQ]
  exact o.matrixCokernelEquivBoundaryHomologyOne hn hι hιf hf hF b h₁

end TauCeti.PlumbingGraph
