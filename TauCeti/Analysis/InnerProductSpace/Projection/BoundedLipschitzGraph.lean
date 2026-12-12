/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.LipschitzGraph
import TauCeti.Analysis.Normed.Module.BoundedLipschitzExtension

/-!
# Bounded extension of the height of a Lipschitz graph

Extending the height and retracting it radially preserves its values on the
graph and bounds the entire extension by the given normal ball.
This is the bounded counterpart of
`TauCeti.IsOrthogonalLipschitzGraph.exists_lipschitz_extension`, using
`LipschitzOnWith.extend_bounded_finite_dimension` and its factor-two estimate from
`TauCeti.lipschitzWith_centeredRadialRetraction`.
-/

public noncomputable section

open Metric Set
open scoped NNReal

namespace TauCeti

/-- A Lipschitz graph whose selected heights lie in a fixed normal ball has an
extension with values in that same ball. -/
theorem IsOrthogonalLipschitzGraph.exists_bounded_lipschitz_extension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Submodule ℝ E} [S.HasOrthogonalProjection] [FiniteDimensional ℝ Sᗮ]
    {A : Set E} {L : ℝ≥0} (hA : IsOrthogonalLipschitzGraph S A L)
    (c : Sᗮ) {q : ℝ} (hq : 0 ≤ q)
    (hheight : ∀ z ∈ A, dist (Sᗮ.orthogonalProjectionOnto z) c ≤ q) :
    ∃ u : S → Sᗮ, LipschitzWith (2 * (lipschitzExtensionConstant Sᗮ * L)) u ∧
      (∀ y, dist (u y) c ≤ q) ∧ ∀ z ∈ A, u (S.orthogonalProjectionOnto z) =
        Sᗮ.orthogonalProjectionOnto z := by
  have hball : MapsTo (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A)
      (closedBall c q) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [S.orthogonalGraphHeight_orthogonalProjectionOnto hA.injOn_orthogonalProjectionOnto hz]
    exact hheight z hz
  obtain ⟨u, hu, he, hb⟩ :=
    hA.lipschitzOnWith_orthogonalGraphHeight.extend_bounded_finite_dimension hq hball
  refine ⟨u, hu, fun y ↦ mem_closedBall.mp (hb (mem_univ y)), ?_⟩
  intro z hz
  exact (he (mem_image_of_mem _ hz)).trans
    (S.orthogonalGraphHeight_orthogonalProjectionOnto hA.injOn_orthogonalProjectionOnto hz)

end TauCeti
