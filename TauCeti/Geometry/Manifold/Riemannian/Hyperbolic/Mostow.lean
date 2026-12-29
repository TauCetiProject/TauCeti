/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Isometry

/-!
# Mostow rigidity for hyperbolic metrics

This file records, as a proposition and without proof, the consequence of Mostow rigidity for two
hyperbolic metrics on one closed manifold of dimension at least three: they are isometric.

Mostow's theorem says more. It compares two closed hyperbolic manifolds, and turns every homotopy
equivalence between them into an isometry homotopic to it. The proposition here starts from one
smooth manifold, and does not say which homotopy class the isometry lies in. The resulting relation
supports comparing the total volumes carried by different hyperbolic metrics.

The theorem is Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Theorem 11.8.5, of which
the proposition here is a special case.
-/

public section

open Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

universe uE uH uM

namespace TauCeti

variable {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric-level conclusion of Mostow rigidity for one fixed manifold and dimension.

The predicate asserts that every pair of bundled hyperbolic metrics on a closed, connected,
boundaryless manifold of real dimension at least three is related by a bundled isometry. -/
def IsMostowRigid : Prop :=
  ∀ [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M],
    3 ≤ Module.finrank ℝ E →
      ∀ (g g' : HyperbolicMetric (I := I) (M := M)),
        Nonempty (HyperbolicMetric.Isometry g g')

/-- A fixed-manifold Mostow-rigidity predicate is equivalent to its characteristic statement. -/
theorem isMostowRigid_iff :
    IsMostowRigid (I := I) (M := M) ↔
      ∀ [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M],
        3 ≤ Module.finrank ℝ E →
          ∀ (g g' : HyperbolicMetric (I := I) (M := M)),
            Nonempty (HyperbolicMetric.Isometry g g') := by
  rfl

/-- Introduce fixed-manifold Mostow rigidity from its characteristic statement. -/
theorem isMostowRigid_of
    (h : ∀ [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M],
      3 ≤ Module.finrank ℝ E →
        ∀ (g g' : HyperbolicMetric (I := I) (M := M)),
          Nonempty (HyperbolicMetric.Isometry g g')) :
    IsMostowRigid (I := I) (M := M) := by
  exact h

/-- Extract the isometry conclusion from a fixed-manifold Mostow-rigidity hypothesis. -/
theorem IsMostowRigid.isometry [BoundarylessManifold I M] [CompactSpace M] [ConnectedSpace M]
    (h : IsMostowRigid (I := I) (M := M)) {hdim : 3 ≤ Module.finrank ℝ E}
    (g g' : HyperbolicMetric (I := I) (M := M)) :
    Nonempty (HyperbolicMetric.Isometry g g') := by
  exact h hdim g g'

/-- **Mostow rigidity for two metrics on one manifold**: on every closed connected manifold of
dimension at least three any two hyperbolic metrics are isometric. This is a consequence of Mostow's
theorem, which moreover compares two homotopy equivalent manifolds and gives an isometry in the
homotopy class of a given homotopy equivalence. It is recorded as a proposition, not proved. -/
def MostowRigidity : Prop :=
  ∀ {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M],
    IsMostowRigid (I := I) (M := M)

/-- Specialize the universal Mostow-rigidity statement to one manifold. -/
theorem MostowRigidity.isMostowRigid (h : MostowRigidity.{uE, uH, uM}) :
    IsMostowRigid (I := I) (M := M) := by
  exact h (E := E) (H := H) (M := M) (I := I)

end TauCeti
