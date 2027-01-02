/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Existence of torsion-free connections

Every σ-compact Hausdorff smooth manifold has a smooth torsion-free connection on its tangent bundle
(`CovariantDerivative.exists_contMDiffCovariantDerivative_isTorsionFree`): the Levi-Civita
connection of any Riemannian metric. Constructions that need a torsion-free connection, but do not
depend on which one, such as the index of a linearized operator along a map into the manifold, can
use this without choosing a metric.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Proposition 2.4 (existence of
  metrics) and Theorem 5.10 (the Levi-Civita connection).
-/

public section

open Bundle
open scoped Manifold

namespace CovariantDerivative

/-- **Existence of torsion-free connections.** The tangent bundle of a σ-compact Hausdorff smooth
manifold has a smooth torsion-free connection. -/
theorem exists_contMDiffCovariantDerivative_isTorsionFree {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E G) (M : Type*) [TopologicalSpace M] [ChartedSpace G M]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M] :
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      cov.ContMDiffCovariantDerivative (⊤ : ℕ∞) ∧ cov.IsTorsionFree := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨leviCivitaConnection I M, inferInstance, (isTorsionFree_iff_torsion_eq_zero _).2
    (torsion_leviCivitaConnection_eq_zero I)⟩

end CovariantDerivative
