/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Orientation.Quotient

/-!
# Degree of an orbit projection

The degree of a proper smooth orbit projection to a connected quotient equals the
group order when the quotient carries the descended orientation. The proof uses
`degree_eq_ncard_of_isOrientationPreservingAt` and the identification of a fiber
with the group by Mathlib's `IsQuotientCoveringMap.fiberEquivGroup`.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [LocallyCompactSpace M] [Group G] [MulAction G M]
  [ContMDiffConstSMul I ∞ G M] [ProperlyDiscontinuousSMul G M]
  [ContinuousConstSMul G M] [IsCancelSMul G M]

local notation "π" => Quotient.mk (MulAction.orbitRel G M)

variable [BoundarylessManifold I (MulAction.orbitRel.Quotient G M)]
  [ConnectedSpace (MulAction.orbitRel.Quotient G M)]
  [SigmaCompactSpace (MulAction.orbitRel.Quotient G M)]

/-- The proper smooth projection of a free, properly discontinuous action has degree equal to
the group order with respect to the orientation descended from the source. -/
theorem degree_quotientMk {k : ℕ} (o : Orientation I M (Fin k))
    (ho : ∀ (g : G) x, IsOrientationPreservingAt o o (g • ·) x) (hp : IsProperMap π) :
    degree o (o.quotient ho) π = Nat.card G := by
  have hπ : IsLocalDiffeomorph I I ∞ π := isLocalDiffeomorph_quotientMk
  obtain ⟨y⟩ : Nonempty (MulAction.orbitRel.Quotient G M) := inferInstance
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [degree_eq_ncard_of_isOrientationPreservingAt o _ hπ.contMDiff hp (y := π x)
    (fun z _ ↦ o.isOrientationPreservingAt_quotientMk ho z), ← Nat.card_coe_set_eq]
  have hcover := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)
  exact congrArg Nat.cast (Nat.card_congr (hcover.fiberEquivGroup ⟨x, rfl⟩))

end TauCeti.Manifold.Orientation
