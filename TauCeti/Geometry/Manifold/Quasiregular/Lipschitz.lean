/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.Lipschitz

/-!
# Quasiregularity of locally Lipschitz maps

For maps locally Lipschitz in charts the only analytic condition left to check is the signed
distortion inequality for the classical differential almost everywhere. In particular, when
the interiors of smooth pieces cover almost every point, this criterion allows the
inequality to be checked there once local Lipschitz continuity across the boundaries is known.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, (1.1) and Appendix B, Proposition B.1.
-/

public section

open Bundle MeasureTheory
open scoped Manifold

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)} {K : ℝ} {f : M → N}

/-- A map locally Lipschitz in charts is `K`-quasiregular exactly when `K ≥ 1` and
`‖df‖ⁿ ≤ K J(df)` holds almost everywhere for its classical differential. -/
theorem IsLocallyLipschitzMap.isKQuasiregularMap_iff (hf : IsLocallyLipschitzMap I J f) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ‖mfderiv I J f x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian
        (oN.orientationAt (f x)) (mfderiv I J f x).toLinearMap := by
  rw [TauCeti.isKQuasiregularMap_iff hf.hasWeakMFDerivMap_mfderiv, and_iff_right hf.isSobolevMap]

end TauCeti
