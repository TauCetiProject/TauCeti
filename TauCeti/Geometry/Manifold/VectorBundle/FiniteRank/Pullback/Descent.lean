/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Pullback.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Descent

/-!
# Regularity of bundle maps descended along local diffeomorphisms

Let `p : C(X, Y)` be a `C^n` local diffeomorphism which is a quotient map, for instance the orbit
projection of a free properly discontinuous action by `C^n` maps
(`TauCeti.isLocalDiffeomorph_quotientMk`). A bundle map `a : A.pullback p ⟶ D.pullback p` between
pullbacks of finite-rank cores whose fibre maps factor through `p` descends to a bundle map
`FiniteRankBundleCore.descendMap hp a ha : A ⟶ D`
(`TauCeti.Topology.VectorBundle.FiniteRank.Descent`). This file shows that, for `m ≤ n`, the
descended map is `C^m` on total spaces exactly when `a` is
(`IsLocalDiffeomorph.contMDiff_totalSpaceMap_descendMap_iff`). Over complex models with
`m = n = ∞`, holomorphic bundle maps between the pullbacks descend to holomorphic bundle maps.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 21.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §2.2.
-/

public section

open Bundle CategoryTheory Function Topology
open scoped Manifold

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : WithTop ℕ∞}
  {EX : Type*} {HX : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} {HY : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] [TopologicalSpace HY]
  {IY : ModelWithCorners 𝕜 EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- Along a `C^n` local diffeomorphism `p` which is a quotient map, and for `m ≤ n`, the descent
of a bundle map between pullbacks along `p` is `C^m` on total spaces exactly when the bundle map
upstairs is. -/
theorem _root_.IsLocalDiffeomorph.contMDiff_totalSpaceMap_descendMap_iff {p : C(X, Y)}
    (hf : IsLocalDiffeomorph IX IY n p) (hp : IsQuotientMap p) (hm : m ≤ n)
    {A D : FiniteRankBundleCore 𝕜 Y} (a : A.pullback p ⟶ D.pullback p)
    (ha : FactorsThrough a.fiberMap p) :
    ContMDiff (IY.prod 𝓘(𝕜, Fin A.rank → 𝕜)) (IY.prod 𝓘(𝕜, Fin D.rank → 𝕜)) m
        (descendMap hp a ha).totalSpaceMap ↔
      ContMDiff (IX.prod 𝓘(𝕜, Fin (A.pullback p).rank → 𝕜))
        (IX.prod 𝓘(𝕜, Fin (D.pullback p).rank → 𝕜)) m a.totalSpaceMap := by
  rw [← hf.contMDiff_totalSpaceMap_pullbackMap_iff hp.surjective hm, pullbackMap_descendMap]

end TauCeti.FiniteRankBundleCore
