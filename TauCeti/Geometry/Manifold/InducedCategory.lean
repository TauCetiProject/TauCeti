/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Functor
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Topology.CategoryTheory.InducedCategory

/-!
# Manifold charts on pullback groupoids

Let `D` be a category whose objects and total arrows are manifolds, and let `f : M → D` be a map
from a manifold `M`. The pullback groupoid `CategoryTheory.InducedCategory D f` has objects `M`
and arrows `x ⟶ y` the arrows `f x ⟶ f y` of `D`; its topology is described in
`TauCeti.Topology.CategoryTheory.InducedCategory`. This file gives it manifold charts.

Its objects carry the charts of `M`, so the induced functor is `f` on objects. When the induced
functor is a local homeomorphism on total arrows, as it is for a local homeomorphism `f` into an
étale groupoid (`CategoryTheory.InducedCategory.isLocalHomeomorph_mapTotal_inducedFunctor`), the
total arrows carry the charts of the total arrows of `D` pulled back along it
(`CategoryTheory.InducedCategory.totalChartedSpace`). With these charts the induced functor is a
local diffeomorphism on total arrows
(`CategoryTheory.InducedCategory.isLocalDiffeomorph_mapTotal_inducedFunctor`), and it is a `C^n`
functor as soon as `f` is `C^n` (`CategoryTheory.InducedCategory.isContMDiff_inducedFunctor`).

Pulling back along the disjoint union of a family of charts gives the groupoid presented by those
charts, with every arrow of `D` between chart points retained, including isotropy acting
trivially. Its proper étale structure is in `TauCeti.Geometry.Manifold.Etale.Proper.Pullback`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {M D : Type*} [Category D] (f : M → D) [TopologicalSpace M] [ChartedSpace H M]

/-- The objects of the pullback along `f : M → D` carry the charts of `M`. -/
instance instChartedSpace : ChartedSpace H (InducedCategory D f) :=
  inferInstanceAs (ChartedSpace H M)

/-- The objects of the pullback along `f` form a `C^n` manifold when `M` does. -/
instance instIsManifold [IsManifold I n M] : IsManifold I n (InducedCategory D f) :=
  inferInstanceAs (IsManifold I n M)

variable [TopologicalSpace (Quiver.Total D)] [ChartedSpace H' (Quiver.Total D)]

/-- When the induced functor of the pullback along `f` is a local homeomorphism on total arrows,
the total arrows of the pullback carry the charts of the total arrows of `D` pulled back along
it. -/
abbrev totalChartedSpace (hF : IsLocalHomeomorph (inducedFunctor f).toPrefunctor.mapTotal) :
    ChartedSpace H' (Quiver.Total (InducedCategory D f)) :=
  hF.chartedSpaceComap

variable {f}

/-- The total arrows of the pullback form a `C^n` manifold when those of `D` do. -/
theorem isManifold_total (hF : IsLocalHomeomorph (inducedFunctor f).toPrefunctor.mapTotal)
    [IsManifold J n (Quiver.Total D)] :
    letI := totalChartedSpace (H' := H') f hF
    IsManifold J n (Quiver.Total (InducedCategory D f)) :=
  hF.isManifold_chartedSpaceComap

variable (J n) in
/-- With the pulled-back charts, the induced functor is a `C^n` local diffeomorphism on total
arrows. -/
theorem isLocalDiffeomorph_mapTotal_inducedFunctor
    (hF : IsLocalHomeomorph (inducedFunctor f).toPrefunctor.mapTotal) :
    letI := totalChartedSpace (H' := H') f hF
    IsLocalDiffeomorph J J n (inducedFunctor f).toPrefunctor.mapTotal :=
  hF.isLocalDiffeomorph_chartedSpaceComap

variable {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners 𝕜 E₀ H₀} [TopologicalSpace D] [ChartedSpace H₀ D]

/-- The induced functor of the pullback along a `C^n` map `f` is a `C^n` functor: it is `f` on
objects and a local diffeomorphism on total arrows. -/
theorem isContMDiff_inducedFunctor (hf : ContMDiff I I₀ n f)
    (hF : IsLocalHomeomorph (inducedFunctor f).toPrefunctor.mapTotal) :
    letI := totalChartedSpace (H' := H') f hF
    (inducedFunctor f).IsContMDiff I I₀ J J n :=
  letI := totalChartedSpace (H' := H') f hF
  ⟨hf, (isLocalDiffeomorph_mapTotal_inducedFunctor J n hF).contMDiff⟩

end CategoryTheory.InducedCategory
