/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Constructions
public import TauCeti.Geometry.Manifold.Groupoid.Prod
public import TauCeti.Topology.CategoryTheory.Etale

/-!
# Consequences of proper étaleness

Let `I` and `J` be the object and arrow models of a proper étale Lie groupoid `C`.
If `C` is nonempty, these models have equal dimension
(`TauCeti.IsProperEtaleGroupoid.finrank_eq`).

Source and target are local homeomorphisms
(`TauCeti.IsProperEtaleGroupoid.isLocalHomeomorph_source` and
`TauCeti.IsProperEtaleGroupoid.isLocalHomeomorph_target`). The identity arrows form a clopen
subset of `Quiver.Total C` (`TauCeti.IsProperEtaleGroupoid.isClopen_range_unit`).

There are finitely many arrows between any two objects
(`TauCeti.IsProperEtaleGroupoid.finite_hom`). In particular, the full isotropy group at each
object is finite (`TauCeti.IsProperEtaleGroupoid.finite_aut`).

`TauCeti.IsProperEtaleGroupoid.instProd` registers the product construction
`TauCeti.IsProperEtaleGroupoid.prod` for the product charts on objects and total arrows.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 1.
-/

public section

open CategoryTheory Module
open scoped ContDiff

namespace TauCeti.IsProperEtaleGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [h : IsProperEtaleGroupoid I J C]

section Consequences

variable (I J)
include h

/-- On a nonempty object manifold, the arrow and object models of a proper étale Lie groupoid have
the same dimension. -/
theorem finrank_eq [Nonempty C] : finrank ℝ E' = finrank ℝ E :=
  (IsLieGroupoid.isLocalDiffeomorph_source_iff_finrank_eq I J C).mp h.isLocalDiffeomorph_source

/-- The source map of a proper étale Lie groupoid is a local homeomorphism. -/
theorem isLocalHomeomorph_source :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) :=
  h.isLocalDiffeomorph_source.isLocalHomeomorph

/-- The target map of a proper étale Lie groupoid is a local homeomorphism. -/
theorem isLocalHomeomorph_target :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) :=
  h.isLocalDiffeomorph_target.isLocalHomeomorph

/-- The identity arrows of a proper étale Lie groupoid form a clopen subset of the arrows. -/
theorem isClopen_range_unit :
    IsClopen (Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  have := h.t2Space_arrows
  TauCeti.isClopen_range_unit h.contMDiff_unit.continuous h.isLocalHomeomorph_source

/-- A proper étale Lie groupoid has finitely many arrows between any two objects. -/
theorem finite_hom (x y : C) : Finite (x ⟶ y) :=
  finite_hom_of_proper_source_target h.isProperMap_source_target h.isLocalHomeomorph_source x y

/-- Every isotropy group of a proper étale Lie groupoid is finite. -/
theorem finite_aut (x : C) : Finite (Aut x) :=
  finite_aut_of_proper_source_target h.isProperMap_source_target h.isLocalHomeomorph_source x

end Consequences

/-! ### Products -/

variable {F G F' G' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsProperEtaleGroupoid I' J' D]

/-- The product of two proper étale Lie groupoids is proper étale. -/
instance instProd : IsProperEtaleGroupoid (I.prod I') (J.prod J') (C × D) :=
  IsProperEtaleGroupoid.prod J J' I I'

end TauCeti.IsProperEtaleGroupoid
