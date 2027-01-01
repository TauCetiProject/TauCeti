/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Degree

/-!
# Genus and Euler characteristic of geometrically connected schemes

`Scheme.genus_eq_iff_eulerCharBelow_trivial_eq` recovers the genus of a geometrically connected,
geometrically reduced scheme over a field from the degree-`2` Euler characteristic of its
structure sheaf, provided `H¹(X, 𝒪_X)` is finite-dimensional. It requires universal closedness
rather than properness and applies in particular to proper geometric fibres with finite-dimensional
`H¹`.

This extends the comparison in `eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral`.
`Scheme.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected`
identifies the global functions with the constants. Thus `dim H⁰ = 1`, and
`eulerCharBelow_trivial_eq_one_sub_genus_of_surjective` gives the truncated Euler characteristic
`1 - g` when the genus is `g`.

The same identification `dim H⁰(X, 𝒪_X) = 1` gives the Riemann-Roch formula
`deg L = dim H⁰(X, L) - 1 + g` for a line bundle `L` with `H¹(X, L) = 0`
(`InvertibleSheaf.eulerDegree_eq_of_subsingleton`).
-/

public section

open AlgebraicGeometry
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

/-- For a universally closed, geometrically connected and geometrically
reduced scheme over a field `k` with finite-dimensional `H¹(X, 𝒪_X)`, the genus is `g`
exactly when the truncated Euler characteristic `dim H⁰ - dim H¹` is `1 - g`. -/
theorem _root_.AlgebraicGeometry.Scheme.genus_eq_iff_eulerCharBelow_trivial_eq (X : Scheme.{u})
    (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyReduced (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] (g : ℕ) :
    X.genus k = g ↔ Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      1 - (g : ℤ) := by
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (X ↘ Spec (.of k))
  have hconst : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X) :=
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      k).surjective
  have hχ : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      1 - (X.genus k : ℤ) :=
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hconst
  rw [hχ]
  lia

/-- **Riemann-Roch for a line bundle with vanishing first cohomology.** On a universally closed,
geometrically connected and geometrically reduced scheme over a field `k` with finite-dimensional
`H¹(X, 𝒪_X)`, a line bundle `L` with `H¹(X, L) = 0` has degree `dim_k H⁰(X, L) - 1 + g`, where
`g` is the genus. -/
theorem InvertibleSheaf.eulerDegree_eq_of_subsingleton (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyReduced (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L : InvertibleSheaf X) [Subsingleton (Scheme.Modules.Cohomology L.obj 1)] :
    L.eulerDegree k = finrank k (Scheme.Modules.Cohomology L.obj 0) - 1 + X.genus k := by
  have h₁ : finrank k (Scheme.Modules.Cohomology L.obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [L.eulerDegree_eq_finrank_sub k, h₁,
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyReduced_of_geometricallyConnected,
    Scheme.genus_def]
  push_cast
  ring

end TauCeti.AlgebraicGeometry
