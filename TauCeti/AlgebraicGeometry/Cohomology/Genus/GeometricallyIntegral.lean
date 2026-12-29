/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Trivial

/-!
# The structure sheaf of a geometrically integral scheme

On a scheme `X` universally closed and geometrically integral over a field `k`, every global
function is constant (`Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral`), even
when `X` has no `k`-rational point. The results of `TauCeti.AlgebraicGeometry.Cohomology.Genus`
for schemes whose global functions are constants therefore give `dim_k H⁰(X, 𝒪_X) = 1` and
`χ(𝒪_X) = 1 - g`, where `χ` is the truncation `dim H⁰ - dim H¹` and `g` is the genus.

These statements are kept apart from `TauCeti.AlgebraicGeometry.Cohomology.Genus` so that its
importers do not also import the geometric-integrality theory of global sections.

## Main results

* `TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral`:
  `dim_k H⁰(X, 𝒪_X) = 1`;
* `TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral`:
  `χ(𝒪_X) = 1 - g`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.finrank_cohomology_zero_eq_one_of_mk_eq_one`:
  a line bundle of trivial class has one-dimensional global sections;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_of_subsingleton`: the Riemann-Roch
  formula `deg L = h⁰(L) - 1 + g` for a line bundle `L` with vanishing first cohomology.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.5.3 (the arithmetic genus).
* The Stacks Project, Section 33.9, *Geometrically integral schemes*.
-/

public section

open AlgebraicGeometry CategoryTheory
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [UniversallyClosed (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- **The constants are exact.** On a universally closed geometrically integral scheme over a
field `k`, `H⁰(X, 𝒪_X)` is one-dimensional over `k`. No rational point is needed. -/
theorem finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral :
    finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  exact finrank_cohomology_zero_trivial_eq_one_of_surjective k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective

/-- On a universally closed geometrically integral scheme over a field `k` with
finite-dimensional `H¹(X, 𝒪_X)`, `χ(𝒪_X) = 1 - g`, where `χ` is the truncation
`dim H⁰ - dim H¹` and `g` is the genus. No rational point is needed. -/
theorem eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - X.genus k := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  exact eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective

/-- A trivial line bundle on a geometrically integral scheme universally closed over a field has
a one-dimensional space of global sections. -/
theorem InvertibleSheaf.finrank_cohomology_zero_eq_one_of_mk_eq_one (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk L = 1) : finrank k (Scheme.Modules.Cohomology L.obj 0) = 1 := by
  have h : LineBundleClass.mk L = LineBundleClass.mk (InvertibleSheaf.trivial X) := by
    simpa only [LineBundleClass.mk_trivial] using hL
  obtain ⟨i⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  rw [Scheme.Modules.finrank_cohomology_congr k i 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k

/-- **Riemann-Roch for a line bundle with vanishing first cohomology.** On a universally closed
geometrically integral scheme over a field `k` with finite-dimensional `H¹(X, 𝒪_X)`, a line bundle
`L` with `H¹(X, L) = 0` has degree `dim_k H⁰(X, L) - 1 + g`, where `g` is the genus. -/
theorem InvertibleSheaf.eulerDegree_eq_of_subsingleton
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L : InvertibleSheaf X) [Subsingleton (Scheme.Modules.Cohomology L.obj 1)] :
    L.eulerDegree k = finrank k (Scheme.Modules.Cohomology L.obj 0) - 1 + X.genus k := by
  have h₁ : finrank k (Scheme.Modules.Cohomology L.obj 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [L.eulerDegree_eq_finrank_sub k, h₁,
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral, Scheme.genus_def]
  push_cast
  ring

end TauCeti.AlgebraicGeometry
