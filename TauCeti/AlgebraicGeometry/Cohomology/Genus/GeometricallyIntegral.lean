/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic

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
  a line bundle of trivial class has one-dimensional global sections.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_iff_finrank_cohomology_zero_pos`:
  a line bundle is trivial exactly when it and its dual both have nonzero global sections.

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

/-- **Triviality is detected by `H⁰` of a line bundle and of its dual.** On a geometrically
integral scheme universally closed over a field `k`, a line bundle `L` is trivial exactly when
both `H⁰(X, L)` and `H⁰(X, L⁻¹)` are nonzero. -/
theorem InvertibleSheaf.mk_eq_one_iff_finrank_cohomology_zero_pos (L : InvertibleSheaf X) :
    LineBundleClass.mk L = 1 ↔ 0 < finrank k (Scheme.Modules.Cohomology L.obj 0) ∧
      0 < finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.dual L).obj 0) := by
  refine ⟨fun hL ↦ ⟨?_, ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  · rw [L.finrank_cohomology_zero_eq_one_of_mk_eq_one k hL]
    exact one_pos
  · rw [(InvertibleSheaf.dual L).finrank_cohomology_zero_eq_one_of_mk_eq_one k
      (by rw [← LineBundleClass.inv_mk, hL, inv_one])]
    exact one_pos
  · have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
    have := Module.nontrivial_of_finrank_pos h
    have := Module.nontrivial_of_finrank_pos h'
    have : Nontrivial Γ(L.obj, ⊤) := (Scheme.Modules.cohomologyZeroEquiv L.obj).symm.nontrivial
    have : Nontrivial Γ((InvertibleSheaf.dual L).obj, ⊤) :=
      (Scheme.Modules.cohomologyZeroEquiv _).symm.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : Γ(L.obj, ⊤))
    obtain ⟨t, ht⟩ := exists_ne (0 : Γ((InvertibleSheaf.dual L).obj, ⊤))
    exact L.mk_eq_one_of_ne_zero_of_ne_zero (isField_of_universallyClosed k (X ↘ Spec (.of k)))
      hs ht

end TauCeti.AlgebraicGeometry
