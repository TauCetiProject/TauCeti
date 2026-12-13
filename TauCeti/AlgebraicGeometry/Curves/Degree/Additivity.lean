/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Union
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Finite

/-!
# The degree of a line bundle is the sum of its degrees on the components

Let `X` be a reduced scheme, proper over a field `k`, of dimension at most one; for instance a
proper nodal curve over `k`. The degree of a line bundle `L` on `X` is the sum of its degrees on
the irreducible components of `X`, each taken with its reduced structure:

`deg L = Σ_E deg (L|_E)`

(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_eq_finsum_intersectionNumber`). Here the
degree is the Euler-characteristic degree `χ(L) - χ(𝒪_X)`, and the degree on a component `E` is
the intersection number `(L · E)`, the Euler-characteristic degree of the pullback of `L` to the
reduced closed subscheme on `E`.

This is the additivity of degrees over a closed cover
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_eq_sum_intersectionNumber_vanishingIdeal`),
applied to the cover of `X` by its irreducible components, with its hypotheses discharged: a
proper scheme over `k` is Noetherian, so it has finitely many irreducible components; distinct
components of a Noetherian space of dimension at most one meet in finitely many points
(`TauCeti.finite_inter_of_mem_irreducibleComponents`); and the components are proper over `k`, so
line bundles on them have finite-dimensional cohomology
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`).

A nodal curve over a field is reduced and of dimension at most one, so the formula holds for
every proper at-worst-nodal curve over `k`
(`AtWorstNodalOfRelativeDimensionOne.eulerDegree_eq_finsum_intersectionNumber`).
On two lines meeting in a node, for example, a line bundle of degrees `1` and `0` on the two
lines has degree `1`.

Reducedness cannot be dropped: on a nonreduced curve the degree also counts the multiplicities of
the components, which the reduced components do not see.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_eq_finsum_intersectionNumber`: on a
  reduced proper scheme of dimension at most one over a field, the degree of a line bundle is the
  sum of its degrees on the irreducible components.
* `AtWorstNodalOfRelativeDimensionOne.eulerDegree_eq_finsum_intersectionNumber`: the same formula
  on a proper at-worst-nodal curve over a field.

## References

* [The Stacks Project, Section 33.44, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ):
  degrees of invertible modules on proper curves over a field, and their additivity, with
  multiplicities, over the irreducible components.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

namespace LineBundleClass

/-- **The degree is the sum of the degrees on the components.** On a reduced scheme `X`, proper
over a field `k` and of dimension at most one, the degree of a line-bundle class is the sum of its
degrees on the irreducible components of `X`, each taken with its reduced structure. -/
theorem eulerDegree_eq_finsum_intersectionNumber [IsReduced X] (hX : topologicalKrullDim X ≤ 1)
    (a : LineBundleClass X) :
    eulerDegree k a = ∑ᶠ Z ∈ {Z : Closeds X | (Z : Set X) ∈ irreducibleComponents X},
      intersectionNumber k (vanishingIdeal Z).subschemeι a := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  -- The irreducible components, as closed subsets, form a finite set.
  have hs : {Z : Closeds X | (Z : Set X) ∈ irreducibleComponents X}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.preimage SetLike.coe_injective.injOn
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  rcases isEmpty_or_nonempty X with _ | _
  · -- An empty scheme has no components, and every degree on it vanishes.
    have (Z : Closeds X) : IsEmpty (vanishingIdeal Z).subscheme :=
      ⟨fun y ↦ isEmptyElim ((vanishingIdeal Z).subschemeι y)⟩
    rw [← intersectionNumber_vanishingIdeal_top, intersectionNumber_eq_zero_of_isEmpty,
      Finset.sum_eq_zero fun Z _ ↦ intersectionNumber_eq_zero_of_isEmpty ..]
  obtain ⟨x⟩ := ‹Nonempty X›
  -- The component through a point, as a closed subset.
  let C (x : X) : Closeds X := ⟨irreducibleComponent x, isClosed_irreducibleComponent⟩
  have hC (x : X) : C x ∈ hs.toFinset :=
    hs.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents x)
  refine eulerDegree_eq_sum_intersectionNumber_vanishingIdeal hs.toFinset ⟨C x, hC x⟩ ?_
    (fun Z hZ W hW hZW ↦ ?_) (fun Z _ L i _ ↦ ?_) a
  · -- The components cover `X`.
    refine SetLike.coe_injective ?_
    rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Closeds.coe_top]
    refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion₂.mpr ⟨C y, hC y, ?_⟩
    rw [Function.comp_apply, id_eq, Closeds.coe_mk]
    exact mem_irreducibleComponent
  · -- Distinct components meet in finitely many points.
    rw [Closeds.coe_inf]
    exact finite_inter_of_mem_irreducibleComponents hX (hs.mem_toFinset.mp hZ)
      (hs.mem_toFinset.mp hW) fun h ↦ hZW (SetLike.coe_injective h)
  · -- Each component is proper over `k`, so line bundles on it have finite cohomology.
    have : IsProper ((vanishingIdeal Z).subscheme ↘ Spec (.of k)) := by
      rw [over_eq_subschemeι_comp]
      infer_instance
    exact Scheme.Modules.finite_cohomology_of_isProper k _ i

end LineBundleClass

namespace AtWorstNodalOfRelativeDimensionOne

/-- **The degree on a nodal curve is the sum of the degrees on the components.** On a proper
at-worst-nodal curve `X` over a field `k`, the degree of a line-bundle class is the sum of its
degrees on the irreducible components of `X`, each taken with its reduced structure. -/
theorem eulerDegree_eq_finsum_intersectionNumber
    (h : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (a : LineBundleClass X) :
    LineBundleClass.eulerDegree k a =
      ∑ᶠ Z ∈ {Z : Closeds X | (Z : Set X) ∈ irreducibleComponents X},
        LineBundleClass.intersectionNumber k (vanishingIdeal Z).subschemeι a := by
  have := h.isReduced
  have := h.syntomic
  exact LineBundleClass.eulerDegree_eq_finsum_intersectionNumber k
    ((relativeDimensionLE_iff_of_field (X ↘ Spec (.of k))).mp inferInstance) a

end AtWorstNodalOfRelativeDimensionOne

end TauCeti.AlgebraicGeometry
