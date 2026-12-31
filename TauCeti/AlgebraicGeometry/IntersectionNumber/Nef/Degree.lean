/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Component
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# The degree of a nef class

Nefness of a line-bundle class on a scheme `X` over a field is tested on the integral curves in `X`.
If `X` is proper of dimension at most one, possibly reducible or nonreduced, the component formula
writes the degree of the class as a sum of its degrees on the one-dimensional components of `X` with
nonnegative weights. So a nef class has nonnegative degree on `X`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsNef.eulerDegree_nonneg`: a nef class on a proper
  scheme of dimension at most one over a field has nonnegative degree.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- **A nef class has nonnegative degree on a scheme of dimension at most one.** The scheme is
proper over the field `k`; it may be reducible or nonreduced. The degree is the sum of the degrees
on the one-dimensional components, weighted by the lengths of the local rings at their generic
points. -/
theorem IsNef.eulerDegree_nonneg {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) {a : LineBundleClass X}
    (ha : IsNef k (X ↘ Spec (.of k)) a) : 0 ≤ eulerDegree k a := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hcomp := eulerIntersectionNumber_eq_finsum_genericPoints k (ι := Unit) (by simpa using hX)
    fun _ ↦ a
  rw [eulerIntersectionNumber_eq_eulerDegree k hX] at hcomp
  rw [hcomp]
  refine finsum_nonneg fun ξ ↦ finsum_nonneg fun hξ ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩
  have hdim : topologicalKrullDim I.subscheme = 1 := by
    rw [I.topologicalKrullDim_subscheme, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    simpa using hξ.2
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [← comp_over I.subschemeι (Spec (.of k))]
    infer_instance
  have : CompactSpace I.subscheme := I.subschemeι.isClosedEmbedding.compactSpace
  have : QuasiSeparatedSpace I.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (I.subscheme ↘ Spec (.of k))
  rw [eulerIntersectionNumber_eq_eulerDegree (X := I.subscheme) k hdim.le, ← intersectionNumber_def]
  exact ha.intersectionNumber_nonneg I.subschemeι (comp_over I.subschemeι (Spec (.of k))).symm hdim

end TauCeti.AlgebraicGeometry.LineBundleClass
