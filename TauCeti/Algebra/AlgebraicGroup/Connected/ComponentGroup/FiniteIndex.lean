/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent

/-!
# The rational points of the identity component have finite index

Let `G` be an affine group scheme of finite type over a field `k`. Two rational points of `G` in
the same connected component differ by a rational point of the identity component `G⁰`, and `G` has
finitely many components. So `G⁰(k)` has finite index in `G(k)`, for every field `k`; when `k` is
not algebraically closed, a component of `G` need not contain a rational point.

The same holds inside a closed subgroup `N` of `G`: the rational points of its identity component
`N°`, cut out in `G` by `TauCeti.HopfIdeal.identityComponent`, have finite index in `N(k)`.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints`: the subgroup `G⁰(k)` of
  `G(k)` has finite index.
* `TauCeti.HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent`: for a closed
  subgroup `N` of `G`, the subgroup `N°(k)` of `N(k)` has finite index.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- **The rational points of the identity component of an affine group of finite type over a field
form a subgroup of finite index**, since the quotient embeds in the finite set of connected
components. -/
instance finiteIndex_identityComponentPoints (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (CommHopfAlgCat.quotientPointsSubgroup H.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))
        (CommAlgCat.of k k)).FiniteIndex :=
  -- `componentGroupPoints H` is this quotient group, bundled as an object of `GrpCat`.
  have : Finite (HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k) ⧸
      CommHopfAlgCat.quotientPointsSubgroup H.obj
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) (CommAlgCat.of k k)) :=
    inferInstanceAs (Finite (componentGroupPoints H))
  Subgroup.finiteIndex_of_finite_quotient

end TauCeti.FiniteTypeCommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The rational points of the identity component of a closed subgroup have finite index in its
rational points**, over every field: for the closed subgroup `N` cut out by `I`, the subgroup
`N°(k)` of `N(k)` has finite index. -/
instance isFiniteRelIndex_quotientPointsSubgroup_identityComponent (I : HopfIdeal k H) :
    (CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent
        (CommAlgCat.of k k)).IsFiniteRelIndex
      (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  let f := (CommHopfAlgCat.quotientPointsHom H.obj I (CommAlgCat.of k k)).hom
  -- A point of `H ⧸ I` lies in its identity component exactly when its image lies in `N°`.
  have hcomap : (CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent
      (CommAlgCat.of k k)).comap f =
        CommHopfAlgCat.quotientPointsSubgroup (FiniteTypeCommHopfAlgCat.quotient H I).obj
          (HopfAlgebra.identityComponentHopfIdeal (k := k)
            (H := FiniteTypeCommHopfAlgCat.quotient H I)) (CommAlgCat.of k k) := by
    ext q
    rw [Subgroup.mem_comap, CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx := h x ((mem_identityComponent I x).mpr
        (by rwa [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]))
      rwa [CommHopfAlgCat.quotientPointsHom_apply_apply, Ideal.Quotient.mkₐ_eq_mk] at hx
    · rw [CommHopfAlgCat.quotientPointsHom_apply_apply]
      have hx' := (mem_identityComponent I x).mp hx
      rw [CommHopfAlgCat.mkQuotient_apply] at hx'
      exact h _ hx'
  have hrange : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) = f.range :=
    Subgroup.ext fun g ↦ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ g).trans
      (CommHopfAlgCat.mem_range_quotientPointsHom_iff _ _ _ g).symm
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, hrange, MonoidHom.range_eq_map,
    ← Subgroup.relIndex_comap, hcomap, Subgroup.relIndex_top_right]
  exact (FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints
    (FiniteTypeCommHopfAlgCat.quotient H I)).index_ne_zero

end TauCeti.HopfIdeal
