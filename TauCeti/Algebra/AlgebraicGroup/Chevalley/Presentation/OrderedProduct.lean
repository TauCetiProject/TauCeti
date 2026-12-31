/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Subsystem
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

/-!
# Points of the unipotent subgroups as ordered products

Let `D` be a Chevalley datum of type `t`, with negative and positive unipotent subgroups `U⁻` and
`U`. Over every commutative ring `A`, the points of `U⁻` are the ordered products
`∏_γ x_γ(a_γ)` along the list `t.negRootList ht` of the negative roots, and those of `U` the ordered
products along the list `t.posRootList ht` of the positive roots
(`TauCeti.DynkinType.ChevalleyDatum.rootProd`). A pair of points of `U⁻` and `U` is therefore given
by one family of parameters, indexed by all roots. This specializes
`ChevalleyDatum.mem_subsystemPoints_iff_exists_list_prod_of_degree` to the height degree and its
negative.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.rootProd_mem_negativePoints` and
  `TauCeti.DynkinType.ChevalleyDatum.rootProd_mem_positivePoints`: ordered products over the
  negative and over the positive roots are points of `U⁻` and of `U`.
* `TauCeti.DynkinType.ChevalleyDatum.exists_rootProd_eq`: points of `U⁻` and `U` are ordered
  products over the negative and over the positive roots, for one common family of parameters.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- An ordered product over the negative roots is a point of `U⁻`. -/
theorem rootProd_mem_negativePoints (A : Type v) [CommRing A] (a : Fin t.numRoots → A) :
    D.rootProd (t.negRootList ht) A a ∈ D.negativePoints A :=
  D.rootProd_mem
    (fun _ hγ => D.rootSubgroupPoints_mem_negativePoints A (mem_negRootList.mp hγ)) a

/-- An ordered product over the positive roots is a point of `U`. -/
theorem rootProd_mem_positivePoints (A : Type v) [CommRing A] (a : Fin t.numRoots → A) :
    D.rootProd (t.posRootList ht) A a ∈ D.positivePoints A :=
  D.rootProd_mem
    (fun _ hγ => D.rootSubgroupPoints_mem_positivePoints A (mem_posRootList.mp hγ)) a

/-- Over every commutative ring, points of `U⁻` and `U` are the ordered products over the negative
and over the positive roots at one common family of parameters. -/
theorem exists_rootProd_eq {A : Type v} [CommRing A] {n p : D.points A}
    (hn : n ∈ D.negativePoints A) (hp : p ∈ D.positivePoints A) :
    ∃ a, D.rootProd (t.negRootList ht) A a = n ∧ D.rootProd (t.posRootList ht) A a = p := by
  classical
  rw [negativePoints_def, D.mem_subsystemPoints_iff_exists_list_prod_of_degree
    (-t.weightDegree ht) (fun _ => t.neg_weightDegree_root_pos_iff ht) nodup_negRootList
    fun _ => mem_negRootList] at hn
  rw [positivePoints_def, D.mem_subsystemPoints_iff_exists_list_prod_of_degree
    (t.weightDegree ht) (fun _ => t.weightDegree_root_pos_iff ht) nodup_posRootList
    fun _ => mem_posRootList] at hp
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨w, rfl⟩ := hp
  rw [← rootProd_def, ← rootProd_def]
  refine ⟨fun γ => if γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) then w γ else u γ,
    D.rootProd_congr fun γ hγ => ?_, D.rootProd_congr fun γ hγ => ?_⟩
  · rw [ite_eq_right
      ((mem_posRoots _ _ γ).not.mpr ((mem_negRoots _ _ γ).mp (mem_negRootList.mp hγ)))]
  · rw [ite_eq_left (mem_posRootList.mp hγ)]

end TauCeti.DynkinType.ChevalleyDatum
