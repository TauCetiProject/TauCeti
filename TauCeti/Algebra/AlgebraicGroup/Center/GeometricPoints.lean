/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Detecting centrality on geometric points

For a morphism from a finite-type affine scheme to a finite-type affine group, suppose
the target becomes reduced over an algebraically closed extension. If every point of the
source over this field maps into the abstract center, then each equation defining the
group-scheme center pulls back to a nilpotent function on the source.

For a reduced affine group of finite type over an algebraically closed field `k`, this identifies
the `k`-points of the center with the abstract center of the group of `k`-points.

## Main declarations

* `AlgHom.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center`: the nilpotence
  statement.
* `TauCeti.CommHopfAlgCat.range_mapDomain_mkQuotient_centerDefiningIdeal`: the points of the
  center are the central points.
* `TauCeti.CommHopfAlgCat.centerPointsEquiv`: the resulting isomorphism of groups, which is
  a homeomorphism (`TauCeti.CommHopfAlgCat.continuous_centerPointsEquiv` and
  `TauCeti.CommHopfAlgCat.continuous_centerPointsEquiv_symm`).
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w z

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- Let a finite-type affine scheme map to a finite-type affine group. If the group is
reduced over an algebraically closed extension and all points of the source over that field
map into the abstract center, each function defining the center pulls back to a nilpotent. -/
theorem _root_.AlgHom.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center
    [IsAlgClosed K]
    {P : _root_.CommHopfAlgCat.{z} k} {Q : Type w} [CommRing Q] [Algebra k Q]
    [Algebra.FiniteType k P] [Algebra.FiniteType k Q] [IsReduced (K ⊗[k] P)]
    (f : P →ₐ[k] Q) (hc : ∀ p : Q →ₐ[k] K, toConv (p.comp f) ∈ Subgroup.center _)
    {x : P} (hx : x ∈ centerDefiningIdeal P) : IsNilpotent (f x) := by
  apply (forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K) _).mp
  intro p
  let g := toConv (p.comp f)
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := P) (R := K)
  let PK := baseChange (K := K) P
  -- The carrier of the base-changed coordinate algebra is the tensor product over k.
  have : Algebra.FiniteType K PK := inferInstanceAs (Algebra.FiniteType K (K ⊗[k] P))
  let S := Subgroup.center (WithConv (PK →ₐ[K] K))
  have hg : g ∈ Subgroup.center _ := hc p
  have hge : e g ∈ S := MulEquivClass.apply_mem_center e hg
  -- The closure of the abstract center lies in the represented center of the reduced target.
  have hcentral := (HopfIdeal.isCentral_vanishingIdeal_iff S).mpr le_rfl
  have hJ := (centerDefiningIdeal_le_iff PK _).mpr hcentral
  have hxK : (1 ⊗ₜ[k] x) ∈ centerDefiningIdeal PK := by
    rw [← baseChangeHopfIdeal_centerDefiningIdeal]
    exact one_tmul_mem_baseChangeHopfIdeal hx
  have hz : (e g).ofConv (1 ⊗ₜ[k] x) = 0 :=
    (HopfIdeal.mem_vanishingIdeal S _).mp (hJ hxK) ⟨e g, hge⟩
  rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul] at hz
  simpa only [g, WithConv.ofConv_toConv, _root_.AlgHom.comp_apply] using hz

/-- **The points of the center are the central points.** Over an algebraically closed field, let
`G` be an affine group of finite type with reduced coordinate algebra. The points of the center of
`G` are then exactly the points in the abstract center of the group of points of `G`. -/
theorem range_mapDomain_mkQuotient_centerDefiningIdeal [IsAlgClosed k]
    (H : _root_.CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] [IsReduced H] :
    (BialgHom.mapDomain (A := k) (mkQuotient H (centerDefiningIdeal H)).hom).range =
      Subgroup.center (WithConv (H →ₐ[k] k)) := by
  refine SetLike.coe_injective ?_
  rw [MonoidHom.coe_range, range_mapDomain_mkQuotient]
  refine subset_antisymm (fun g hg ↦ Subgroup.mem_center_iff.2 fun h ↦ ?_) fun g hg ↦ ?_
  · exact ((isCentralPoint_of_mem_quotientPointsSubgroup H _ (isCentral_centerDefiningIdeal H) _
      hg).commute h).eq.symm
  · have : IsReduced (k ⊗[k] H) :=
      isReduced_of_injective (Algebra.TensorProduct.lid k H) (AlgEquiv.injective _)
    refine (mem_quotientPointsSubgroup_iff H _ (CommAlgCat.of k k) g).2 fun x hx ↦ ?_
    refine (AlgHom.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center (K := k)
      g.ofConv (fun p ↦ ?_) hx).eq_zero
    rwa [Subsingleton.elim p (AlgHom.id k k), AlgHom.id_comp]

/-- **The points of the center are the center of the points.** Over an algebraically closed field,
the group of points of the center of an affine group of finite type with reduced coordinate algebra
is isomorphic to the center of its group of points. -/
noncomputable def centerPointsEquiv [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] [IsReduced H] :
    WithConv (quotient H (centerDefiningIdeal H) →ₐ[k] k) ≃*
      Subgroup.center (WithConv (H →ₐ[k] k)) :=
  (MonoidHom.ofInjective (BialgHom.mapDomain_injective_of_surjective _
    (mkQuotient_surjective H (centerDefiningIdeal H)))).trans
      (MulEquiv.subgroupCongr (range_mapDomain_mkQuotient_centerDefiningIdeal H))

/-- The equivalence `centerPointsEquiv` is the inclusion of the points of the center. -/
@[simp]
theorem coe_centerPointsEquiv_apply [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] [IsReduced H]
    (z : WithConv (quotient H (centerDefiningIdeal H) →ₐ[k] k)) :
    (centerPointsEquiv H z : WithConv (H →ₐ[k] k)) =
      BialgHom.mapDomain (mkQuotient H (centerDefiningIdeal H)).hom z := by
  rw [centerPointsEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The inclusion of the points of the center sends the point corresponding to a central point `z`
to `z`. -/
theorem mapDomain_mkQuotient_centerPointsEquiv_symm [IsAlgClosed k]
    (H : _root_.CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] [IsReduced H]
    (z : Subgroup.center (WithConv (H →ₐ[k] k))) :
    BialgHom.mapDomain (mkQuotient H (centerDefiningIdeal H)).hom ((centerPointsEquiv H).symm z) =
      (z : WithConv (H →ₐ[k] k)) := by
  rw [← coe_centerPointsEquiv_apply, MulEquiv.apply_symm_apply]

open TauCeti.PointTopology in
/-- The equivalence `centerPointsEquiv` is continuous for the point topologies. -/
@[fun_prop]
theorem continuous_centerPointsEquiv [IsAlgClosed k] [TopologicalSpace k]
    (H : _root_.CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] [IsReduced H] :
    Continuous (centerPointsEquiv H) := by
  refine continuous_induced_rng.2 ?_
  rw [Function.comp_def, funext (coe_centerPointsEquiv_apply H)]
  exact BialgHom.continuous_mapDomain _

open TauCeti.PointTopology in
/-- The inverse of `centerPointsEquiv` is continuous for the point topologies. -/
@[fun_prop]
theorem continuous_centerPointsEquiv_symm [IsAlgClosed k] [TopologicalSpace k]
    (H : _root_.CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] [IsReduced H] :
    Continuous (centerPointsEquiv H).symm := by
  refine (BialgHom.isEmbedding_mapDomain_of_surjective _
    (mkQuotient_surjective H (centerDefiningIdeal H))).isInducing.continuous_iff.2 ?_
  rw [Function.comp_def, funext (mapDomain_mkQuotient_centerPointsEquiv_symm H)]
  exact continuous_subtypeVal

end TauCeti.CommHopfAlgCat
