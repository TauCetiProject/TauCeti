/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HopfIdeal
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Product levels in the finite adelic points

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. A family of subgroups `U_v ≤ G(K_v)`, one at each finite place, cuts out the subgroup
`∏_v U_v` of `G(𝔸_{K,f})` of the points whose component at every `v` lies in `U_v`
(`TauCeti.AdelicPoints.productLevel`).

Let `𝓗` be an integral model of `H` away from a finite set `S` of places. If every `U_v` is
compact and open and `U_v = 𝓗(𝒪_v)` for almost all `v`, then `∏_v U_v` is compact and open.
Conversely, every compact open subgroup `U` of `G(𝔸_{K,f})` contains a subgroup of this form and is
contained in one. So the compact open product levels are cofinal among the compact open subgroups
in both directions, and `U` differs from a product at finitely many places only.

The condition at almost all places is stated with the restricting subgroups
`IntegralModel.SIntegerModel.level` of the model: the integral points `𝓗(𝒪_v)` for `v ∉ S`
(`IntegralModel.SIntegerModel.level_of_notMem`) and all of `G(K_v)` for `v ∈ S`. As `S` is finite,
these are the integral points at almost all places. Three results are proved for a model away from
an arbitrary set `S`: the openness of `∏_v U_v` and the assembly of local decompositions
`G(K_v) = U_v Q_v`, where the condition on `U_v` also concerns the places of `S`, and that the
components of the points of a compact set lie in these subgroups at almost all places, which says
nothing at the places of `S`.

That any two compact open subgroups of `G(𝔸_{K,f})` are commensurable holds in every topological
group: it is `Subgroup.Commensurable.of_isCompact_of_isOpen`.

## Main declarations

* `TauCeti.AdelicPoints.productLevel`: the subgroup `∏_v U_v` of `G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.quotientPointsSubgroup_finiteAdeleRing_eq_productLevel`: the finite adelic
  points of a closed subgroup scheme are the product level of its local points.
* `TauCeti.AdelicPoints.isOpen_productLevel_of_mem_nhds`: a product level is open if its factors
  are open and at almost all places contain the components of a neighbourhood of `1`.
* `TauCeti.IntegralModel.SIntegerModel.isOpen_productLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_productLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_productLevel_iff`: openness and compactness of a
  product level.
* `TauCeti.IntegralModel.SIntegerModel.mem_productLevel_mul_productLevel_iff`: the set
  `(∏_v U_v) (∏_v Q_v)` consists of the points with components in `U_v Q_v`, if `U_v` contains the
  restricting subgroup `M.level v` of an integral model at almost all places. So decompositions
  `G(K_v) = U_v Q_v` at all places `v` give `G(𝔸_{K,f}) = (∏_v U_v) (∏_v Q_v)`.
* `TauCeti.IntegralModel.SIntegerModel.openProductLevel`: the product level of a family of open
  subgroups `U_v` which are the integral points at almost all places, as an open subgroup.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductOfLevelsContinuousMulEquiv`: the
  isomorphism of topological groups `G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), U_v]` for such a family.
* `TauCeti.IntegralModel.SIntegerModel.exists_productLevel_le`,
  `TauCeti.IntegralModel.SIntegerModel.exists_le_productLevel`: every compact open subgroup contains
  a compact open product level and is contained in one.
* `TauCeti.AdelicPoints.map_finiteLocalProjection_productLevel`,
  `TauCeti.AdelicPoints.productLevel_inj`: a product level determines its factors.
* `TauCeti.AdelicPoints.eventually_image_finiteLocalProjection_subset_image`: at almost all places
  the components of the points of a compact set are components of points of a given neighbourhood of
  `1`. Hence two compact open subgroups, or product levels, agree at almost all places
  (`TauCeti.AdelicPoints.eventually_map_finiteLocalProjection_eq`,
  `TauCeti.AdelicPoints.eventually_eq_of_productLevel`).
* `TauCeti.IntegralModel.SIntegerModel.eventually_image_finiteLocalProjection_subset_level`,
  `TauCeti.IntegralModel.SIntegerModel.eventually_level_subset_image_finiteLocalProjection`: at
  almost all places the components of the points of a compact set are integral points of the model,
  and every integral point is the component of a point of a given neighbourhood of `1`. Hence the
  component of a compact open subgroup is the group of integral points
  (`TauCeti.IntegralModel.SIntegerModel.eventually_map_finiteLocalProjection_eq_level`).

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8.
-/

public section

open IsDedekindDomain Filter
open scoped Pointwise RestrictedProduct Topology

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace AdelicPoints

/-- The subgroup `∏_v U_v` of the finite adelic points `G(𝔸_{K,f})` cut out by a family of
subgroups `U_v ≤ G(K_v)`: the points whose component at every finite place `v` lies in `U_v`. -/
noncomputable def productLevel (U : ∀ v, Subgroup (LocalPoints R K H v)) :
    Subgroup (FiniteAdelicPoints R K H) :=
  ⨅ v, (U v).comap (finiteLocalProjection R K H v)

/-- A finite adelic point lies in the product level `∏_v U_v` exactly when its component at every
finite place `v` lies in `U_v`. -/
@[simp]
theorem mem_productLevel {U : ∀ v, Subgroup (LocalPoints R K H v)}
    {x : FiniteAdelicPoints R K H} :
    x ∈ productLevel U ↔ ∀ v, finiteLocalProjection R K H v x ∈ U v := by
  simp [productLevel, Subgroup.mem_iInf]

/-- **The finite adelic points of a closed subgroup scheme are the product of its local points**, in
the sense of product levels: they are the finite adelic points of `G` whose component at every
finite place `v` is a `K_v`-point of the subgroup scheme. -/
theorem quotientPointsSubgroup_finiteAdeleRing_eq_productLevel {H : _root_.CommHopfAlgCat.{u} K}
    (I : HopfIdeal K H) :
    CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of K (FiniteAdeleRing R K)) =
      productLevel fun v ↦
        CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of K (v.adicCompletion K)) :=
  Subgroup.ext fun _ ↦
    (mem_quotientPointsSubgroup_iff_forall_finiteLocalProjection I).trans mem_productLevel.symm

/-- The component at `v` of the product level `∏_v U_v` is its factor `U_v`. -/
@[simp]
theorem map_finiteLocalProjection_productLevel (U : ∀ v, Subgroup (LocalPoints R K H v))
    (v : HeightOneSpectrum R) : (productLevel U).map (finiteLocalProjection R K H v) = U v := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_productLevel.1 hx v
  · obtain ⟨x, rfl, hx⟩ := exists_finiteLocalProjection_eq_and_forall_ne 1 v g
    refine ⟨x, mem_productLevel.2 fun w ↦ ?_, rfl⟩
    obtain rfl | hw := eq_or_ne w v
    · exact hg
    · simp [hx w hw, one_mem]

/-- One product level is contained in another exactly when each of its factors is. -/
theorem productLevel_le_productLevel_iff {U V : ∀ v, Subgroup (LocalPoints R K H v)} :
    productLevel U ≤ productLevel V ↔ ∀ v, U v ≤ V v :=
  ⟨fun h v ↦ by simpa using Subgroup.map_mono (f := finiteLocalProjection R K H v) h,
    fun h _ hx ↦ mem_productLevel.2 fun v ↦ h v (mem_productLevel.1 hx v)⟩

/-- A product level determines its factors. -/
@[simp]
theorem productLevel_inj {U V : ∀ v, Subgroup (LocalPoints R K H v)} :
    productLevel U = productLevel V ↔ U = V := by
  simp only [le_antisymm_iff, productLevel_le_productLevel_iff, Pi.le_def]

/-- The product level `∏_v U_v` is monotone in the family `U`. -/
@[gcongr]
theorem productLevel_mono {U V : ∀ v, Subgroup (LocalPoints R K H v)} (h : ∀ v, U v ≤ V v) :
    productLevel U ≤ productLevel V :=
  productLevel_le_productLevel_iff.2 h

/-- A product level `∏_v U_v` is open if every `U_v` is open and there is a neighbourhood `W` of `1`
whose points have their component at `v` in `U_v`, for almost all places `v`. -/
theorem isOpen_productLevel_of_mem_nhds {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hU : ∀ v, IsOpen (U v : Set (LocalPoints R K H v))) {W : Set (FiniteAdelicPoints R K H)}
    (hW : W ∈ 𝓝 1) (hWU : ∀ᶠ v in cofinite, ∀ x ∈ W, finiteLocalProjection R K H v x ∈ U v) :
    IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  -- `∏_v U_v` contains the points of `W` whose component lies in `U_v` at the finitely many
  -- exceptional places `v`.
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_of_superset
    (inter_mem hW ((biInter_mem (eventually_cofinite.1 hWU)).2 fun v _ ↦
      ((hU v).preimage (continuous_finiteLocalProjection v)).mem_nhds ?_))
    fun x ⟨hx, hxU⟩ ↦ mem_productLevel.2 fun v ↦ ?_
  · simp
  · by_cases hv : ∀ x ∈ W, finiteLocalProjection R K H v x ∈ U v
    · exact hv x hx
    · exact Set.mem_iInter₂.1 hxU v hv

/-- Every `h ∈ H` is integral on a compact set `C` of finite adelic points at almost all places. -/
theorem eventually_forall_finiteLocalProjection_apply_mem_of_isCompact
    {C : Set (FiniteAdelicPoints R K H)} (hC : IsCompact C) (h : H) :
    ∀ᶠ v in cofinite, ∀ x ∈ C,
      finiteLocalProjection R K H v x h ∈ v.adicCompletionIntegers K := by
  filter_upwards [RestrictedProduct.eventually_forall_mem_open_of_isCompact
    (hC.image (f := fun x ↦ x h) (PointTopology.continuous_eval_ofConv h) :)] with v hv x hx
  rw [finiteLocalProjection_apply_apply]
  exact hv _ (Set.mem_image_of_mem _ hx) _ (Valued.isOpen_valuationSubring _) subset_rfl

/-- Let `P_v` be a set of points of `G(K_v)` for every finite place `v`, such that every `h ∈ H`
takes integral values on `P_v` for almost all `v`. Then, for a neighbourhood `W` of `1` in
`G(𝔸_{K,f})`, at almost all places `v` every point of `P_v` is the component of a point of `W`. -/
theorem eventually_subset_image_finiteLocalProjection {P : ∀ v, Set (LocalPoints R K H v)}
    (hP : ∀ h : H, ∀ᶠ v in cofinite,
      Set.MapsTo (fun g : LocalPoints R K H v ↦ g h) (P v) (v.adicCompletionIntegers K))
    {W : Set (FiniteAdelicPoints R K H)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, P v ⊆ finiteLocalProjection R K H v '' W := by
  filter_upwards [eventually_forall_mem_of_mem_nhds_one hP hW] with v hv g hg
  obtain ⟨x, rfl, hx⟩ := exists_finiteLocalProjection_eq_and_forall_ne 1 v g
  exact Set.mem_image_of_mem _ (hv x (by simpa using hx) hg)

/-- For a compact set `C` of finite adelic points and a neighbourhood `W` of `1` in `G(𝔸_{K,f})`,
at almost all places `v` the component of every point of `C` is the component of a point of `W`. -/
theorem eventually_image_finiteLocalProjection_subset_image {C W : Set (FiniteAdelicPoints R K H)}
    (hC : IsCompact C) (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, finiteLocalProjection R K H v '' C ⊆ finiteLocalProjection R K H v '' W := by
  refine eventually_subset_image_finiteLocalProjection (fun h ↦ ?_) hW
  filter_upwards [eventually_forall_finiteLocalProjection_apply_mem_of_isCompact hC h] with v hv
  exact Set.forall_mem_image.2 hv

/-- **Two compact open subgroups agree at almost all places.** Any two compact open subgroups of the
finite adelic points `G(𝔸_{K,f})` have the same component in `G(K_v)` at almost all places `v`. -/
theorem eventually_map_finiteLocalProjection_eq {U V : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hVo : IsOpen (V : Set (FiniteAdelicPoints R K H)))
    (hVc : IsCompact (V : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite,
      U.map (finiteLocalProjection R K H v) = V.map (finiteLocalProjection R K H v) := by
  filter_upwards [eventually_image_finiteLocalProjection_subset_image hUc (hVo.mem_nhds V.one_mem),
    eventually_image_finiteLocalProjection_subset_image hVc (hUo.mem_nhds U.one_mem)] with v h₁ h₂
  exact SetLike.coe_injective (h₁.antisymm h₂)

/-- Two families of local subgroups whose product levels are compact and open agree at almost all
places. -/
theorem eventually_eq_of_productLevel {U V : ∀ v, Subgroup (LocalPoints R K H v)}
    (hUo : IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)))
    (hVo : IsOpen (productLevel V : Set (FiniteAdelicPoints R K H)))
    (hVc : IsCompact (productLevel V : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, U v = V v := by
  simpa using eventually_map_finiteLocalProjection_eq hUo hUc hVo hVc

end AdelicPoints

namespace IntegralModel.SIntegerModel

open AdelicPoints

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The product level `∏_v U_v` is the preimage of the product `∏_v U_v` in the restricted product
of the local points for an integral model away from a finite set of places. -/
theorem comap_integralSubgroupOf_level (hS : S.Finite)
    (U : ∀ v, Subgroup (LocalPoints R K H v)) :
    (integralSubgroupOf M.level U).comap
      (M.restrictedProductContinuousMulEquiv hS).toMulEquiv.toMonoidHom = productLevel U := by
  ext x
  simp

/-- A product level `∏_v U_v` is open if every `U_v` is open and, at almost all places `v`, contains
the restricting subgroup `M.level v` of an integral model `M` away from a set `S` of places: the
integral points for `v ∉ S`, and all of `G(K_v)` for `v ∈ S`. The set `S` may be infinite. -/
theorem isOpen_productLevel {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hU : ∀ v, IsOpen (U v : Set (LocalPoints R K H v)))
    (hMU : ∀ᶠ v in cofinite, M.level v ≤ U v) :
    IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  refine isOpen_productLevel_of_mem_nhds hU
    (M.isOpen_setOf_forall_finiteLocalProjection_mem_level.mem_nhds fun v ↦ ?_)
    (hMU.mono fun v hv x hx ↦ hv (hx v))
  simp

/-- A product level `∏_v U_v` is compact if every `U_v` is compact and, at almost all places, is
contained in the integral points of an integral model away from a finite set of places. -/
theorem isCompact_productLevel (hS : S.Finite) {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hU : ∀ v, IsCompact (U v : Set (LocalPoints R K H v)))
    (hUM : ∀ᶠ v in cofinite, U v ≤ M.level v) :
    IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  rw [← M.comap_integralSubgroupOf_level hS]
  exact (M.restrictedProductContinuousMulEquiv hS).toHomeomorph.isCompact_preimage.2
    (isCompact_integralSubgroupOf_of_eventually_le M.level U hU hUM)

/-- A product level `∏_v U_v` is compact exactly when every `U_v` is compact and, at almost all
places, is contained in the integral points of an integral model away from a finite set of
places. -/
theorem isCompact_productLevel_iff (hS : S.Finite) {U : ∀ v, Subgroup (LocalPoints R K H v)} :
    IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) ↔
      (∀ v, IsCompact (U v : Set (LocalPoints R K H v))) ∧ ∀ᶠ v in cofinite, U v ≤ M.level v := by
  rw [← M.comap_integralSubgroupOf_level hS, ← isCompact_integralSubgroupOf_iff M.isOpen_level]
  exact (M.restrictedProductContinuousMulEquiv hS).toHomeomorph.isCompact_preimage

/-- **Assembling local decompositions.** Let `U_v` and `Q_v` be subgroups of `G(K_v)`. If at almost
all `v` the subgroup `U_v` contains the restricting subgroup `M.level v` of an integral model `M`
away from a set `S` of places, then a finite adelic point lies in `(∏_v U_v) (∏_v Q_v)` exactly when
its component at every `v` lies in `U_v Q_v`. The set `S` may be infinite, and nothing is assumed
about the integrality of the subgroups `Q_v`. -/
theorem mem_productLevel_mul_productLevel_iff {U Q : ∀ v, Subgroup (LocalPoints R K H v)}
    (hMU : ∀ᶠ v in cofinite, M.level v ≤ U v) {g : FiniteAdelicPoints R K H} :
    g ∈ (productLevel U : Set (FiniteAdelicPoints R K H)) *
        (productLevel Q : Set (FiniteAdelicPoints R K H)) ↔
      ∀ v, finiteLocalProjection R K H v g ∈
        (U v : Set (LocalPoints R K H v)) * (Q v : Set (LocalPoints R K H v)) := by
  -- The finite adelic points are the restricted product for a model `N` away from no place.
  have := M.finiteType
  obtain ⟨N⟩ := nonempty (K := K) (H := H) (∅ : Set (HeightOneSpectrum R))
  have hNU : ∀ᶠ v in cofinite, (N.level v : Set (LocalPoints R K H v)) ⊆ U v := by
    obtain ⟨S₀, h⟩ := N.exists_finset_forall_localPoints_le M
    filter_upwards [hMU, S₀.finite_toSet.eventually_cofinite_notMem] with v hv hv₀
    refine SetLike.coe_subset_coe.mpr (le_trans ?_ hv)
    by_cases hvS : v ∈ S
    · simp [hvS]
    · rw [N.level_of_notMem (Set.notMem_empty v), M.level_of_notMem hvS]
      exact h v hv₀ _ hvS
  have he : Function.Injective
      (N.restrictedProductContinuousMulEquiv Set.finite_empty).toMulEquiv.toMonoidHom :=
    (N.restrictedProductContinuousMulEquiv Set.finite_empty).injective
  rw [← N.comap_integralSubgroupOf_level Set.finite_empty,
    ← N.comap_integralSubgroupOf_level Set.finite_empty, Subgroup.coe_comap, Subgroup.coe_comap,
    ← Set.preimage_mul _ he (by simp) (by simp),
    coe_integralSubgroupOf_eq_box, coe_integralSubgroupOf_eq_box,
    RestrictedProduct.box_mul_box hNU (.of_forall fun v ↦ one_mem (Q v))]
  simp

section OpenSubgroup

variable {U : ∀ v, OpenSubgroup (LocalPoints R K H v)}

/-- The product level `∏_v U_v` of a family of open subgroups `U_v ≤ G(K_v)` which are, at almost
all places, the integral points of an integral model, as an open subgroup of `G(𝔸_{K,f})`. The model
enters only through the proof of openness. -/
noncomputable def openProductLevel (U : ∀ v, OpenSubgroup (LocalPoints R K H v))
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) :
    OpenSubgroup (FiniteAdelicPoints R K H) where
  toSubgroup := productLevel fun v ↦ (U v).toSubgroup
  isOpen' := M.isOpen_productLevel (fun v ↦ (U v).isOpen) (hUM.mono fun _ h ↦ h.ge)

/-- The subgroup underlying the open product level is the product level. -/
@[simp]
theorem toSubgroup_openProductLevel (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) :
    (M.openProductLevel U hUM).toSubgroup = productLevel fun v ↦ (U v).toSubgroup :=
  (rfl)

/-- A finite adelic point lies in the open product level exactly when its component at every finite
place `v` lies in `U_v`. -/
@[simp]
theorem mem_openProductLevel (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    {x : FiniteAdelicPoints R K H} :
    x ∈ M.openProductLevel U hUM ↔ ∀ v, finiteLocalProjection R K H v x ∈ U v :=
  mem_productLevel

/-- The open product level does not depend on the integral model. -/
theorem openProductLevel_eq {S' : Set (HeightOneSpectrum R)} (N : SIntegerModel R K H S')
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    (hUN : ∀ᶠ v in cofinite, (U v).toSubgroup = N.level v) :
    M.openProductLevel U hUM = N.openProductLevel U hUN := by
  ext x
  simp

/-- The open product level of a family of compact open subgroups is compact, for an integral model
away from a finite set of places. -/
theorem isCompact_openProductLevel (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    (hU : ∀ v, IsCompact (U v : Set (LocalPoints R K H v))) :
    IsCompact (M.openProductLevel U hUM : Set (FiniteAdelicPoints R K H)) :=
  M.isCompact_productLevel hS hU (hUM.mono fun _ h ↦ h.le)

/-- **Finite adelic points as a restricted product for a family of levels.** If the open subgroups
`U_v ≤ G(K_v)` are, at almost all places, the integral points of an integral model of `G` away from
a finite set of places, then the local components are an isomorphism of topological groups
`G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), U_v]`. -/
noncomputable def restrictedProductOfLevelsContinuousMulEquiv (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) :
    FiniteAdelicPoints R K H ≃ₜ* Πʳ v, [LocalPoints R K H v, U v] :=
  (M.restrictedProductContinuousMulEquiv hS).trans
    (restrictedProductCongrContinuousMulEquiv M.level (fun v ↦ (U v).toSubgroup)
      (hUM.mono fun _ h ↦ h.symm))

/-- The coordinates of the isomorphism are the local components. -/
@[simp]
theorem restrictedProductOfLevelsContinuousMulEquiv_apply (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) (x : FiniteAdelicPoints R K H)
    (v : HeightOneSpectrum R) :
    M.restrictedProductOfLevelsContinuousMulEquiv hS hUM x v = finiteLocalProjection R K H v x :=
  (restrictedProductCongrContinuousMulEquiv_apply M.level (fun v ↦ (U v).toSubgroup) _ _ v).trans
    (M.restrictedProductContinuousMulEquiv_apply hS x v)

/-- The inverse isomorphism sends a family of local points `(g_v)` to the finite adelic point with
components `g_v`. -/
@[simp]
theorem finiteLocalProjection_restrictedProductOfLevelsContinuousMulEquiv_symm (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    (y : Πʳ v, [LocalPoints R K H v, U v]) (v : HeightOneSpectrum R) :
    finiteLocalProjection R K H v
      ((M.restrictedProductOfLevelsContinuousMulEquiv hS hUM).symm y) = y v := by
  rw [← M.restrictedProductOfLevelsContinuousMulEquiv_apply hS hUM,
    ContinuousMulEquiv.apply_symm_apply]

/-- The product `∏_v U_v` in the restricted product corresponds to the product level. -/
theorem restrictedProductOfLevelsContinuousMulEquiv_mem_integralOpenSubgroup_iff (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) (x : FiniteAdelicPoints R K H) :
    M.restrictedProductOfLevelsContinuousMulEquiv hS hUM x ∈ integralOpenSubgroup U ↔
      x ∈ M.openProductLevel U hUM := by
  simp

end OpenSubgroup

/-- **Compact open subgroups contain product levels.** Every compact open subgroup of the finite
adelic points `G(𝔸_{K,f})` contains a product level `∏_v U_v` with every `U_v` compact and open and
`U_v` the integral points, at almost all places, of a given integral model away from a finite set of
places ([Borel], §1.7). -/
theorem exists_productLevel_le (hS : S.Finite) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∃ V : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v, IsOpen (V v : Set (LocalPoints R K H v))) ∧
      (∀ v, IsCompact (V v : Set (LocalPoints R K H v))) ∧
      (∀ᶠ v in cofinite, V v = M.level v) ∧ productLevel V ≤ U := by
  let e := M.restrictedProductContinuousMulEquiv hS
  obtain ⟨V, hVo, hVc, hVM, hVU⟩ := exists_compactOpen_product_le M.isOpen_level
    ⟨U.comap e.symm.toMulEquiv.toMonoidHom, hUo.preimage e.symm.continuous⟩
    (e.symm.toHomeomorph.isCompact_preimage.2 hUc)
  refine ⟨V, hVo, hVc, hVM, fun x hx ↦ ?_⟩
  rw [← M.comap_integralSubgroupOf_level hS] at hx
  simpa [e] using hVU hx

/-- **Compact open subgroups are contained in product levels.** Every compact open subgroup of the
finite adelic points `G(𝔸_{K,f})` is contained in a product level `∏_v U_v` with every `U_v` compact
and open and `U_v` the integral points, at almost all places, of a given integral model away from a
finite set of places ([Borel], §1.7). -/
theorem exists_le_productLevel (hS : S.Finite) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∃ V : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v, IsOpen (V v : Set (LocalPoints R K H v))) ∧
      (∀ v, IsCompact (V v : Set (LocalPoints R K H v))) ∧
      (∀ᶠ v in cofinite, V v = M.level v) ∧ U ≤ productLevel V := by
  let e := M.restrictedProductContinuousMulEquiv hS
  obtain ⟨V, hVo, hVc, hVM, hUV⟩ := exists_compactOpen_product_ge M.isOpen_level
    ⟨U.comap e.symm.toMulEquiv.toMonoidHom, hUo.preimage e.symm.continuous⟩
    (e.symm.toHomeomorph.isCompact_preimage.2 hUc)
  refine ⟨V, hVo, hVc, hVM, fun x hx ↦ ?_⟩
  rw [← M.comap_integralSubgroupOf_level hS]
  exact hUV (by simpa [e] using hx)

/-- For a compact set `C` of finite adelic points and an integral model away from a set `S` of
places, at almost all places `v` the components of the points of `C` lie in the restricting subgroup
of the model. The set `S` may be infinite. -/
theorem eventually_image_finiteLocalProjection_subset_level {C : Set (FiniteAdelicPoints R K H)}
    (hC : IsCompact C) :
    ∀ᶠ v in cofinite, finiteLocalProjection R K H v '' C ⊆ M.level v := by
  filter_upwards [eventually_image_finiteLocalProjection_subset_image hC
    ((M.isOpen_productLevel M.isOpen_level (.of_forall fun _ ↦ le_rfl)).mem_nhds (one_mem _))]
    with v hv
  rwa [← Subgroup.coe_map, map_finiteLocalProjection_productLevel] at hv

/-- For a neighbourhood `W` of `1` in `G(𝔸_{K,f})` and an integral model away from a finite set of
places, at almost all places `v` the set `W` contains the finite adelic points supported at `v`
whose component at `v` is an integral point of the model. -/
theorem eventually_forall_mem_of_finiteLocalProjection_mem_level (hS : S.Finite)
    {W : Set (FiniteAdelicPoints R K H)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, ∀ x : FiniteAdelicPoints R K H,
      (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
        finiteLocalProjection R K H v x ∈ M.level v → x ∈ W :=
  eventually_forall_mem_of_mem_nhds_one (M.eventually_mapsTo_level hS) hW

/-- For a neighbourhood `W` of `1` in `G(𝔸_{K,f})` and an integral model away from a finite set of
places, at almost all places `v` every integral point of the model is the component of a point of
`W`. -/
theorem eventually_level_subset_image_finiteLocalProjection (hS : S.Finite)
    {W : Set (FiniteAdelicPoints R K H)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, (M.level v : Set _) ⊆ finiteLocalProjection R K H v '' W :=
  eventually_subset_image_finiteLocalProjection (M.eventually_mapsTo_level hS) hW

/-- **A compact open subgroup is integral at almost all places.** For a compact open subgroup `U` of
the finite adelic points `G(𝔸_{K,f})` and an integral model away from a finite set of places, the
component of `U` at `v` is, at almost all places `v`, the group of integral points of the model. -/
theorem eventually_map_finiteLocalProjection_eq_level (hS : S.Finite)
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, U.map (finiteLocalProjection R K H v) = M.level v := by
  filter_upwards [M.eventually_image_finiteLocalProjection_subset_level hUc,
    M.eventually_level_subset_image_finiteLocalProjection hS (hUo.mem_nhds U.one_mem)] with v h₁ h₂
  exact SetLike.coe_injective (h₁.antisymm h₂)

/-- For a compact neighbourhood `W` of `1` in `G(𝔸_{K,f})`, for instance a compact open subgroup,
and an integral model away from a finite set of places, at almost all places `v` a finite adelic
point supported at `v` lies in `W` exactly when its component at `v` is an integral point of the
model. -/
theorem eventually_forall_mem_iff_finiteLocalProjection_mem_level (hS : S.Finite)
    {W : Set (FiniteAdelicPoints R K H)} (hW : W ∈ 𝓝 1) (hWc : IsCompact W) :
    ∀ᶠ v in cofinite, ∀ x : FiniteAdelicPoints R K H,
      (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
        (x ∈ W ↔ finiteLocalProjection R K H v x ∈ M.level v) := by
  filter_upwards [M.eventually_image_finiteLocalProjection_subset_level hWc,
    M.eventually_forall_mem_of_finiteLocalProjection_mem_level hS hW] with v h₁ h₂ x hx
  exact ⟨fun h ↦ h₁ (Set.mem_image_of_mem _ h), h₂ x hx⟩

end IntegralModel.SIntegerModel

end TauCeti
