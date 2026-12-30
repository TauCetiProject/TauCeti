/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation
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
these are the integral points at almost all places. Only the openness of `∏_v U_v` is proved for a
model away from an arbitrary set `S`, and there the condition also concerns the places of `S`.

That any two compact open subgroups of `G(𝔸_{K,f})` are commensurable holds in every topological
group: it is `Subgroup.Commensurable.of_isCompact_of_isOpen`.

## Main declarations

* `TauCeti.AdelicPoints.productLevel`: the subgroup `∏_v U_v` of `G(𝔸_{K,f})`.
* `TauCeti.IntegralModel.SIntegerModel.isOpen_productLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_productLevel`: openness and compactness of a
  product level.
* `TauCeti.IntegralModel.SIntegerModel.exists_productLevel_le`,
  `TauCeti.IntegralModel.SIntegerModel.exists_le_productLevel`: every compact open subgroup contains
  a compact open product level and is contained in one.
* `TauCeti.IntegralModel.SIntegerModel.eventually_map_finiteLocalProjection_eq_level`: at almost all
  places the component of a compact open subgroup is the group of integral points of the model.
* `TauCeti.AdelicPoints.eventually_map_finiteLocalProjection_eq`,
  `TauCeti.AdelicPoints.eventually_eq_of_productLevel`: two compact open subgroups, or product
  levels, agree at almost all places.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8.
-/

public section

open IsDedekindDomain Filter
open scoped RestrictedProduct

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

/-- The product level `∏_v U_v` is monotone in the family `U`. -/
@[gcongr]
theorem productLevel_mono {U V : ∀ v, Subgroup (LocalPoints R K H v)} (h : ∀ v, U v ≤ V v) :
    productLevel U ≤ productLevel V :=
  fun _ hx ↦ mem_productLevel.2 fun v ↦ h v (mem_productLevel.1 hx v)

/-- Every local point is the component at `v` of a finite adelic point whose other components are
trivial. -/
private theorem exists_finiteLocalProjection_eq_and_forall_ne (v : HeightOneSpectrum R)
    (g : LocalPoints R K H v) :
    ∃ x : FiniteAdelicPoints R K H, finiteLocalProjection R K H v x = g ∧
      ∀ w ≠ v, finiteLocalProjection R K H w x = 1 := by
  classical
  let p : (∀ w : ({v} : Set (HeightOneSpectrum R)), LocalPoints R K H w.val) ×
    FiniteAwayPoints R K H {v} := (Pi.mulSingle ⟨v, rfl⟩ g, 1)
  refine ⟨(finiteAwayContinuousMulEquiv R K H (Set.finite_singleton v)).symm p, ?_, fun w hw ↦ ?_⟩
  · rw [← finiteAwayContinuousMulEquiv_apply_fst (Set.finite_singleton v) _ ⟨v, rfl⟩,
      ContinuousMulEquiv.apply_symm_apply]
    exact Pi.mulSingle_eq_same (M := fun w : ({v} : Set (HeightOneSpectrum R)) ↦
      LocalPoints R K H w.val) ⟨v, rfl⟩ g
  · refine WithConv.ext (AlgHom.ext fun h ↦ ?_)
    rw [finiteLocalProjection_apply_apply,
      finiteAwayContinuousMulEquiv_symm_apply_apply_of_notMem (hv := by simpa using hw)]
    simp [p, AlgHom.convOne_apply, HeightOneSpectrum.algebraMap_adicCompletion]

/-- The component at `v` of the product level `∏_v U_v` is `U_v`. -/
@[simp]
theorem map_finiteLocalProjection_productLevel (U : ∀ v, Subgroup (LocalPoints R K H v))
    (v : HeightOneSpectrum R) : (productLevel U).map (finiteLocalProjection R K H v) = U v := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun x hx ↦ mem_productLevel.1 hx v)
    fun g hg ↦ ?_
  obtain ⟨x, rfl, hx⟩ := exists_finiteLocalProjection_eq_and_forall_ne v g
  refine Subgroup.mem_map_of_mem _ (mem_productLevel.2 fun w ↦ ?_)
  obtain rfl | hw := eq_or_ne w v
  · exact hg
  · exact hx w hw ▸ one_mem _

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
  -- `∏_v U_v` contains the open neighbourhood of `1` of the points with every component in the
  -- restricting subgroup and, at the finitely many `v` where `M.level v ≤ U v` fails, in `U v`.
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_of_superset
    (inter_mem (M.isOpen_setOf_forall_finiteLocalProjection_mem_level.mem_nhds fun v ↦ ?_)
      ((biInter_mem (eventually_cofinite.1 hMU)).2 fun v _ ↦
        ((hU v).preimage (continuous_finiteLocalProjection v)).mem_nhds ?_))
    fun x ⟨hx, hxU⟩ ↦ mem_productLevel.2 fun v ↦ ?_
  · simp
  · simp
  · by_cases hv : M.level v ≤ U v
    · exact hv (hx v)
    · exact Set.mem_iInter₂.1 hxU v hv

/-- A product level `∏_v U_v` is compact if every `U_v` is compact and, at almost all places, is
contained in the integral points of an integral model away from a finite set of places. -/
theorem isCompact_productLevel (hS : S.Finite) {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hU : ∀ v, IsCompact (U v : Set (LocalPoints R K H v)))
    (hUM : ∀ᶠ v in cofinite, U v ≤ M.level v) :
    IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  rw [← M.comap_integralSubgroupOf_level hS]
  exact (M.restrictedProductContinuousMulEquiv hS).toHomeomorph.isCompact_preimage.2
    (isCompact_integralSubgroupOf_of_eventually_le M.level U hU hUM)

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

/-- **A compact open subgroup is integral at almost all places.** For a compact open subgroup `U` of
the finite adelic points `G(𝔸_{K,f})` and an integral model away from a finite set of places, the
component of `U` at `v` is, at almost all places `v`, the group of integral points of the model. -/
theorem eventually_map_finiteLocalProjection_eq_level (hS : S.Finite)
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, U.map (finiteLocalProjection R K H v) = M.level v := by
  obtain ⟨V, -, -, hV, hVU⟩ := M.exists_productLevel_le hS hUo hUc
  obtain ⟨W, -, -, hW, hUW⟩ := M.exists_le_productLevel hS hUo hUc
  filter_upwards [hV, hW] with v hv hw
  refine le_antisymm ?_ ?_
  · simpa [hw] using Subgroup.map_mono (f := finiteLocalProjection R K H v) hUW
  · simpa [hv] using Subgroup.map_mono (f := finiteLocalProjection R K H v) hVU

/-- For a compact open subgroup `U` of `G(𝔸_{K,f})` and an integral model away from a finite set of
places, at almost all places `v` a finite adelic point supported at `v` lies in `U` exactly when its
component at `v` is an integral point of the model. -/
theorem eventually_forall_mem_iff_finiteLocalProjection_mem_level (hS : S.Finite)
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, ∀ x : FiniteAdelicPoints R K H,
      (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
        (x ∈ U ↔ finiteLocalProjection R K H v x ∈ M.level v) := by
  obtain ⟨V, -, -, hV, hVU⟩ := M.exists_productLevel_le hS hUo hUc
  filter_upwards [hV, M.eventually_map_finiteLocalProjection_eq_level hS hUo hUc] with v hv hU x hx
  refine ⟨fun h ↦ hU ▸ Subgroup.mem_map_of_mem _ h, fun h ↦ hVU (mem_productLevel.2 fun w ↦ ?_)⟩
  obtain rfl | hw := eq_or_ne w v
  · exact hv ▸ h
  · exact hx w hw ▸ one_mem _

end IntegralModel.SIntegerModel

namespace AdelicPoints

variable [Algebra.FiniteType K H]

/-- **Two compact open subgroups agree at almost all places.** Any two compact open subgroups of the
finite adelic points `G(𝔸_{K,f})` have the same component in `G(K_v)` at almost all places `v`. -/
theorem eventually_map_finiteLocalProjection_eq {U V : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hVo : IsOpen (V : Set (FiniteAdelicPoints R K H)))
    (hVc : IsCompact (V : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite,
      U.map (finiteLocalProjection R K H v) = V.map (finiteLocalProjection R K H v) := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  filter_upwards [M.eventually_map_finiteLocalProjection_eq_level Set.finite_empty hUo hUc,
    M.eventually_map_finiteLocalProjection_eq_level Set.finite_empty hVo hVc] with v hU hV
  rw [hU, hV]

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

end TauCeti
