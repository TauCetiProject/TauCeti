/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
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
* `TauCeti.AdelicPoints.isOpen_productLevel_of_mem_nhds`: a product level is open if its factors
  are open and at almost all places contain the components of a neighbourhood of `1`.
* `TauCeti.IntegralModel.SIntegerModel.isOpen_productLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_productLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_productLevel_iff`: openness and compactness of a
  product level.
* `TauCeti.IntegralModel.SIntegerModel.exists_productLevel_le`,
  `TauCeti.IntegralModel.SIntegerModel.exists_le_productLevel`: every compact open subgroup contains
  a compact open product level and is contained in one.
* `TauCeti.AdelicPoints.map_finiteLocalProjection_productLevel`,
  `TauCeti.AdelicPoints.productLevel_inj`: a product level determines its factors.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8.
-/

public section

open IsDedekindDomain Filter
open scoped RestrictedProduct Topology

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

end IntegralModel.SIntegerModel

end TauCeti
