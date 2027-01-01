/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.MaximalCompact
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Archimedean
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Maximal compact subgroups of adelic groups

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. Subgroups `C_w ≤ G(K_w)` at the infinite places and `U_v ≤ G(K_v)` at the finite places cut
out the subgroup `∏_w C_w × ∏_v U_v` of `G(𝔸_K)` (`TauCeti.AdelicPoints.placeProduct`): the
intersection of their preimages under the projections to the places.

This file determines the maximal compact subgroups of `G(𝔸_K)`, that is the maximal elements among
its compact subgroups, and likewise for `G(𝔸_{K,f})`. Let `𝓗` be an integral model of `G` away from
a finite set of places.

* The maximal compact subgroups of `G(𝔸_K)` are the products `∏_w C_w × ∏_v U_v` in which every
  factor is a maximal compact subgroup and `U_v ≤ 𝓗(𝒪_v)` for almost all `v`. If the rings `𝒪_v`
  are compact, as over a number field, then in fact `U_v = 𝓗(𝒪_v)` for almost all `v`.
* When every `𝒪_v` is compact and `G` is of finite type, any two maximal compact subgroups of
  `G(𝔸_K)` have the same factor at almost all finite places. If moreover `G` is connected reductive
  and `K` has characteristic zero, the factors at the finite places outside a finite set are the
  integral points of a reductive model.
* When every `𝒪_v` is compact, a maximal compact subgroup exists in `G(𝔸_{K,f})` exactly when each
  `G(K_v)` has one and `𝓗(𝒪_v)` is one for almost all `v`. For `G` of finite type, one exists in
  `G(𝔸_K)` exactly when one exists in `G(𝔸_{K,f})`: the infinite places impose no condition.

At the finitely many exceptional places any maximal compact subgroup of `G(K_v)` occurs as a factor;
it need not be hyperspecial or special.

For `GLₙ`, when every `𝒪_v` is compact, the standard maximal compact subgroup is the product of
`O(n)` or `U(n)` at the infinite places with `∏_v GLₙ(𝒪_v)`. Together with the upper triangular
subgroup `Bₙ` it gives the Iwasawa decomposition of `GLₙ(𝔸_K)`.

## Main declarations

* `TauCeti.AdelicPoints.placeProduct`: the subgroup `∏_w C_w × ∏_v U_v` of `G(𝔸_K)`. It determines
  its factors (`TauCeti.AdelicPoints.placeProduct_inj`), and
  `TauCeti.IntegralModel.SIntegerModel.isCompact_placeProduct_iff` says when it is compact.
* `TauCeti.IntegralModel.SIntegerModel.maximal_isCompact_placeProduct_iff`,
  `TauCeti.IntegralModel.SIntegerModel.maximal_isCompact_iff_exists_eq_placeProduct`: the maximal
  compact subgroups of `G(𝔸_K)`; for `G(𝔸_{K,f})` see
  `TauCeti.IntegralModel.SIntegerModel.maximal_isCompact_productLevel_iff` and
  `TauCeti.IntegralModel.SIntegerModel.maximal_isCompact_iff_exists_eq_productLevel`.
* `TauCeti.IntegralModel.SIntegerModel.exists_maximal_isCompact_finiteAdelicPoints_iff`,
  `TauCeti.AdelicPoints.exists_maximal_isCompact_iff_exists_maximal_isCompact_finiteAdelicPoints`:
  existence.
* `TauCeti.AdelicPoints.eventually_eq_of_maximal_isCompact_placeProduct`: two maximal compact
  subgroups have the same factor at almost all finite places, when every `𝒪_v` is compact and `G` is
  of finite type.
* `TauCeti.AdelicPoints.isOpen_of_maximal_isCompact_finiteAdelicPoints`: maximal compact subgroups
  of `G(𝔸_{K,f})` are open, when every `𝒪_v` is compact and `G` is of finite type.
* `TauCeti.AdelicPoints.exists_isReductive_forall_eq_localPoints`: for a connected reductive group
  in characteristic zero, when every `𝒪_v` is compact, the factors at the finite places outside a
  finite set are the integral points of a reductive model.
* `TauCeti.AdelicPoints.generalLinearMaximalCompact`,
  `TauCeti.AdelicPoints.maximal_isCompact_generalLinearMaximalCompact`: the standard maximal
  compact subgroup of `GLₙ(𝔸_K)`. It contains the permutation matrices
  (`TauCeti.AdelicPoints.pointsMulEquiv_symm_permutationGL_mem_generalLinearMaximalCompact`).
* `TauCeti.AdelicPoints.range_mapDomain_upperTriangular_mul_generalLinearMaximalCompact`: the
  Iwasawa decomposition of `GLₙ(𝔸_K)`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 23, for
  the maximal compact subgroups `K = ∏_v K_v` of `G(𝔸)`.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8.
-/

public section

open IsDedekindDomain NumberField Filter
open scoped Pointwise

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace AdelicPoints

/-- The subgroup `∏_w C_w × ∏_v U_v` of the adelic points `G(𝔸_K)` cut out by a family of subgroups
`C_w ≤ G(K_w)` at the infinite places and a family `U_v ≤ G(K_v)` at the finite places: the points
whose component at every place lies in the given subgroup. It is the subgroup `K_∞ × U` of
`TauCeti.AdelicPoints.levelSubgroup` for `K_∞ = ∏_w C_w` and the product level `U = ∏_v U_v`. -/
noncomputable def placeProduct (C : ∀ w, Subgroup (InfiniteLocalPoints K H w))
    (U : ∀ v, Subgroup (LocalPoints R K H v)) : Subgroup (AdelicPoints R K H) :=
  levelSubgroup (productLevel U) (⨅ w, (C w).comap (infiniteLocalProjection K H w))

/-- The subgroup `∏_w C_w × ∏_v U_v` is the level subgroup `K_∞ × U` for `K_∞ = ∏_w C_w` and
`U = ∏_v U_v`. -/
theorem placeProduct_def (C : ∀ w, Subgroup (InfiniteLocalPoints K H w))
    (U : ∀ v, Subgroup (LocalPoints R K H v)) :
    placeProduct C U =
      levelSubgroup (productLevel U) (⨅ w, (C w).comap (infiniteLocalProjection K H w)) := (rfl)

variable {C D : ∀ w, Subgroup (InfiniteLocalPoints K H w)}
  {U V : ∀ v, Subgroup (LocalPoints R K H v)}

/-- An adelic point lies in `∏_w C_w × ∏_v U_v` exactly when its component at every place lies in
the subgroup given there. -/
@[simp]
theorem mem_placeProduct {x : AdelicPoints R K H} :
    x ∈ placeProduct C U ↔
      (∀ w, infinitePlaceProjection R K H w x ∈ C w) ∧ ∀ v, localProjection R K H v x ∈ U v := by
  simp [placeProduct, Subgroup.mem_iInf, localProjection_apply, infinitePlaceProjection_apply]

/-- The product `∏_w C_w × ∏_v U_v` is monotone in both families. -/
@[gcongr]
theorem placeProduct_mono (hC : ∀ w, C w ≤ D w) (hU : ∀ v, U v ≤ V v) :
    placeProduct C U ≤ placeProduct D V := fun _ hx ↦
  mem_placeProduct.2 ⟨fun w ↦ hC w ((mem_placeProduct.1 hx).1 w),
    fun v ↦ hU v ((mem_placeProduct.1 hx).2 v)⟩

/-- Under `G(𝔸_K) ≃ (∏_w G(K_w)) × G(𝔸_{K,f})`, the subgroup `∏_w C_w × ∏_v U_v` corresponds to the
product of `∏_w C_w` and the product level `∏_v U_v` of the finite adelic points. -/
theorem comap_infinitePlacesFiniteContinuousMulEquiv_prod
    (C : ∀ w, Subgroup (InfiniteLocalPoints K H w)) (U : ∀ v, Subgroup (LocalPoints R K H v)) :
    ((Subgroup.pi Set.univ C).prod (productLevel U)).comap
      (infinitePlacesFiniteContinuousMulEquiv R K H : AdelicPoints R K H →* _) =
        placeProduct C U := by
  ext x
  simp [Subgroup.mem_prod, Subgroup.mem_pi, localProjection_apply]

/-- The finite component of the subgroup `∏_w C_w × ∏_v U_v` is the product level `∏_v U_v`. -/
@[simp]
theorem map_finiteProjection_placeProduct (C : ∀ w, Subgroup (InfiniteLocalPoints K H w))
    (U : ∀ v, Subgroup (LocalPoints R K H v)) :
    (placeProduct C U).map (finiteProjection R K H) = productLevel U := by
  refine le_antisymm ?_ fun x hx ↦ ⟨finiteEmbed R K H x, ?_, finiteProjection_finiteEmbed x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_productLevel.2 fun v ↦ localProjection_apply v x ▸ (mem_placeProduct.1 hx).2 v
  · simpa [one_mem] using hx

/-- The component at a finite place `v` of the subgroup `∏_w C_w × ∏_v U_v` is its factor `U_v`. -/
@[simp]
theorem map_localProjection_placeProduct (C : ∀ w, Subgroup (InfiniteLocalPoints K H w))
    (U : ∀ v, Subgroup (LocalPoints R K H v)) (v : HeightOneSpectrum R) :
    (placeProduct C U).map (localProjection R K H v) = U v := by
  have h : localProjection R K H v =
      (finiteLocalProjection R K H v).comp (finiteProjection R K H) :=
    MonoidHom.ext (localProjection_apply v)
  rw [h, ← Subgroup.map_map, map_finiteProjection_placeProduct,
    map_finiteLocalProjection_productLevel]

/-- The component at an infinite place `w` of the subgroup `∏_w C_w × ∏_v U_v` is its factor
`C_w`. -/
@[simp]
theorem map_infinitePlaceProjection_placeProduct (C : ∀ w, Subgroup (InfiniteLocalPoints K H w))
    (U : ∀ v, Subgroup (LocalPoints R K H v)) (w : InfinitePlace K) :
    (placeProduct C U).map (infinitePlaceProjection R K H w) = C w := by
  classical
  refine le_antisymm ?_ fun g hg ↦
    ⟨(infinitePlacesFiniteContinuousMulEquiv R K H).symm (Pi.mulSingle w g, 1), ?_, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_placeProduct.1 hx).1 w
  · refine mem_placeProduct.2 ⟨fun w' ↦ ?_, fun v ↦ by simp [localProjection_apply, one_mem]⟩
    simpa using (Subgroup.mulSingle_mem_pi (H := C) (I := Set.univ) w g).2 (fun _ ↦ hg) w' trivial

/-- One subgroup `∏_w C_w × ∏_v U_v` is contained in another exactly when each of its factors
is. -/
theorem placeProduct_le_placeProduct_iff :
    placeProduct C U ≤ placeProduct D V ↔ (∀ w, C w ≤ D w) ∧ ∀ v, U v ≤ V v :=
  ⟨fun h ↦ ⟨fun w ↦ by simpa using Subgroup.map_mono (f := infinitePlaceProjection R K H w) h,
    fun v ↦ by simpa using Subgroup.map_mono (f := localProjection R K H v) h⟩,
    fun h ↦ placeProduct_mono h.1 h.2⟩

/-- The subgroup `∏_w C_w × ∏_v U_v` determines its factors. -/
@[simp]
theorem placeProduct_inj : placeProduct C U = placeProduct D V ↔ C = D ∧ U = V := by
  simp only [le_antisymm_iff, placeProduct_le_placeProduct_iff, Pi.le_def]
  exact and_and_and_comm

end AdelicPoints

namespace IntegralModel.SIntegerModel

open AdelicPoints

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)
  {C : ∀ w, Subgroup (InfiniteLocalPoints K H w)} {U : ∀ v, Subgroup (LocalPoints R K H v)}

/-! ### Finite adelic points -/

/-- **A product level `∏_v U_v` is a maximal compact subgroup of `G(𝔸_{K,f})` exactly when every
`U_v` is a maximal compact subgroup of `G(K_v)` and almost all of them lie in the integral points**
of an integral model away from a finite set of places. -/
theorem maximal_isCompact_productLevel_iff (hS : S.Finite) :
    Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
        IsCompact (P : Set (FiniteAdelicPoints R K H))) (productLevel U) ↔
      (∀ v, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
          IsCompact (P : Set (LocalPoints R K H v))) (U v)) ∧
        ∀ᶠ v in cofinite, U v ≤ M.level v := by
  rw [← M.comap_integralSubgroupOf_level hS,
    ← maximal_isCompact_integralSubgroupOf_iff M.isOpen_level]
  exact Subgroup.maximal_isCompact_comap_iff (M.restrictedProductContinuousMulEquiv hS)

/-- **The maximal compact subgroups of `G(𝔸_{K,f})` are product levels.** They are the subgroups
`∏_v U_v` where every `U_v` is a maximal compact subgroup of `G(K_v)` and almost all `U_v` lie in
the integral points of an integral model away from a finite set of places. -/
theorem maximal_isCompact_iff_exists_eq_productLevel (hS : S.Finite)
    {P : Subgroup (FiniteAdelicPoints R K H)} :
    Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
      IsCompact (P : Set (FiniteAdelicPoints R K H))) P ↔
      ∃ U : ∀ v, Subgroup (LocalPoints R K H v),
        (∀ v, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
          IsCompact (P : Set (LocalPoints R K H v))) (U v)) ∧
          (∀ᶠ v in cofinite, U v ≤ M.level v) ∧ P = productLevel U := by
  let e := M.restrictedProductContinuousMulEquiv hS
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hUM, hP⟩ := (maximal_isCompact_iff_exists_eq_integralSubgroupOf
      M.isOpen_level).1 ((Subgroup.maximal_isCompact_comap_iff e.symm).2 h)
    refine ⟨U, hU, hUM, ?_⟩
    rw [← M.comap_integralSubgroupOf_level hS, ← hP]
    ext x
    simp [e]
  · rintro ⟨U, hU, hUM, rfl⟩
    exact (M.maximal_isCompact_productLevel_iff hS).2 ⟨hU, hUM⟩

/-! ### Adelic points -/

/-- The subgroup `∏_w C_w × ∏_v U_v` of `G(𝔸_K)` is compact exactly when all its factors are compact
and, at almost all finite places, `U_v` is contained in the integral points of an integral model
away from a finite set of places. -/
theorem isCompact_placeProduct_iff (hS : S.Finite) :
    IsCompact (placeProduct C U : Set (AdelicPoints R K H)) ↔
      (∀ w, IsCompact (C w : Set (InfiniteLocalPoints K H w))) ∧
      (∀ v, IsCompact (U v : Set (LocalPoints R K H v))) ∧
        ∀ᶠ v in cofinite, U v ≤ M.level v := by
  rw [← M.isCompact_productLevel_iff hS]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, ?_⟩, fun ⟨hC, hU⟩ ↦ ?_⟩
  · simpa only [map_infinitePlaceProjection_placeProduct] using
      Subgroup.isCompact_map h _ (continuous_infinitePlaceProjection w)
  · simpa only [map_finiteProjection_placeProduct] using
      Subgroup.isCompact_map h _ continuous_finiteProjection
  · rw [← comap_infinitePlacesFiniteContinuousMulEquiv_prod]
    refine (infinitePlacesFiniteContinuousMulEquiv R K H).toHomeomorph.isCompact_preimage.2 ?_
    rw [Subgroup.coe_prod, Subgroup.coe_pi]
    exact (isCompact_univ_pi hC).prod hU

/-- **The subgroup `∏_w C_w × ∏_v U_v` of `G(𝔸_K)` is a maximal compact subgroup exactly when all
its factors are maximal compact and `U_v` lies in the integral points at almost all finite places**,
for an integral model away from a finite set of places. So replacing finitely many factors by other
maximal compact subgroups gives again a maximal compact subgroup. -/
theorem maximal_isCompact_placeProduct_iff (hS : S.Finite) :
    Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) (placeProduct C U) ↔
      (∀ w, Maximal (fun P : Subgroup (InfiniteLocalPoints K H w) ↦
          IsCompact (P : Set (InfiniteLocalPoints K H w))) (C w)) ∧
      (∀ v, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
          IsCompact (P : Set (LocalPoints R K H v))) (U v)) ∧
        ∀ᶠ v in cofinite, U v ≤ M.level v := by
  rw [← comap_infinitePlacesFiniteContinuousMulEquiv_prod, Subgroup.maximal_isCompact_comap_iff,
    Subgroup.maximal_isCompact_prod_iff, Subgroup.maximal_isCompact_pi_iff,
    M.maximal_isCompact_productLevel_iff hS]

/-- **The maximal compact subgroups of `G(𝔸_K)` are products over all places.** They are the
subgroups `∏_w C_w × ∏_v U_v` whose factors are all maximal compact and where `U_v` lies in the
integral points of an integral model, away from a finite set of places, at almost all `v`. -/
theorem maximal_isCompact_iff_exists_eq_placeProduct (hS : S.Finite)
    {P : Subgroup (AdelicPoints R K H)} :
    Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) P ↔
      ∃ (C : ∀ w, Subgroup (InfiniteLocalPoints K H w)) (U : ∀ v, Subgroup (LocalPoints R K H v)),
        (∀ w, Maximal (fun P : Subgroup (InfiniteLocalPoints K H w) ↦
          IsCompact (P : Set (InfiniteLocalPoints K H w))) (C w)) ∧
        (∀ v, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
          IsCompact (P : Set (LocalPoints R K H v))) (U v)) ∧
          (∀ᶠ v in cofinite, U v ≤ M.level v) ∧ P = placeProduct C U := by
  let e := infinitePlacesFiniteContinuousMulEquiv R K H
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨P₁, P₂, h₁, h₂, hP⟩ := Subgroup.maximal_isCompact_iff_exists_eq_prod.1
      ((Subgroup.maximal_isCompact_comap_iff e.symm).2 h)
    obtain ⟨C, hC, rfl⟩ := Subgroup.maximal_isCompact_iff_exists_eq_pi.1 h₁
    obtain ⟨U, hU, hUM, rfl⟩ := (M.maximal_isCompact_iff_exists_eq_productLevel hS).1 h₂
    refine ⟨C, U, hC, hU, hUM, ?_⟩
    rw [← comap_infinitePlacesFiniteContinuousMulEquiv_prod, ← hP]
    ext x
    simp [e]
  · rintro ⟨C, U, hC, hU, hUM, rfl⟩
    exact (M.maximal_isCompact_placeProduct_iff hS).2 ⟨hC, hU, hUM⟩

section Compact

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- Suppose that every `𝒪_v` is compact. For a family of maximal compact subgroups `U_v ≤ G(K_v)`
and an integral model `𝓗` away from a finite set of places, `U_v ≤ 𝓗(𝒪_v)` for almost all `v`
exactly when `U_v = 𝓗(𝒪_v)` for almost all `v`. -/
theorem eventually_le_level_iff_eventually_eq_level (hS : S.Finite)
    (hU : ∀ v, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
      IsCompact (P : Set (LocalPoints R K H v))) (U v)) :
    (∀ᶠ v in cofinite, U v ≤ M.level v) ↔ ∀ᶠ v in cofinite, U v = M.level v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hv ↦ hv.le⟩
  filter_upwards [h, hS.compl_mem_cofinite] with v hv hvS
  exact (hU v).eq_of_le (M.isCompact_level v hvS) hv

/-- **Existence of maximal compact subgroups of `G(𝔸_{K,f})`.** When every `𝒪_v` is compact, they
exist exactly when every `G(K_v)` has a maximal compact subgroup and, for almost all `v`, the
integral points of an integral model away from a finite set of places are one. -/
theorem exists_maximal_isCompact_finiteAdelicPoints_iff (hS : S.Finite) :
    (∃ P, Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
      IsCompact (P : Set (FiniteAdelicPoints R K H))) P) ↔
      (∀ v, ∃ P, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
        IsCompact (P : Set (LocalPoints R K H v))) P) ∧
      ∀ᶠ v in cofinite, Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
        IsCompact (P : Set (LocalPoints R K H v))) (M.level v) := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨U, hU, hUM, -⟩ := (M.maximal_isCompact_iff_exists_eq_productLevel hS).1 hP
    exact ⟨fun v ↦ ⟨U v, hU v⟩, ((M.eventually_le_level_iff_eventually_eq_level hS hU).1 hUM).mono
      fun v hv ↦ hv ▸ hU v⟩
  · rintro ⟨h, hM⟩
    choose P hP using h
    refine ⟨productLevel fun v ↦ if Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
      IsCompact (P : Set (LocalPoints R K H v))) (M.level v) then M.level v else P v,
      (M.maximal_isCompact_productLevel_iff hS).2 ⟨fun v ↦ ?_, hM.mono fun v hv ↦ by simp [hv]⟩⟩
    split_ifs with hv
    exacts [hv, hP v]

end Compact

end IntegralModel.SIntegerModel

namespace AdelicPoints

/-- **`G(𝔸_K)` has a maximal compact subgroup exactly when `G(𝔸_{K,f})` has one**, for `G` of finite
type over `K`. -/
theorem exists_maximal_isCompact_iff_exists_maximal_isCompact_finiteAdelicPoints
    [Algebra.FiniteType K H] :
    (∃ P, Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) P) ↔
      ∃ P, Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
        IsCompact (P : Set (FiniteAdelicPoints R K H))) P := by
  let e := infinitePlacesFiniteContinuousMulEquiv R K H
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨-, P', -, hP', -⟩ := Subgroup.maximal_isCompact_iff_exists_eq_prod.1
      ((Subgroup.maximal_isCompact_comap_iff e.symm).2 hP)
    exact ⟨P', hP'⟩
  · rintro ⟨P, hP⟩
    choose C _ hC using fun w : InfinitePlace K ↦
      exists_le_maximal_isCompact_infiniteLocalPoints (H := H) w (P := ⊥) (by simp)
    exact ⟨_, (Subgroup.maximal_isCompact_comap_iff e).2
      (Subgroup.maximal_isCompact_prod_iff.2 ⟨Subgroup.maximal_isCompact_pi_iff.2 hC, hP⟩)⟩

/-- Maximal compact subgroups of `G(K_v)` are open, for `G` of finite type over `K` and a finite
place `v` with `𝒪_v` compact. -/
theorem isOpen_of_maximal_isCompact_localPoints [Algebra.FiniteType K H]
    {v : HeightOneSpectrum R} [CompactSpace (v.adicCompletionIntegers K)]
    {P : Subgroup (LocalPoints R K H v)} (hP : Maximal (fun P : Subgroup (LocalPoints R K H v) ↦
      IsCompact (P : Set (LocalPoints R K H v))) P) : IsOpen (P : Set (LocalPoints R K H v)) := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have : Nonempty (CompactOpenSubgroup (LocalPoints R K H v)) :=
    ⟨M.levelCompactOpenSubgroup v (Set.notMem_empty v)⟩
  exact Subgroup.isOpen_of_maximal_isCompact hP

section Compact

variable [Algebra.FiniteType K H]
  [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  {C D : ∀ w, Subgroup (InfiniteLocalPoints K H w)} {U V : ∀ v, Subgroup (LocalPoints R K H v)}

/-- **Two maximal compact subgroups of `G(𝔸_{K,f})` have the same factor at almost all places**,
when every `𝒪_v` is compact and `G` is of finite type over `K`. -/
theorem eventually_eq_of_maximal_isCompact_productLevel
    (hU : Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
      IsCompact (P : Set (FiniteAdelicPoints R K H))) (productLevel U))
    (hV : Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
      IsCompact (P : Set (FiniteAdelicPoints R K H))) (productLevel V)) :
    ∀ᶠ v in cofinite, U v = V v := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have hM {W : ∀ v, Subgroup (LocalPoints R K H v)} (hW : Maximal
      (fun P : Subgroup (FiniteAdelicPoints R K H) ↦ IsCompact (P : Set (FiniteAdelicPoints R K H)))
      (productLevel W)) : ∀ᶠ v in cofinite, W v = M.level v := by
    obtain ⟨hW, hWM⟩ := (M.maximal_isCompact_productLevel_iff Set.finite_empty).1 hW
    exact (M.eventually_le_level_iff_eventually_eq_level Set.finite_empty hW).1 hWM
  filter_upwards [hM hU, hM hV] with v hUv hVv
  rw [hUv, hVv]

/-- **Two maximal compact subgroups of `G(𝔸_K)` have the same factor at almost all finite places**,
when every `𝒪_v` is compact and `G` is of finite type over `K`. -/
theorem eventually_eq_of_maximal_isCompact_placeProduct
    (hU : Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) (placeProduct C U))
    (hV : Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) (placeProduct D V)) :
    ∀ᶠ v in cofinite, U v = V v := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  exact eventually_eq_of_maximal_isCompact_productLevel
    ((M.maximal_isCompact_productLevel_iff Set.finite_empty).2
      ((M.maximal_isCompact_placeProduct_iff Set.finite_empty).1 hU).2)
    ((M.maximal_isCompact_productLevel_iff Set.finite_empty).2
      ((M.maximal_isCompact_placeProduct_iff Set.finite_empty).1 hV).2)

/-- **Maximal compact subgroups of `G(𝔸_{K,f})` are open**, when every `𝒪_v` is compact and `G` is
of finite type over `K`. -/
theorem isOpen_of_maximal_isCompact_finiteAdelicPoints {P : Subgroup (FiniteAdelicPoints R K H)}
    (hP : Maximal (fun P : Subgroup (FiniteAdelicPoints R K H) ↦
      IsCompact (P : Set (FiniteAdelicPoints R K H))) P) :
    IsOpen (P : Set (FiniteAdelicPoints R K H)) := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints R K H)) :=
    ⟨⟨⟨productLevel M.level, M.isOpen_productLevel M.isOpen_level (.of_forall fun _ ↦ le_rfl)⟩,
      M.isCompact_productLevel Set.finite_empty (fun v ↦ M.isCompact_level v (Set.notMem_empty v))
        (.of_forall fun _ ↦ le_rfl)⟩⟩
  exact Subgroup.isOpen_of_maximal_isCompact hP

/-- **The factors of a maximal compact subgroup of a reductive adelic group are hyperspecial at
almost all finite places.** Suppose that every `𝒪_v` is compact. Let `G` be connected reductive over
`K`, of characteristic zero, and let `∏_w C_w × ∏_v U_v` be a maximal compact subgroup of `G(𝔸_K)`.
Then there are a finite set `T` of finite places and a reductive integral model `𝓗` of `G` away from
`T` such that `U_v = 𝓗(𝒪_v)` for all finite places `v ∉ T`. -/
theorem exists_isReductive_forall_eq_localPoints [CharZero K]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    (hU : Maximal (fun P : Subgroup (AdelicPoints R K H) ↦
      IsCompact (P : Set (AdelicPoints R K H))) (placeProduct C U)) :
    ∃ (T : Finset (HeightOneSpectrum R)) (M : IntegralModel.SIntegerModel R K H (T : Set _)),
      M.IsReductive ∧ ∀ v (hv : v ∉ (T : Set (HeightOneSpectrum R))),
        U v = M.localPoints v hv := by
  classical
  obtain ⟨T, hT⟩ := IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨M, hM⟩ := hT T subset_rfl
  obtain ⟨-, hU, hUM⟩ := (M.maximal_isCompact_placeProduct_iff T.finite_toSet).1 hU
  have hE := eventually_cofinite.1
    ((M.eventually_le_level_iff_eventually_eq_level T.finite_toSet hU).1 hUM)
  have hTT' : (T : Set (HeightOneSpectrum R)) ⊆ ↑(T ∪ hE.toFinset) := by simp
  let : Algebra ((T : Set (HeightOneSpectrum R)).integer K)
      ((↑(T ∪ hE.toFinset) : Set (HeightOneSpectrum R)).integer K) :=
    (Subalgebra.inclusion (Set.integer_mono K hTT')).toRingHom.toAlgebra
  have : IsScalarTower ((T : Set (HeightOneSpectrum R)).integer K)
      ((↑(T ∪ hE.toFinset) : Set (HeightOneSpectrum R)).integer K) K :=
    .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨T ∪ hE.toFinset, M.enlarge _, hM.enlarge _, fun v hv ↦ ?_⟩
  have hvT : v ∉ (T : Set (HeightOneSpectrum R)) := fun h ↦ hv (hTT' h)
  rw [M.localPoints_enlarge _ v hv hvT, ← M.level_of_notMem hvT]
  by_contra h
  exact hv (by simp [h])

end Compact

/-! ### The general linear group -/

section GeneralLinear

open IntegralModel.SIntegerModel

variable {n : ℕ}

/-- For `GLₙ` and a finite place `v` with `𝒪_v` compact, the integral points `GLₙ(𝒪_v)` of the
standard model are a maximal compact subgroup of `GLₙ(K_v)`. -/
theorem maximal_isCompact_localPoints_generalLinear {S : Set (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} [CompactSpace (v.adicCompletionIntegers K)] (hv : v ∉ S) :
    Maximal (fun P : Subgroup (LocalPoints R K (GeneralLinear.coordinateHopfAlgebra K n) v) ↦
      IsCompact (P : Set (LocalPoints R K (GeneralLinear.coordinateHopfAlgebra K n) v)))
      ((generalLinear K n S).localPoints v hv) := by
  have h : (generalLinear K n S).localPoints v hv =
      (Matrix.GeneralLinearGroup.map (n := Fin n)
        (v.adicCompletionIntegers K).subtype).range.comap
        (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := v.adicCompletion K) n) := by
    ext g
    simpa using mem_localPoints_generalLinear_iff hv
  rw [h, Subgroup.maximal_isCompact_comap_iff]
  -- `𝒪_v` is by definition the valuation subring of the valuation on the completion `K_v`.
  have : CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
    inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))
  exact Valued.maximal_isCompact_range_generalLinearGroup_map_valuationSubring (Fin n)

variable (R K n) in
/-- **The standard maximal compact subgroup of `GLₙ(𝔸_K)`** is `∏_w C_w × ∏_v GLₙ(𝒪_v)`, where
`C_w` is the orthogonal group `O(n)` at a real place `w` and the unitary group `U(n)` at a complex
place. It is a maximal compact subgroup when every `𝒪_v` is compact
(`TauCeti.AdelicPoints.maximal_isCompact_generalLinearMaximalCompact`). -/
noncomputable def generalLinearMaximalCompact :
    Subgroup (AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :=
  placeProduct (fun w ↦ (w.maxCompact (Fin n)).comap (GeneralLinear.pointsMulEquiv n).toMonoidHom)
    fun v ↦ (generalLinear K n (∅ : Set (HeightOneSpectrum R))).localPoints v (Set.notMem_empty v)

variable (R K n) in
/-- The standard maximal compact subgroup of `GLₙ(𝔸_K)` is the product over all places of the
standard maximal compact subgroups at the infinite places and the integral points at the finite
places. -/
theorem generalLinearMaximalCompact_def :
    generalLinearMaximalCompact R K n =
      placeProduct
        (fun w ↦ (w.maxCompact (Fin n)).comap (GeneralLinear.pointsMulEquiv n).toMonoidHom)
        fun v ↦ (generalLinear K n (∅ : Set (HeightOneSpectrum R))).localPoints v
          (Set.notMem_empty v) :=
  (rfl)

/-- An adelic point of `GLₙ` lies in the standard maximal compact subgroup exactly when its matrix
is orthogonal at the real places, unitary at the complex places and in `GLₙ(𝒪_v)` at every finite
place `v`. -/
theorem mem_generalLinearMaximalCompact_iff
    {x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)} :
    x ∈ generalLinearMaximalCompact R K n ↔
      (∀ w, GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w x) ∈
        w.maxCompact (Fin n)) ∧
      ∀ v, GeneralLinear.pointsMulEquiv n (localProjection R K _ v x) ∈
        (Matrix.GeneralLinearGroup.map (n := Fin n)
          (v.adicCompletionIntegers K).subtype).range := by
  simp only [generalLinearMaximalCompact, mem_placeProduct, mem_localPoints_generalLinear_iff,
    Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

variable (R K n) in
/-- **The standard compact subgroup of `GLₙ(𝔸_K)` is a maximal compact subgroup** when every `𝒪_v`
is compact. -/
theorem maximal_isCompact_generalLinearMaximalCompact
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    Maximal (fun P : Subgroup (AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) ↦
      IsCompact (P : Set (AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))))
      (generalLinearMaximalCompact R K n) := by
  refine ((generalLinear K n ∅).maximal_isCompact_placeProduct_iff Set.finite_empty).2
    ⟨fun w ↦ ?_, fun v ↦ maximal_isCompact_localPoints_generalLinear _, .of_forall fun v ↦ ?_⟩
  · have h : (w.maxCompact (Fin n)).comap (GeneralLinear.pointsMulEquiv n).toMonoidHom =
        (w.maxCompact (Fin n)).comap
          (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n :
            InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w →* _) := by
      ext g
      simp
    rw [h]
    exact (Subgroup.maximal_isCompact_comap_iff _).2 InfinitePlace.maximal_isCompact_maxCompact
  · rw [level_of_notMem _ (Set.notMem_empty v)]

/-- An adelic point of `GLₙ` whose components at the infinite places and whose finite component are
upper triangular matrices is a point of the upper triangular subgroup. -/
private theorem mem_range_mapDomain_upperTriangular
    {x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hinf : ∀ w, GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w x) ∈
      upperTriangularGroup (Fin n) w.Completion)
    (hfin : GeneralLinear.pointsMulEquiv n (finiteProjection R K _ x) ∈
      upperTriangularGroup (Fin n) (FiniteAdeleRing R K)) :
    x ∈ ((GeneralLinear.UpperTriangular.coordinateMap K n).hom.mapDomain
      (A := AdeleRing R K)).range := by
  have hx : GeneralLinear.pointsMulEquiv n x ∈ upperTriangularGroup (Fin n) (AdeleRing R K) := by
    rw [UpperTriangularGroup.mem_iff] at hfin ⊢
    intro i j hij
    -- `AdeleRing R K` is a type synonym of the product of the infinite and the finite adeles, and
    -- the infinite adeles one of the product of the completions: compare the components.
    refine Prod.ext (funext fun w ↦ Eq.trans ?_ (Pi.zero_apply w).symm) ?_
    · simpa [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply]
        using (UpperTriangularGroup.mem_iff.1 (hinf w)) hij
    · simpa [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply]
        using hfin hij
  exact ⟨(GeneralLinear.UpperTriangular.pointsMulEquiv K n (A := AdeleRing R K)).symm ⟨_, hx⟩, by
    rw [GeneralLinear.UpperTriangular.mapDomain_coordinateMap_pointsMulEquiv_symm,
      MulEquiv.symm_apply_apply]⟩

/-- Permutation matrices lie in the standard maximal compact subgroup of `GLₙ(𝔸_K)`. -/
theorem pointsMulEquiv_symm_permutationGL_mem_generalLinearMaximalCompact
    (σ : Equiv.Perm (Fin n)) :
    (GeneralLinear.pointsMulEquiv (R := K) (A := AdeleRing R K) n).symm (permutationGL σ) ∈
      generalLinearMaximalCompact R K n := by
  refine mem_generalLinearMaximalCompact_iff.2 ⟨fun w ↦ ?_, fun v ↦ ⟨permutationGL σ, ?_⟩⟩
  · rw [infinitePlaceProjection_apply, infiniteLocalProjection_def, infiniteProjection_def,
      GeneralLinear.pointsMulEquiv_mapValue, GeneralLinear.pointsMulEquiv_mapValue,
      MulEquiv.apply_symm_apply, map_permutationGL, map_permutationGL,
      InfinitePlace.mem_maxCompact_iff, map_permutationGL,
      mem_unitarySubgroup_GL_iff_mem_unitaryGroup, permutationGL_coe]
    exact Matrix.permMatrix_mem_unitary _
  · rw [localProjection_apply, finiteLocalProjection_def, finiteProjection_def,
      GeneralLinear.pointsMulEquiv_mapValue, GeneralLinear.pointsMulEquiv_mapValue,
      MulEquiv.apply_symm_apply, map_permutationGL, map_permutationGL, map_permutationGL]

variable (R K n) in
/-- **The Iwasawa decomposition of `GLₙ(𝔸_K)`**: every adelic point of `GLₙ` is the product of a
point of the upper triangular subgroup and an element of the standard maximal compact subgroup. -/
theorem range_mapDomain_upperTriangular_mul_generalLinearMaximalCompact :
    (((GeneralLinear.UpperTriangular.coordinateMap K n).hom.mapDomain
        (A := AdeleRing R K)).range :
        Set (AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))) *
      (generalLinearMaximalCompact R K n : Set _) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  choose b hb k hk hbk using fun w : InfinitePlace K ↦
    InfinitePlace.exists_mem_upperTriangularGroup_mul_eq
      (GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w x))
  obtain ⟨u, hu, -⟩ := FiniteAdeleRing.exists_raisesDegree_mul_integralGL K
    (fun i : Fin n ↦ -(i : ℤ)) (GeneralLinear.pointsMulEquiv n (finiteProjection R K _ x)).val
  let c : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n) :=
    (infinitePlacesFiniteContinuousMulEquiv R K _).symm
      (fun w ↦ (GeneralLinear.pointsMulEquiv n).symm (k w),
        (GeneralLinear.pointsMulEquiv n).symm (FiniteAdeleRing.integralGL K (Fin n) u)⁻¹)
  have hcinf (w : InfinitePlace K) :
      GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w c) = k w := by
    rw [infinitePlaceProjection_infinitePlacesFiniteContinuousMulEquiv_symm,
      MulEquiv.apply_symm_apply]
  have hcfin : GeneralLinear.pointsMulEquiv n (finiteProjection R K _ c) =
      (FiniteAdeleRing.integralGL K (Fin n) u)⁻¹ := by
    rw [finiteProjection_infinitePlacesFiniteContinuousMulEquiv_symm, MulEquiv.apply_symm_apply]
  refine ⟨x * c⁻¹, mem_range_mapDomain_upperTriangular (fun w ↦ ?_) ?_, c,
    mem_generalLinearMaximalCompact_iff.2 ⟨fun w ↦ ?_, fun v ↦ ?_⟩, inv_mul_cancel_right x c⟩
  · simpa only [map_mul, map_inv, hcinf, ← hbk w, mul_inv_cancel_right] using hb w
  · rw [UpperTriangularGroup.mem_iff, map_mul, map_mul, map_inv, map_inv, hcfin, inv_inv,
      Units.val_mul]
    exact fun i j hij ↦ Matrix.raisesDegree_zero_iff_blockTriangular.1 hu
      (OrderDual.toDual_lt_toDual.2 (neg_lt_neg (Int.ofNat_lt.2 hij)))
  · exact (hcinf w).symm ▸ hk w
  · rw [localProjection_apply, finiteLocalProjection_def, GeneralLinear.pointsMulEquiv_mapValue,
      hcfin]
    exact FiniteAdeleRing.mem_range_integralGL_iff_forall_place.1 (inv_mem ⟨u, rfl⟩) v

end GeneralLinear

end AdelicPoints

end TauCeti
