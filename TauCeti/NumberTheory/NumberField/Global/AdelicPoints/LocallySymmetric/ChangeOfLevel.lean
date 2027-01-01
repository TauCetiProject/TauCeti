/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Change of level as a finite quotient

Let `X_U = G(K)\(E × G(𝔸_{K,f})/U)` be the locally symmetric space of an affine group `G` over `K`
at the level `U`, with archimedean factor `E`, and let `U' ≤ U` be subgroups of `G(𝔸_{K,f})`. If
`U'` is normal in `U`, then `u ∈ U` acts on `X_{U'}` by `[x, a]_{U'} ↦ [x, a u⁻¹]_{U'}`. Elements of
`U'` act trivially, so this is an action of `U / U'` by homeomorphisms over `X_U`, that is, by deck
transformations of the level map `X_{U'} → X_U`. Its orbits are the fibres of the level map, so
`X_U` is the orbit space of `X_{U'}` under the image of `U / U'` in the deck group. This image is
the group acting effectively; it can be a proper quotient of `U / U'`, and it need not be the whole
deck group when `X_{U'}` is disconnected.

For an arbitrary `U' ≤ U` of finite index, the fibre over `[x, a]_U` is the image of
`U / U' → X_{U'}`, `u ↦ [x, a u]_{U'}`, so it is finite with at most `[U : U']` points. Passing to
the normal core of `U'` in `U`, the image of a closed set is the image of a finite union of
translates of a closed set, so it is closed. Hence the level map is proper. When `U` is compact and
`U'` is open, as for the levels of a Shimura variety, the index `[U : U']` is finite by
`Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact`.

## Main definitions

* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelAction`: the action of `U / U'` on `X_{U'}` by
  deck transformations of `X_{U'} → X_U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelActionQuotientHomeomorph`: the orbit space of
  `X_{U'}` under the image of `U / U'` is homeomorphic to `X_U`.

## Main results

* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_eq_levelMap_iff_exists_levelAction`: the
  fibres of the level map are the orbits of `U / U'`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.finite_preimage_levelMap`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.ncard_preimage_levelMap_le`: the fibres are finite,
  with at most `[U : U']` points.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.isClosedMap_levelMap`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.isProperMap_levelMap`: the level map is closed and
  proper.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 58–59,
  for the case of a Shimura variety.
-/

public section

open IsDedekindDomain

namespace TauCeti.AdelicPoints.LocallySymmetricSpace

noncomputable section

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E]
  {U U' : Subgroup (FiniteAdelicPoints R K H)}

/-! ### Finiteness of the fibres -/

/-- The fibre of a level map over `[x, a]_U` is the image of `U / U' → X_{U'}`,
`u ↦ [x, a u]_{U'}`. -/
private theorem preimage_levelMap_mk (hU : U' ≤ U) (x : E) (a : FiniteAdelicPoints R K H) :
    levelMap hU ⁻¹' {mk U x a} = Set.range fun σ : U ⧸ U'.subgroupOf U ↦
      Quotient.liftOn' σ (fun u : U ↦ mk U' x (a * (u : FiniteAdelicPoints R K H)))
        fun u v huv ↦ by
          rw [← mk_mul_of_mem x (a * (u : FiniteAdelicPoints R K H)) (Subgroup.mem_subgroupOf.1
            (QuotientGroup.leftRel_apply.1 huv))]
          simp [mul_assoc] := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, levelMap_eq_mk_iff, Set.mem_range]
  exact ⟨fun ⟨u, hu, hs⟩ ↦ ⟨((⟨u, hu⟩ : U) : U ⧸ U'.subgroupOf U), hs⟩, fun ⟨σ, hσ⟩ ↦ by
    induction σ using QuotientGroup.induction_on with | _ u
    exact ⟨u, u.property, hσ⟩⟩

/-- **The fibres of a change of level are finite.** If `U'` has finite index in `U`, every fibre of
`X_{U'} → X_U` is finite. -/
theorem finite_preimage_levelMap (hU : U' ≤ U) [U'.IsFiniteRelIndex U]
    (s : LocallySymmetricSpace E U) : (levelMap hU ⁻¹' {s}).Finite := by
  cases s with | mk x a
  rw [preimage_levelMap_mk]
  exact Set.finite_range _

/-- **A bound on the fibres of a change of level.** If `U'` has finite index in `U`, every fibre of
`X_{U'} → X_U` has at most `[U : U']` points. -/
theorem ncard_preimage_levelMap_le (hU : U' ≤ U) [U'.IsFiniteRelIndex U]
    (s : LocallySymmetricSpace E U) : (levelMap hU ⁻¹' {s}).ncard ≤ U'.relIndex U := by
  cases s with | mk x a
  rw [preimage_levelMap_mk, ← Set.image_univ, Subgroup.relIndex, Subgroup.index]
  exact (Set.ncard_image_le Set.finite_univ).trans (Set.ncard_univ _).le

variable [TopologicalSpace E]

/-! ### The action of `U / U'` -/

/-- Right translation by the inverse of `u ∈ U` is a homeomorphism of `X_{U'}` over `X_U` when `U'`
is normal in `U`. -/
private def levelActionAux (hU : U' ≤ U) [(U'.subgroupOf U).Normal] :
    U →* deck (levelMap (E := E) hU) where
  toFun u :=
    ⟨translate (u : FiniteAdelicPoints R K H)⁻¹ fun x ↦ by
      rw [inv_inv]
      exact (Subgroup.mem_normalizer_iff.1
        (Subgroup.le_normalizer_of_normal_subgroupOf hU u.property) x),
      deck.mem_iff.2 <| by ext x a; simp [mk_mul_of_mem x a (inv_mem u.property)]⟩
  map_one' := by ext s; cases s; simp
  map_mul' u v := by ext s; cases s; simp [mul_assoc]

/-- **The action of `U / U'` on `X_{U'}`.** For `U'` normal in `U`, the class of `u ∈ U` acts by
`[x, a]_{U'} ↦ [x, a u⁻¹]_{U'}`, a deck transformation of the level map `X_{U'} → X_U`. -/
def levelAction (hU : U' ≤ U) [(U'.subgroupOf U).Normal] :
    U ⧸ U'.subgroupOf U →* deck (levelMap (E := E) hU) :=
  QuotientGroup.lift _ (levelActionAux hU) fun u hu ↦ by
    ext s
    cases s
    simp [levelActionAux, mk_mul_of_mem _ _ (inv_mem (Subgroup.mem_subgroupOf.1 hu))]

/-- The class of `u ∈ U` sends `[x, a]_{U'}` to `[x, a u⁻¹]_{U'}`. -/
theorem levelAction_smul_mk (hU : U' ≤ U) [(U'.subgroupOf U).Normal] (u : U) (x : E)
    (a : FiniteAdelicPoints R K H) :
    levelAction (E := E) hU (u : U ⧸ U'.subgroupOf U) • mk U' x a =
      mk U' x (a * (u : FiniteAdelicPoints R K H)⁻¹) := by
  simp [levelAction, levelActionAux, Subgroup.smul_def, Homeomorph.smul_def]

/-- The action of `U / U'` commutes with the level map to `X_U`. -/
theorem levelMap_levelAction_smul (hU : U' ≤ U) [(U'.subgroupOf U).Normal]
    (σ : U ⧸ U'.subgroupOf U) (s : LocallySymmetricSpace E U') :
    levelMap hU (levelAction (E := E) hU σ • s) = levelMap hU s :=
  deck.proj_smul _ s

/-- **The fibres of a normal change of level are the orbits of `U / U'`.** -/
theorem levelMap_eq_levelMap_iff_exists_levelAction (hU : U' ≤ U) [(U'.subgroupOf U).Normal]
    {s t : LocallySymmetricSpace E U'} :
    levelMap hU t = levelMap hU s ↔
      ∃ σ : U ⧸ U'.subgroupOf U, levelAction (E := E) hU σ • s = t := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ levelMap_levelAction_smul hU σ s⟩
  cases s with | mk x a
  obtain ⟨u, hu, rfl⟩ := (levelMap_eq_mk_iff hU).1 (h.trans (levelMap_mk hU x a))
  exact ⟨((⟨u, hu⟩⁻¹ : U) : U ⧸ U'.subgroupOf U), by rw [levelAction_smul_mk]; simp⟩

/-- **`X_U` is the orbit space of `X_{U'}`.** For `U'` normal in `U`, the orbit space of `X_{U'}`
under the image of `U / U'` in the deck group of the level map is homeomorphic to `X_U`, by the map
induced by the level map. -/
def levelActionQuotientHomeomorph (hU : U' ≤ U) [(U'.subgroupOf U).Normal] :
    MulAction.orbitRel.Quotient (levelAction (E := E) hU).range (LocallySymmetricSpace E U') ≃ₜ
      LocallySymmetricSpace E U :=
  (isOpenQuotientMap_levelMap hU).isQuotientMap.orbitRelQuotientHomeomorph fun s t ↦ by
    rw [MulAction.mem_orbit_iff, levelMap_eq_levelMap_iff_exists_levelAction]
    simp [Subgroup.smul_def]

/-- The orbit-space homeomorphism sends the orbit of `s` to the image of `s` in `X_U`. -/
@[simp]
theorem levelActionQuotientHomeomorph_mk (hU : U' ≤ U) [(U'.subgroupOf U).Normal]
    (s : LocallySymmetricSpace E U') :
    levelActionQuotientHomeomorph hU (Quotient.mk _ s) = levelMap hU s :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ s

/-! ### Properness -/

/-- A normal change of level of finite index is a closed map: the target is the orbit space of a
finite group, and the orbit map of a finite group is closed. -/
private theorem isClosedMap_levelMap_of_normal (hU : U' ≤ U) [(U'.subgroupOf U).Normal]
    [U'.IsFiniteRelIndex U] : IsClosedMap (levelMap (E := E) hU) := by
  -- With the discrete topology, the finite image of `U / U'` is compact and acts continuously.
  let : TopologicalSpace (levelAction (E := E) hU).range := ⊥
  have : DiscreteTopology (levelAction (E := E) hU).range := ⟨rfl⟩
  have : Finite (levelAction (E := E) hU).range := Set.finite_range (levelAction (E := E) hU)
  have : ContinuousSMul (levelAction (E := E) hU).range (LocallySymmetricSpace E U') :=
    ⟨continuous_prod_of_discrete_left.2 fun σ ↦
      (Homeomorph.smul (σ : deck (levelMap (E := E) hU))).continuous⟩
  convert (levelActionQuotientHomeomorph hU).isClosedMap.comp
    (MulAction.isClosedMap_quotient (α := (levelAction (E := E) hU).range)) using 1
  exact funext fun s ↦ (levelActionQuotientHomeomorph_mk hU s).symm

/-- **A change of level is a closed map.** If `U'` has finite index in `U`, then `X_{U'} → X_U` is
closed. -/
theorem isClosedMap_levelMap (hU : U' ≤ U) [U'.IsFiniteRelIndex U] :
    IsClosedMap (levelMap (E := E) hU) := by
  let N := (U'.subgroupOf U).normalCore.map U.subtype
  have hNU : N ≤ U := Subgroup.map_subtype_le _
  have hN : N.subgroupOf U = (U'.subgroupOf U).normalCore :=
    Subgroup.comap_map_eq_self_of_injective U.subtype_injective _
  have hNU' : N ≤ U' := fun g hg ↦ by
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hg
    exact Subgroup.mem_subgroupOf.1 ((U'.subgroupOf U).normalCore_le hu)
  have : (N.subgroupOf U).Normal := hN ▸ inferInstance
  have : N.IsFiniteRelIndex U :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.2 (hN ▸ inferInstance)
  refine IsClosedMap.of_comp_surjective (isOpenQuotientMap_levelMap hNU').surjective
    (isOpenQuotientMap_levelMap hNU').continuous ?_
  rw [levelMap_comp_levelMap]
  exact isClosedMap_levelMap_of_normal hNU

/-- **A change of level is proper.** If `U'` has finite index in `U`, then `X_{U'} → X_U` is a
proper map. -/
theorem isProperMap_levelMap (hU : U' ≤ U) [U'.IsFiniteRelIndex U] :
    IsProperMap (levelMap (E := E) hU) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨(isOpenQuotientMap_levelMap hU).continuous, isClosedMap_levelMap hU,
      fun s ↦ (finite_preimage_levelMap hU s).isCompact⟩

end

end TauCeti.AdelicPoints.LocallySymmetricSpace
