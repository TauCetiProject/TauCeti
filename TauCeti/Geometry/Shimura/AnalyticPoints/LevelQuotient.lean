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
public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Change of level as a finite quotient

Let `(G, X)` be a pure Shimura datum and `K' ≤ K` subgroups of `G(𝔸_f)`. If `K'` is normal in `K`,
then `k ∈ K` acts on `Sh_{K'}(G, X)` by `[x, a]_{K'} ↦ [x, a k⁻¹]_{K'}`. Elements of `K'` act
trivially, so this is an action of `K / K'` by homeomorphisms over `Sh_K(G, X)`, that is, by deck
transformations of the change-of-level map `Sh_{K'}(G, X) → Sh_K(G, X)`. Its orbits are the fibres
of the change-of-level map, so `Sh_K(G, X)` is the orbit space of `Sh_{K'}(G, X)` under the image
of `K / K'` in the deck group. This image is the group acting effectively; it can be a proper
quotient of `K / K'`, and it need not be the whole deck group when `Sh_{K'}(G, X)` is disconnected.

For an arbitrary `K' ≤ K` of finite index, the fibre over `[x, a]_K` is the image of
`K / K' → Sh_{K'}(G, X)`, `k ↦ [x, a k]_{K'}`, so it is finite with at most `[K : K']` points.
Passing to the normal core of `K'` in `K`, the image of a closed set is the image of a finite union
of translates of a closed set, so it is closed. Hence the change-of-level map is proper. When `K` is
compact and `K'` is open, as for levels of a Shimura variety, the index `[K : K']` is finite by
`Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints.levelAction`: the action of `K / K'` on `Sh_{K'}(G, X)` by deck
  transformations of `Sh_{K'}(G, X) → Sh_K(G, X)`.
* `TauCeti.Shimura.AnalyticPoints.levelActionQuotientHomeomorph`: the orbit space of `Sh_{K'}(G, X)`
  under the image of `K / K'` is homeomorphic to `Sh_K(G, X)`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.levelMap_eq_levelMap_iff_exists_levelAction`: the fibres of the
  change-of-level map are the orbits of `K / K'`.
* `TauCeti.Shimura.AnalyticPoints.finite_preimage_levelMap`,
  `TauCeti.Shimura.AnalyticPoints.ncard_preimage_levelMap_le`: the fibres are finite, with at most
  `[K : K']` points.
* `TauCeti.Shimura.AnalyticPoints.isClosedMap_levelMap`,
  `TauCeti.Shimura.AnalyticPoints.isProperMap_levelMap`: the change-of-level map is closed and
  proper.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 58–59.
-/

public section

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.AnalyticPoints

open AdelicPoints.LocallySymmetricSpace

noncomputable section

variable {D : PureDatum} {K K' : Subgroup D.FiniteAdelicPoints}

/-! ### The action of `K / K'` -/

/-- Right translation by the inverse of `k ∈ K` is a homeomorphism of `Sh_{K'}(G, X)` over
`Sh_K(G, X)` when `K'` is normal in `K`. -/
private def levelActionAux (hK : K' ≤ K) [(K'.subgroupOf K).Normal] :
    K →* deck (levelMap (E := D.Point) hK) where
  toFun k :=
    ⟨translate (k : D.FiniteAdelicPoints)⁻¹ fun x ↦ by
      rw [inv_inv]
      exact (Subgroup.mem_normalizer_iff.1
        (Subgroup.le_normalizer_of_normal_subgroupOf hK k.property) x),
      deck.mem_iff.2 <| by ext x a; simp [mk_mul_of_mem x a (inv_mem k.property)]⟩
  map_one' := by ext s; cases s using ind; simp
  map_mul' k l := by ext s; cases s using ind; simp [mul_assoc]

/-- **The action of `K / K'` on `Sh_{K'}(G, X)`.** For `K'` normal in `K`, the class of `k ∈ K`
acts by `[x, a]_{K'} ↦ [x, a k⁻¹]_{K'}`, a deck transformation of the change-of-level map
`Sh_{K'}(G, X) → Sh_K(G, X)`. -/
def levelAction (hK : K' ≤ K) [(K'.subgroupOf K).Normal] :
    K ⧸ K'.subgroupOf K →* deck (levelMap (E := D.Point) hK) :=
  QuotientGroup.lift _ (levelActionAux hK) fun k hk ↦ by
    ext s
    cases s using ind
    simp [levelActionAux, mk_mul_of_mem _ _ (inv_mem (Subgroup.mem_subgroupOf.1 hk))]

/-- The class of `k ∈ K` sends `[x, a]_{K'}` to `[x, a k⁻¹]_{K'}`. -/
theorem levelAction_smul_mk (hK : K' ≤ K) [(K'.subgroupOf K).Normal] (k : K) (x : D.Point)
    (a : D.FiniteAdelicPoints) :
    levelAction hK (k : K ⧸ K'.subgroupOf K) • mk K' x a =
      mk K' x (a * (k : D.FiniteAdelicPoints)⁻¹) := by
  simp [levelAction, levelActionAux, Subgroup.smul_def, Homeomorph.smul_def]

/-- The action of `K / K'` commutes with the change-of-level map to `Sh_K(G, X)`. -/
theorem levelMap_levelAction_smul (hK : K' ≤ K) [(K'.subgroupOf K).Normal]
    (σ : K ⧸ K'.subgroupOf K) (s : AnalyticPoints D K') :
    levelMap hK (levelAction hK σ • s) = levelMap hK s :=
  deck.proj_smul _ s

/-- **The fibres of a normal change of level are the orbits of `K / K'`.** -/
theorem levelMap_eq_levelMap_iff_exists_levelAction (hK : K' ≤ K) [(K'.subgroupOf K).Normal]
    {s t : AnalyticPoints D K'} :
    levelMap hK t = levelMap hK s ↔ ∃ σ : K ⧸ K'.subgroupOf K, levelAction hK σ • s = t := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ levelMap_levelAction_smul hK σ s⟩
  cases s using ind with | mk x a
  obtain ⟨k, hk, rfl⟩ := (levelMap_eq_mk_iff hK).1 (h.trans (levelMap_mk hK x a))
  exact ⟨((⟨k, hk⟩⁻¹ : K) : K ⧸ K'.subgroupOf K), by rw [levelAction_smul_mk]; simp⟩

/-- **`Sh_K(G, X)` is the orbit space of `Sh_{K'}(G, X)`.** For `K'` normal in `K`, the orbit space
of `Sh_{K'}(G, X)` under the image of `K / K'` in the deck group of the change-of-level map is
homeomorphic to `Sh_K(G, X)`, by the map induced by change of level. -/
def levelActionQuotientHomeomorph (hK : K' ≤ K) [(K'.subgroupOf K).Normal] :
    MulAction.orbitRel.Quotient (levelAction (D := D) hK).range (AnalyticPoints D K') ≃ₜ
      AnalyticPoints D K :=
  (isOpenQuotientMap_levelMap hK).isQuotientMap.orbitRelQuotientHomeomorph fun s t ↦ by
    rw [MulAction.mem_orbit_iff, levelMap_eq_levelMap_iff_exists_levelAction]
    simp [Subgroup.smul_def]

/-- The orbit-space homeomorphism sends the orbit of `s` to the image of `s` in `Sh_K(G, X)`. -/
@[simp]
theorem levelActionQuotientHomeomorph_mk (hK : K' ≤ K) [(K'.subgroupOf K).Normal]
    (s : AnalyticPoints D K') :
    levelActionQuotientHomeomorph hK (Quotient.mk _ s) = levelMap hK s :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ s

/-! ### Finiteness and properness -/

/-- The fibre of a change-of-level map over `[x, a]_K` is the image of
`K / K' → Sh_{K'}(G, X)`, `k ↦ [x, a k]_{K'}`. -/
private theorem preimage_levelMap_mk (hK : K' ≤ K) (x : D.Point) (a : D.FiniteAdelicPoints) :
    levelMap hK ⁻¹' {mk K x a} = Set.range fun σ : K ⧸ K'.subgroupOf K ↦
      Quotient.liftOn' σ (fun k : K ↦ mk K' x (a * (k : D.FiniteAdelicPoints))) fun k l hkl ↦ by
        rw [← mk_mul_of_mem x (a * (k : D.FiniteAdelicPoints)) (Subgroup.mem_subgroupOf.1
          (QuotientGroup.leftRel_apply.1 hkl))]
        simp [mul_assoc] := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, levelMap_eq_mk_iff, Set.mem_range]
  exact ⟨fun ⟨k, hk, hs⟩ ↦ ⟨((⟨k, hk⟩ : K) : K ⧸ K'.subgroupOf K), hs⟩, fun ⟨σ, hσ⟩ ↦ by
    induction σ using QuotientGroup.induction_on with | _ k
    exact ⟨k, k.property, hσ⟩⟩

/-- **The fibres of a change of level are finite.** If `K'` has finite index in `K`, every fibre of
`Sh_{K'}(G, X) → Sh_K(G, X)` is finite. -/
theorem finite_preimage_levelMap (hK : K' ≤ K) [K'.IsFiniteRelIndex K] (s : AnalyticPoints D K) :
    (levelMap hK ⁻¹' {s}).Finite := by
  cases s using ind with | mk x a
  rw [preimage_levelMap_mk]
  exact Set.finite_range _

/-- **A bound on the fibres of a change of level.** Every fibre of
`Sh_{K'}(G, X) → Sh_K(G, X)` has at most `[K : K']` points. -/
theorem ncard_preimage_levelMap_le (hK : K' ≤ K) [K'.IsFiniteRelIndex K]
    (s : AnalyticPoints D K) : (levelMap hK ⁻¹' {s}).ncard ≤ K'.relIndex K := by
  cases s using ind with | mk x a
  rw [preimage_levelMap_mk, ← Set.image_univ, Subgroup.relIndex, Subgroup.index]
  exact (Set.ncard_image_le Set.finite_univ).trans (Set.ncard_univ _).le

/-- A normal change of level of finite index is a closed map: the target is the orbit space of a
finite group, and the orbit map of a finite group is closed. -/
private theorem isClosedMap_levelMap_of_normal (hK : K' ≤ K) [(K'.subgroupOf K).Normal]
    [K'.IsFiniteRelIndex K] : IsClosedMap (levelMap (E := D.Point) hK) := by
  -- With the discrete topology, the finite image of `K / K'` is compact and acts continuously.
  let : TopologicalSpace (levelAction (D := D) hK).range := ⊥
  have : DiscreteTopology (levelAction (D := D) hK).range := ⟨rfl⟩
  have : Finite (levelAction (D := D) hK).range := Set.finite_range (levelAction hK)
  have : ContinuousSMul (levelAction (D := D) hK).range (AnalyticPoints D K') :=
    ⟨continuous_prod_of_discrete_left.2 fun σ ↦
      (Homeomorph.smul (σ : deck (levelMap (E := D.Point) hK))).continuous⟩
  convert (levelActionQuotientHomeomorph hK).isClosedMap.comp MulAction.isClosedMap_quotient using 1
  exact funext fun s ↦ (levelActionQuotientHomeomorph_mk hK s).symm

/-- **A change of level is a closed map.** If `K'` has finite index in `K`, then
`Sh_{K'}(G, X) → Sh_K(G, X)` is closed. -/
theorem isClosedMap_levelMap (hK : K' ≤ K) [K'.IsFiniteRelIndex K] :
    IsClosedMap (levelMap (E := D.Point) hK) := by
  let N := (K'.subgroupOf K).normalCore.map K.subtype
  have hNK : N ≤ K := Subgroup.map_subtype_le _
  have hN : N.subgroupOf K = (K'.subgroupOf K).normalCore :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective _
  have hNK' : N ≤ K' := fun g hg ↦ by
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
    exact Subgroup.mem_subgroupOf.1 ((K'.subgroupOf K).normalCore_le hk)
  have : (N.subgroupOf K).Normal := hN ▸ inferInstance
  have : N.IsFiniteRelIndex K :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.2 (hN ▸ inferInstance)
  refine IsClosedMap.of_comp_surjective (isOpenQuotientMap_levelMap hNK').surjective
    (isOpenQuotientMap_levelMap hNK').continuous ?_
  rw [levelMap_comp_levelMap]
  exact isClosedMap_levelMap_of_normal hNK

/-- **A change of level is proper.** If `K'` has finite index in `K`, then
`Sh_{K'}(G, X) → Sh_K(G, X)` is a proper map. -/
theorem isProperMap_levelMap (hK : K' ≤ K) [K'.IsFiniteRelIndex K] :
    IsProperMap (levelMap (E := D.Point) hK) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨(isOpenQuotientMap_levelMap hK).continuous, isClosedMap_levelMap hK,
      fun s ↦ (finite_preimage_levelMap hK s).isCompact⟩

end

end TauCeti.Shimura.AnalyticPoints
