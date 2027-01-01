/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import TauCeti.Topology.Instances.Matrix

/-!
# Compact open pro-`p` subgroups over nonarchimedean local fields

Let `E` be a nonarchimedean local field of residue characteristic `p`, and `𝒢` an affine group of
finite type over its valuation ring `𝒪`. The first congruence subgroup of `𝒢(𝒪)` is a pro-`p` group,
and its image in `𝒢(E)` is compact and open. For `𝒢 = GL_m` this gives a compact open pro-`p`
subgroup of the group of invertible matrices over `E`.

## Main results

* `TauCeti.HopfAlgebra.exists_openSubgroup_isCompact_isProP`: `𝒢(E)` has a compact open pro-`p`
  subgroup.
* `TauCeti.GeneralLinear.exists_openSubgroup_isCompact_isProP`: `GL_m(E)` has a compact open
  pro-`p` subgroup.
* `TauCeti.GeneralLinear.hasCofinalUnitProOrder`: arbitrarily small compact open subgroups of
  `GL_m(E)` have pro-order invertible in `A`, if the order of the residue field is a unit in `A`.
* `TauCeti.GeneralLinear.exists_map_ker_map_quotientMk_subset_hasUnitProOrder`: if `GL_m(E)` has
  arbitrarily small compact open subgroups of pro-order invertible in `A`, then arbitrarily small
  principal congruence subgroups have this property.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic groups and number theory*, vol. 1,
  2nd ed. (2023), §3.1, p. 126, and Lemma 3.38, p. 160.
-/

public section

open Topology WithConv
open scoped ValuativeRel

namespace TauCeti

namespace HopfAlgebra

/-- Let `𝒢 = Spec A` be an affine group of finite type over the valuation ring of a nonarchimedean
local field `E` with residue characteristic `p`. Then `𝒢(E)` has a compact open pro-`p` subgroup. -/
theorem exists_openSubgroup_isCompact_isProP {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (A : Type*) [CommRing A]
    [_root_.HopfAlgebra 𝒪[E] A] [Algebra.FiniteType 𝒪[E] A] (p : ℕ) [CharP 𝓀[E] p] :
    ∃ U : OpenSubgroup (WithConv (A →ₐ[𝒪[E]] E)), IsCompact (U : Set (WithConv (A →ₐ[𝒪[E]] E))) ∧
      IsProP p U := by
  -- Take the image of the first congruence subgroup of `𝒢(𝒪[E])`.
  let ι : WithConv (A →ₐ[𝒪[E]] 𝒪[E]) →* WithConv (A →ₐ[𝒪[E]] E) :=
    AlgHom.mapValue (Algebra.ofId 𝒪[E] E)
  have hι : IsOpenEmbedding ι := PointTopology.isOpenEmbedding_mapValue_integer
  let C := congruenceSubgroup 𝒪[E] A 𝓂[E]
  have hC : IsOpen (C : Set (WithConv (A →ₐ[𝒪[E]] 𝒪[E]))) := by
    simpa using isOpen_congruenceSubgroup_maximalIdeal_pow (k := 𝒪[E]) (H := A) (R := 𝒪[E]) 1
  refine ⟨⟨C.map ι, hι.isOpenMap _ hC⟩, ?_, ?_⟩
  · exact PointTopology.isCompact_range_mapValue_integer.of_isClosed_subset
      (PointTopology.isClosedEmbedding_mapValue_integer.isClosedMap _
        (Subgroup.isClosed_of_isOpen C hC)) (Set.image_subset_range _ _)
  · exact (isProP_congruenceSubgroup_maximalIdeal (k := 𝒪[E]) (H := A) (R := 𝒪[E])
      p).of_surjective (ι.subgroupMap C) ((hι.continuous.comp continuous_subtypeVal).subtype_mk _)
      (ι.subgroupMap_surjective C)

end HopfAlgebra

namespace GeneralLinear

/-- Over a nonarchimedean local field `E` of residue characteristic `p`, the group `GL_m(E)` has a
compact open pro-`p` subgroup, for every finite index type `m`. -/
theorem exists_openSubgroup_isCompact_isProP (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (m : Type*) [Fintype m] [DecidableEq m]
    (p : ℕ) [CharP 𝓀[E] p] :
    ∃ U : OpenSubgroup (Matrix.GeneralLinearGroup m E),
      IsCompact (U : Set (Matrix.GeneralLinearGroup m E)) ∧ IsProP p U := by
  obtain ⟨U, hUc, hU⟩ := HopfAlgebra.exists_openSubgroup_isCompact_isProP (E := E)
    (coordinateHopfAlgebra 𝒪[E] (Fintype.card m)) p
  let e := (pointsContinuousMulEquiv (k := 𝒪[E]) (R := E) (Fintype.card m)).trans
    (Matrix.GeneralLinearGroup.reindexContinuousMulEquiv E (Fintype.equivFin m).symm)
  -- The image of `U` under `e`.
  refine ⟨⟨_, ?_⟩, ?_, hU.of_equiv (e.subgroupMap U.toSubgroup)⟩
  · exact e.toHomeomorph.isOpenMap _ U.isOpen
  · exact hUc.image e.continuous

/-- If the order of the residue field of `E` is a unit in `A`, then the compact open subgroups of
`GL_m(E)` of invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder {A : Type*} [Semiring A] (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (m : Type*) [Fintype m] [DecidableEq m]
    (hq : IsUnit (Nat.card 𝓀[E] : A)) :
    HasCofinalUnitProOrder A (Matrix.GeneralLinearGroup m E) := by
  obtain ⟨U, hUc, hU⟩ := exists_openSubgroup_isCompact_isProP E m (ringChar 𝓀[E])
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  -- The residue characteristic divides the order of the residue field, so it is a unit in `A`.
  exact U.hasCofinalUnitProOrder_iff.1 <| HasUnitProOrder.hasCofinalUnitProOrder <|
    hU.hasUnitProOrder <| hq.natCast_of_dvd <| ringChar_dvd_natCard _

/-- **Small principal congruence subgroups of invertible pro-order.** Let `GL_m(E)` have arbitrarily
small compact open subgroups of pro-order invertible in `A`, for instance because the order of the
residue field of `E` is a unit in `A` (`TauCeti.GeneralLinear.hasCofinalUnitProOrder`). Then every
neighbourhood of `1` in `GL_m(E)` contains the image of the principal congruence subgroup of some
level `𝓂[E] ^ r`, `r ≠ 0`, of invertible pro-order in `A`. -/
theorem exists_map_ker_map_quotientMk_subset_hasUnitProOrder {A : Type*} [Semiring A] {E : Type*}
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {m : Type*}
    [Fintype m] [DecidableEq m] (hA : HasCofinalUnitProOrder A (Matrix.GeneralLinearGroup m E))
    {s : Set (Matrix.GeneralLinearGroup m E)} (hs : s ∈ 𝓝 1) :
    ∃ r ≠ 0, ((Matrix.GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (𝓂[E] ^ r))).ker.map
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[E] E)) : Set _) ⊆ s ∧
      HasUnitProOrder A ((Matrix.GeneralLinearGroup.map (n := m)
        (Ideal.Quotient.mk (𝓂[E] ^ r))).ker.map
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[E] E))) := by
  obtain ⟨U, hUc, hU, hUs⟩ := hA.exists_openSubgroup_subset hs
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhds_one_map_ker_map_quotientMk m E).mem_iff.1
    (U.isOpen.mem_nhds U.one_mem)
  exact ⟨r, hr, hrU.trans hUs,
    hU.mono_openSubgroup (H := ⟨_, isOpen_map_ker_map_quotientMk r⟩) hUc hrU⟩

end GeneralLinear

end TauCeti
