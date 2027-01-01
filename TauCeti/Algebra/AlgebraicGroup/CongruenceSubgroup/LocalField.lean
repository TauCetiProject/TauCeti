/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.NumberTheory.LocalField.GeneralLinear
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Instances.Matrix

/-!
# Compact open pro-`p` subgroups over nonarchimedean local fields

Let `E` be a nonarchimedean local field of residue characteristic `p`, and `𝒢` an affine group of
finite type over its valuation ring `𝒪`. The first congruence subgroup of `𝒢(𝒪)` is a pro-`p` group.
So the images in `𝒢(E)` of the congruence subgroups of the levels `𝔪 ^ m` with `m ≥ 1`, for the
maximal ideal `𝔪` of `𝒪`, are compact open pro-`p` subgroups, and they are arbitrarily small. For `𝒢
= GL_m` this gives a compact open pro-`p` subgroup of the group of invertible matrices over `E`, and
so arbitrarily small compact open subgroups of `GL_m(E)`, and of every open subgroup of it, whose
pro-order is invertible wherever the order of the residue field is. An affine group of finite type
over `E` is a closed subgroup of some `GL_n`, so its group of points over `E` also has arbitrarily
small compact open subgroups whose pro-order is invertible in a ring where `p` is a unit.

## Main results

* `TauCeti.HopfAlgebra.exists_openSubgroup_eq_map_congruenceSubgroup`: every neighbourhood of the
  identity in `𝒢(E)` contains the image of a congruence subgroup, which is compact, open and
  pro-`p`.
* `TauCeti.HopfAlgebra.exists_openSubgroup_isCompact_isProP`: `𝒢(E)` has a compact open pro-`p`
  subgroup.
* `TauCeti.GeneralLinear.exists_openSubgroup_isCompact_isProP`: `GL_m(E)` has a compact open
  pro-`p` subgroup.
* `TauCeti.GeneralLinear.hasCofinalUnitProOrder`: arbitrarily small compact open subgroups of
  `GL_m(E)` have pro-order invertible in `A`, if the order of the residue field is a unit in `A`.
* `TauCeti.GeneralLinear.hasCofinalUnitProOrder_of_charZero`: this holds for every division semiring
  `A` of characteristic zero.
* `TauCeti.hasCofinalUnitProOrder_unitDetSubgroup`: the same for the subgroup of the matrices whose
  determinant is a unit, if the order of the residue field is a unit in `A`.
* `TauCeti.HopfAlgebra.hasCofinalUnitProOrder`: arbitrarily small compact open subgroups of `G(E)`
  have pro-order invertible in `A`, if the order of the residue field is a unit in `A`, for every
  affine group `G` of finite type over `E`.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic groups and number theory*, vol. 1,
  2nd ed. (2023), §3.1, p. 126, and Lemma 3.38, p. 160.
-/

public section

open Topology WithConv
open scoped ValuativeRel

namespace TauCeti

namespace HopfAlgebra

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **Congruence subgroups are arbitrarily small compact open pro-`p` subgroups.** Let `𝒢 = Spec A`
be an affine group of finite type over the valuation ring of a nonarchimedean local field `E` with
residue characteristic `p`. Every neighbourhood of the identity in `𝒢(E)` contains the image of the
congruence subgroup of `𝒢(𝒪[E])` of some level `𝓂[E] ^ m` with `m ≠ 0`, and this image is compact,
open and pro-`p`. -/
theorem exists_openSubgroup_eq_map_congruenceSubgroup {A : Type*} [CommRing A]
    [_root_.HopfAlgebra 𝒪[E] A] [Algebra.FiniteType 𝒪[E] A] (p : ℕ) [CharP 𝓀[E] p]
    {U : Set (WithConv (A →ₐ[𝒪[E]] E))} (hU : U ∈ 𝓝 1) :
    ∃ (K : OpenSubgroup (WithConv (A →ₐ[𝒪[E]] E))) (m : ℕ), m ≠ 0 ∧
      K.toSubgroup = ((congruenceSubgroup 𝒪[E] A (𝓂[E] ^ m)).map (AlgHom.mapValue
        (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)) : Subgroup (WithConv (A →ₐ[𝒪[E]] E))) ∧
      IsCompact (K : Set (WithConv (A →ₐ[𝒪[E]] E))) ∧ IsProP p K ∧ (K : Set _) ⊆ U := by
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_map_congruenceSubgroup E A).mem_iff.mp hU
  let C (m : ℕ) := congruenceSubgroup 𝒪[E] A (𝓂[E] ^ m)
  let ι : WithConv (A →ₐ[𝒪[E]] 𝒪[E]) →* WithConv (A →ₐ[𝒪[E]] E) :=
    AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[E] 𝒪[E] E)
  have hι : Continuous ι := PointTopology.isOpenEmbedding_mapValue_integer.continuous
  have hle : C (m + 1) ≤ C m := congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right m.le_succ)
  -- The level is the image of a subgroup of the pro-`p` group `𝒢(𝒪)₁`.
  have hC : IsProP p (C (m + 1)) :=
    (isProP_congruenceSubgroup_maximalIdeal 𝒪[E] A 𝒪[E] p).mono
      (congruenceSubgroup_mono _ _ _ (Ideal.pow_le_self m.succ_ne_zero))
  exact ⟨⟨(C (m + 1)).map ι, isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl⟩, m + 1,
    m.succ_ne_zero, rfl, isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl,
    hC.of_surjective (ι.subgroupMap (C (m + 1))) ((hι.comp continuous_subtypeVal).subtype_mk _)
      (ι.subgroupMap_surjective _),
    (SetLike.coe_subset_coe.mpr (Subgroup.map_mono hle)).trans hm⟩

/-- Let `𝒢 = Spec A` be an affine group of finite type over the valuation ring of a nonarchimedean
local field `E` with residue characteristic `p`. Then `𝒢(E)` has a compact open pro-`p` subgroup. -/
theorem exists_openSubgroup_isCompact_isProP (A : Type*) [CommRing A]
    [_root_.HopfAlgebra 𝒪[E] A] [Algebra.FiniteType 𝒪[E] A] (p : ℕ) [CharP 𝓀[E] p] :
    ∃ U : OpenSubgroup (WithConv (A →ₐ[𝒪[E]] E)), IsCompact (U : Set (WithConv (A →ₐ[𝒪[E]] E))) ∧
      IsProP p U :=
  let ⟨K, _, _, _, hKc, hK, _⟩ :=
    exists_openSubgroup_eq_map_congruenceSubgroup (E := E) (A := A) p Filter.univ_mem
  ⟨K, hKc, hK⟩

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

/-- For a division semiring `A` of characteristic zero, the compact open subgroups of `GL_m(E)` of
invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder_of_charZero {A : Type*} [DivisionSemiring A] [CharZero A]
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (m : Type*) [Fintype m] [DecidableEq m] :
    HasCofinalUnitProOrder A (Matrix.GeneralLinearGroup m E) :=
  hasCofinalUnitProOrder E m (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit

end GeneralLinear

/-- If the order of the residue field of `E` is a unit in `A`, then the compact open subgroups of
invertible pro-order in `A` form a neighbourhood basis of `1` in the subgroup of the elements of
`GL_m(E)` whose determinant is a unit of the ring of integers. -/
theorem hasCofinalUnitProOrder_unitDetSubgroup {A : Type*} [Semiring A] (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (m : Type*) [Fintype m]
    [DecidableEq m] (hq : IsUnit (Nat.card 𝓀[E] : A)) :
    HasCofinalUnitProOrder A (unitDetSubgroup E m) :=
  (GeneralLinear.hasCofinalUnitProOrder E m hq).openSubgroup ⟨_, isOpen_unitDetSubgroup E m⟩

namespace HopfAlgebra

/-- Let `G = Spec H` be an affine group of finite type over a nonarchimedean local field `E`. If the
order of the residue field of `E` is a unit in `A`, then the compact open subgroups of `G(E)` of
invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder {A : Type*} [Semiring A] {E H : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [_root_.HopfAlgebra E H]
    [Algebra.FiniteType E H] (hq : IsUnit (Nat.card 𝓀[E] : A)) :
    HasCofinalUnitProOrder A (WithConv (H →ₐ[E] E)) :=
  let e := Classical.arbitrary (GeneralLinear.ClosedImmersion E H)
  (GeneralLinear.hasCofinalUnitProOrder E (Fin e.dim) hq).comap (e.isClosedEmbedding_onPoints E)

end HopfAlgebra

end TauCeti
