/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Order.Monotone.MonovaryOrder
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactExhaustion
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Instances.Matrix

/-!
# Compact exhaustions of groups of unitriangular matrices over a local field

Let `F` be a nonarchimedean local field of residue characteristic `p` and let `A` be a semiring in
which `p` is a unit. A closed subgroup of the upper unitriangular matrices in `GL_n(F)` is the union
of an increasing sequence of compact open subgroups of pro-order invertible in `A`
(`TauCeti.HasUnitProOrder`): conjugation by the powers of `diag(1, ϖ⁻¹, ϖ⁻², …)`, for a uniformizer
`ϖ`, contracts each upper unitriangular matrix into a given compact open pro-`p` subgroup of
`GL_n(F)`, and the resulting compact subgroups are open from some index on, by the Baire category
theorem. This applies to the unipotent radical of a standard parabolic subgroup.

## Main results

* `TauCeti.exists_monotone_isOpen_compactSpace_hasUnitProOrder_iSup_eq_top_of_upperUnitriangular`
  is the exhaustion of a topological group with a closed embedding in the upper unitriangular
  matrices.
* `TauCeti.exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup`:
  the exhaustion of the unipotent radical `TauCeti.unitriangularSubgroup b F` of a standard
  parabolic subgroup of `GL m F` by compact open subgroups.
* `TauCeti.exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder`: so the unipotent
  radical has a compact open subgroup of pro-order invertible in `A`.
* `TauCeti.exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_superset`: every compact
  subset of the unipotent radical lies in such a subgroup.
* `TauCeti.hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup`: all compact open subgroups of
  the unipotent radical have pro-order invertible in `A`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
-/

public section

open Matrix Topology
open scoped ValuativeRel

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {A : Type*} [Semiring A]

/-- **Groups of upper unitriangular matrices are unions of compact subgroups.** A topological group
with a closed embedding `f` in `GL ι F`, whose image consists of upper unitriangular matrices, is an
increasing union of compact open subgroups of pro-order invertible in `A`, if the residue
characteristic of `F` is a unit in `A`. -/
theorem exists_monotone_isOpen_compactSpace_hasUnitProOrder_iSup_eq_top_of_upperUnitriangular
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {f : Γ →* GL ι F} (hf : IsClosedEmbedding f) (hfu : ∀ x, f x ∈ upperUnitriangularGroup ι F)
    (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup Γ, Monotone K ∧ ⨆ i, K i = ⊤ ∧
      ∀ i, IsOpen (K i : Set Γ) ∧ CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  -- Conjugation by the powers of `diag(1, ϖ⁻¹, ϖ⁻², …)` contracts the upper unitriangular group.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hϖ : IsTopologicallyNilpotent (ϖ : F) := hπ.isTopologicallyNilpotent_coe
  obtain ⟨s, hs⟩ := hϖ.exists_forall_lt_isTopologicallyNilpotent_mul_inv (ι := ι)
  obtain ⟨J, hJc, hJ⟩ := GeneralLinear.exists_openSubgroup_isCompact_isProP F ι p
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hJc
  have : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup J.toSubgroup)
  obtain ⟨K, hK, htop, hKc⟩ := hf.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top
    (J := J.toSubgroup) (hJ.hasUnitProOrder hp) (t := Matrix.GeneralLinearGroup.diagonal s)
    fun x ↦ (tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup hs
      (hfu x)).eventually (J.isOpen.mem_nhds J.one_mem)
  -- One of the subgroups is open by the Baire category theorem, and so are the larger ones.
  have : IsTopologicalGroup Γ := hf.isInducing.isTopologicalGroup f
  have : LocallyCompactSpace Γ := hf.locallyCompactSpace
  have : T2Space Γ := hf.isEmbedding.t2Space
  obtain ⟨i₀, hi₀⟩ := Subgroup.exists_isOpen_of_iUnion_eq_univ
    (fun i ↦ (isCompact_iff_compactSpace.2 (hKc i).1).isClosed) (by
      rw [← Subgroup.coe_iSup_of_directed hK.directed_le, htop, Subgroup.coe_top])
  exact ⟨fun i ↦ K (i + i₀), fun i j hij ↦ hK (by omega), (hK.iSup_nat_add i₀).trans htop,
    fun i ↦ ⟨Subgroup.isOpen_mono (hK (Nat.le_add_left _ _)) hi₀, hKc _⟩⟩

/-- **The unipotent radical of a standard parabolic subgroup of `GL m F` is an increasing union of
compact open subgroups** of pro-order invertible in `A`, if the residue characteristic of the
nonarchimedean local field `F` is a unit in `A`. The subgroups `K i` are open in the unipotent
radical. -/
theorem exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup {α m : Type*}
    [LinearOrder α] [Fintype m] [DecidableEq m] (b : m → α) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (GL m F), Monotone K ∧ unitriangularSubgroup b F = ⨆ i, K i ∧
      ∀ i, IsOpen ((K i).subgroupOf (unitriangularSubgroup b F) :
          Set (unitriangularSubgroup b F)) ∧
        IsCompact (K i : Set (GL m F)) ∧ HasUnitProOrder A (K i) := by
  -- For a linear order on `m` for which `b` is monotone, the matrices in the unipotent radical are
  -- upper unitriangular.
  obtain ⟨_, hb, -⟩ := monovary_iff_exists_monotone.1 (monovary_self b)
  obtain rfl : ‹DecidableEq m› = ‹LinearOrder m›.toDecidableEq := Subsingleton.elim _ _
  set N := unitriangularSubgroup b F
  have hcl : IsClosed (N : Set (GL m F)) := isClosed_unitriangularSubgroup _ _
  obtain ⟨K, hK, htop, hKc⟩ :=
    exists_monotone_isOpen_compactSpace_hasUnitProOrder_iSup_eq_top_of_upperUnitriangular
      (f := N.subtype) hcl.isClosedEmbedding_subtypeVal (fun u ↦ by
        have hu := blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup b).1 u.property)
        rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def]
        exact ⟨fun i j hij ↦ (hu _ _ (hb hij.le)).trans (one_apply_ne hij.ne'),
          fun i ↦ (hu _ _ le_rfl).trans (one_apply_eq _)⟩) hp
  refine ⟨fun i ↦ (K i).map N.subtype, fun i j hij ↦ Subgroup.map_mono (hK hij), ?_,
    fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← Subgroup.map_iSup, htop, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    exact (hKc i).1
  · exact (isCompact_iff_compactSpace.2 (hKc i).2.1).image continuous_subtypeVal
  · exact (hKc i).2.2.of_surjective (N.subtype.subgroupMap _)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      (N.subtype.subgroupMap_surjective _)

/-- The unipotent radical of a standard parabolic subgroup of `GL m F` has a compact open subgroup
of pro-order invertible in `A`, if the residue characteristic of `F` is a unit in `A`. -/
theorem exists_le_unitriangularSubgroup_isOpen_isCompact_hasUnitProOrder {α m : Type*}
    [LinearOrder α] [Fintype m] [DecidableEq m] (b : m → α) (hp : IsUnit (p : A)) :
    ∃ U ≤ unitriangularSubgroup b F,
      IsOpen (U.subgroupOf (unitriangularSubgroup b F) : Set (unitriangularSubgroup b F)) ∧
        IsCompact (U : Set (GL m F)) ∧ HasUnitProOrder A U :=
  let ⟨K, _, hN, hK⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F) b hp
  ⟨K 0, hN ▸ le_iSup K 0, hK 0⟩

/-- **The unipotent radical is exhausted by compact open subgroups.** If the residue characteristic
of `F` is a unit in `A`, every compact subset of the unipotent radical of the standard parabolic
subgroup `P_b` of `GL m F`, regarded as a subgroup of `P_b`, lies in a compact open subgroup of
pro-order invertible in `A`. -/
theorem exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_superset {α m : Type*}
    [LinearOrder α] [Fintype m] [DecidableEq m] {b : m → α} (hp : IsUnit (p : A))
    {C : Set ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))}
    (hC : IsCompact C) :
    ∃ U : CompactOpenSubgroup ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b)),
      HasUnitProOrder A U.toSubgroup ∧ C ⊆ U :=
  let ⟨_, hK, hN, h⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F) b hp
  exists_compactOpenSubgroup_hasUnitProOrder_superset hK.directed_le
    (unitriangularSubgroup_le_blockTriangularGroup b) hN (fun i ↦ (h i).1) (fun i ↦ (h i).2.1)
    (fun i ↦ (h i).2.2) hC

/-- If the residue characteristic of `F` is a unit in `A`, every compact open subgroup of the
unipotent radical of the standard parabolic subgroup `P_b` of `GL m F`, regarded as a subgroup of
`P_b`, has pro-order invertible in `A`. -/
theorem hasUnitProOrder_compactOpenSubgroup_unitriangularSubgroup {α m : Type*} [LinearOrder α]
    [Fintype m] [DecidableEq m] {b : m → α} (hp : IsUnit (p : A)) (U : CompactOpenSubgroup
      ((unitriangularSubgroup b F).subgroupOf (blockTriangularGroup F b))) :
    HasUnitProOrder A U.toSubgroup :=
  U.hasUnitProOrder_of_forall_isCompact fun _ ↦
    exists_compactOpenSubgroup_unitriangularSubgroup_hasUnitProOrder_superset hp

end TauCeti
