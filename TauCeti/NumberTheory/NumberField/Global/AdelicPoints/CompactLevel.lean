/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology

/-!
# Compactness of the local subgroups of an integral model

The integral model determines a compact open subgroup of the local points at every place
outside `S` with compact local integers. This is the subgroup used in the restricted product,
so a choice of spherical reference vector for this level also gives a vector fixed by the
corresponding compact open subgroup. At a place in `S` the restricting subgroup is the whole
group and need not be compact. At every place with compact local integers, whether or not it is in
`S`, the restricting subgroup is commensurated by the group of local points
(`TauCeti.IntegralModel.SIntegerModel.isHeckeTriple_level`), so that it has a Hecke algebra.

An affine group of finite type has an integral model at every place. Hence its group of points
over the completion at a place with compact local integers has a compact open subgroup
(`TauCeti.AdelicPoints.nonempty_compactOpenSubgroup_localPoints`), whose pro-order is invertible in
characteristic zero
(`TauCeti.AdelicPoints.exists_openSubgroup_isCompact_and_hasUnitProOrder_localPoints`).
-/

public section

open IsDedekindDomain

namespace TauCeti.IntegralModel.SIntegerModel

open AdelicPoints

universe u
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)
  (v : HeightOneSpectrum R) [CompactSpace (v.adicCompletionIntegers K)]

/-- At a place `v ∉ S` with compact local integers, the integral points of the model form
a compact subgroup of the local points. -/
theorem isCompact_localPoints (hv : v ∉ S) :
    IsCompact (M.localPoints v hv : Set (LocalPoints R K H v)) := by
  rw [localPoints_def]
  apply isCompact_range_pointsMap
  have h : (v.adicCompletionIntegersSubalgebra K hv : Set (v.adicCompletion K)) =
      v.adicCompletionIntegers K := Set.ext fun _ ↦
    v.mem_adicCompletionIntegersSubalgebra K hv
  rw [h]
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- At a place outside `S` with compact local integers, the subgroup defining the
restricted product is compact. -/
theorem isCompact_level (hv : v ∉ S) : IsCompact (M.level v : Set (LocalPoints R K H v)) := by
  rw [M.level_of_notMem hv]
  exact M.isCompact_localPoints v hv

/-- The restricting subgroup at a place with compact local integers and the group of local points
form a Hecke pair: the subgroup is compact and open, or the whole group. -/
instance isHeckeTriple_level :
    IsHeckeTriple (⊤ : Submonoid (LocalPoints R K H v)) (M.level v) (M.level v) := by
  by_cases hv : v ∈ S
  · rw [M.level_of_mem hv]
    infer_instance
  · exact .top_of_isCompact_of_isOpen (M.isCompact_level v hv) (M.isOpen_level v)

/-- The restricting subgroup at `v ∉ S` with compact local integers, as a compact open
subgroup of the local points. The underlying subgroup is `M.level v`, as recorded by
`levelCompactOpenSubgroup_toSubgroup`. -/
noncomputable def levelCompactOpenSubgroup (hv : v ∉ S) :
    CompactOpenSubgroup (LocalPoints R K H v) where
  toSubgroup := M.level v
  isOpen' := M.isOpen_level v
  isCompact' := M.isCompact_level v hv

/-- Forgetting the topology recovers the restricting subgroup. -/
@[simp]
theorem levelCompactOpenSubgroup_toSubgroup (hv : v ∉ S) :
    (M.levelCompactOpenSubgroup v hv).toSubgroup = M.level v :=
  (rfl)

/-- Membership in the compact open level is membership in the restricting subgroup. -/
@[simp]
theorem mem_levelCompactOpenSubgroup (hv : v ∉ S) {x : LocalPoints R K H v} :
    x ∈ M.levelCompactOpenSubgroup v hv ↔ x ∈ M.level v :=
  Iff.rfl

/-- The compact open level and the restricting subgroup have the same carrier. -/
@[simp]
theorem coe_levelCompactOpenSubgroup (hv : v ∉ S) :
    (M.levelCompactOpenSubgroup v hv : Set (LocalPoints R K H v)) = M.level v :=
  (rfl)

end TauCeti.IntegralModel.SIntegerModel

namespace TauCeti.AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

/-- The points of an affine group of finite type over the completion at a place with compact local
integers have a compact open subgroup. -/
instance nonempty_compactOpenSubgroup_localPoints [Algebra.FiniteType K H]
    (v : HeightOneSpectrum R) [CompactSpace (v.adicCompletionIntegers K)] :
    Nonempty (CompactOpenSubgroup (LocalPoints R K H v)) :=
  let ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  ⟨M.levelCompactOpenSubgroup v (Set.notMem_empty v)⟩

/-- The points of an affine group of finite type over the completion at a place with compact local
integers have a compact open subgroup of pro-order invertible in `A`, for instance in a field `A` of
characteristic zero. -/
theorem exists_openSubgroup_isCompact_and_hasUnitProOrder_localPoints (A : Type*) [Semiring A]
    [Algebra ℚ≥0 A] [Algebra.FiniteType K H] (v : HeightOneSpectrum R)
    [CompactSpace (v.adicCompletionIntegers K)] :
    ∃ J : OpenSubgroup (LocalPoints R K H v), IsCompact (J : Set (LocalPoints R K H v)) ∧
      HasUnitProOrder A J :=
  let ⟨J⟩ := nonempty_compactOpenSubgroup_localPoints (H := H) v
  ⟨J.toOpenSubgroup, J.isCompact, J.isCompact.hasUnitProOrder_of_algebra ℚ≥0⟩

end TauCeti.AdelicPoints
