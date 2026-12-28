/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperFiltration
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.UnitFiltration.Completion
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# Local units in the abelianized absolute Galois group

Local reciprocity identifies the integral units with the image of inertia in `G_K^ab`.
The principal units and wild inertia are Sylow pro-`p` subgroups on the two sides, where
`p` is the residue characteristic. Their images therefore coincide, even before using
injectivity of the Artin map. For a finite extension of `ℚ_p` this identifies the part of
`G_K^ab` whose scalar extension to `ℚ_p` recovers the additive field via the logarithm.

In characteristic zero the restrictions of the Artin map are topological isomorphisms.
We give these for inertia, wild inertia and every nonnegative integral step of the upper
filtration, using `map_artinMap_unitFiltration_zero`, `map_artinMap_unitFiltration_one` and
`map_artinMap_unitFiltration_eq_upper`. The torsion subgroup of `G_K^ab` consists exactly of
Artin symbols of roots of unity: the unramified coordinate takes values in the torsion-free
group `ℤ̂`.

## References

* J.-P. Serre, *Local Fields*, XV §2 (reciprocity and the upper numbering).
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  Propositions 3.2 and 4.2 (roots of unity and principal units in the abelianization).
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The Artin image of the principal units is the image of wild inertia in `G_K^ab`. -/
theorem map_artinMap_unitFiltration_one :
    (unitFiltration K 1).map (artinMap K) = (wildInertiaSubgroup K).map (QuotientGroup.mk' _) := by
  let p := ringChar 𝓀[K]
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[K] p⟩
  let q := QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure
  have hq : Continuous q := QuotientGroup.continuous_mk
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.mp (isClosed_inertiaSubgroup K).isCompact
  have : CompactSpace ((inertiaSubgroup K).map q) :=
    isCompact_iff_compactSpace.mp ((isClosed_inertiaSubgroup K).isCompact.image hq)
  have hU := (isProPSylow_unitFiltration_one K p).subgroupOf_map
    (unitFiltration_antitone (Nat.zero_le 1)) _ (continuous_artinMap K)
  have hP := (isProPSylow_wildInertiaSubgroup K p).subgroupOf_map
    (wildInertiaSubgroup_le_inertiaSubgroup K) q hq
  rw [map_artinMap_unitFiltration_zero] at hU
  have he := IsProPSylow.eq_of_normal p _ _ _ hU hP inferInstance
  have hu : (unitFiltration K 1).map (artinMap K) ≤ (inertiaSubgroup K).map q := by
    rw [← map_artinMap_unitFiltration_zero]
    exact Subgroup.map_mono (unitFiltration_antitone (Nat.zero_le 1))
  rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr hu,
    inf_eq_left.mpr (Subgroup.map_mono (wildInertiaSubgroup_le_inertiaSubgroup K))] at he
  exact he

variable [CharZero K]

/-- The image of wild inertia in `G_K^ab` is infinite, since the group of principal units is. -/
theorem infinite_map_mk_wildInertiaSubgroup :
    Infinite ((wildInertiaSubgroup K).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)) := by
  have hU : (unitFiltration K 1 : Set Kˣ).Infinite :=
    .of_image Units.val <| infinite_of_mem_nhds 1 <|
      (isClopen_image_val_unitFiltration 1).isOpen.mem_nhds ⟨1, one_mem _, rfl⟩
  rw [← map_artinMap_unitFiltration_one]
  exact (hU.image (injective_artinMap K).injOn).to_subtype

/-- The torsion of `G_K^ab` is the Artin image of the roots of unity of `K`. -/
theorem map_artinMap_torsion :
    (CommGroup.torsion Kˣ).map (artinMap K) =
      CommGroup.torsion (Field.absoluteGaloisGroupAbelianization K) := by
  rw [← CommGroup.comap_torsion_of_injective (injective_artinMap K), Subgroup.map_comap_eq,
    inf_eq_right]
  refine le_trans ?_ (Subgroup.map_le_range (artinMap K) (unitFiltration K 0))
  rw [map_artinMap_unitFiltration_zero, ← ker_unramifiedCoordinate]
  intro x hx
  exact ((unramifiedCoordinate K).toMonoidHom.isOfFinOrder
    ((CommGroup.mem_torsion x).mp hx)).eq_one'

/-- Restrict reciprocity to a unit filtration step with a specified image. -/
private def artinMapEquivOfMapEq (n : ℕ) {H : Subgroup (Field.absoluteGaloisGroupAbelianization K)}
    (h : (unitFiltration K n).map (artinMap K) = H) : unitFiltration K n ≃ₜ* H :=
  h ▸ ContinuousMulEquiv.ofBijectiveOfCompact ((artinMap K).subgroupMap (unitFiltration K n))
    (continuous_induced_rng.mpr ((continuous_artinMap K).comp continuous_subtypeVal))
    ⟨(artinMap K).subgroupMap_injective _ (injective_artinMap K),
      (artinMap K).subgroupMap_surjective _⟩

private theorem coe_artinMapEquivOfMapEq_apply (n : ℕ)
    {H : Subgroup (Field.absoluteGaloisGroupAbelianization K)}
    (h : (unitFiltration K n).map (artinMap K) = H) (u : unitFiltration K n) :
    (artinMapEquivOfMapEq K n h u : Field.absoluteGaloisGroupAbelianization K) = artinMap K u := by
  subst H
  simp only [artinMapEquivOfMapEq]
  exact congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact
    ((artinMap K).subgroupMap (unitFiltration K n)) _ _) u)

/-- Reciprocity identifies `U(K,n)` with the image of the `n`-th upper ramification group
in `G_K^ab`, including the inertia step `n = 0`. -/
def artinMapUnitFiltrationEquiv (n : ℕ) :
    unitFiltration K n ≃ₜ* (localAbsoluteUpperFiltration K n).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) :=
  artinMapEquivOfMapEq K n (by
    rw [localAbsoluteUpperFiltration_of_neg_one_le (Nat.cast_mem_ramificationIndexDomain n),
      map_artinMap_unitFiltration_eq_upper])

/-- The upper filtration isomorphism sends a unit to its Artin symbol. -/
@[simp]
theorem coe_artinMapUnitFiltrationEquiv_apply (n : ℕ) (u : unitFiltration K n) :
    (artinMapUnitFiltrationEquiv K n u : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K u :=
  coe_artinMapEquivOfMapEq_apply K n _ u

/-- The inverse on an upper filtration step recovers the unit with the given Artin symbol. -/
@[simp]
theorem artinMap_artinMapUnitFiltrationEquiv_symm_apply (n : ℕ)
    (x : (localAbsoluteUpperFiltration K n).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)) :
    artinMap K ((artinMapUnitFiltrationEquiv K n).symm x) = x := by
  rw [← coe_artinMapUnitFiltrationEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Reciprocity identifies the principal units with the image of wild inertia in `G_K^ab`. -/
def artinMapPrincipalUnitsEquiv :
    unitFiltration K 1 ≃ₜ* (wildInertiaSubgroup K).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) :=
  artinMapEquivOfMapEq K 1 (map_artinMap_unitFiltration_one K)

/-- The wild inertia isomorphism sends a principal unit to its Artin symbol. -/
@[simp]
theorem coe_artinMapPrincipalUnitsEquiv_apply (u : unitFiltration K 1) :
    (artinMapPrincipalUnitsEquiv K u : Field.absoluteGaloisGroupAbelianization K) = artinMap K u :=
  coe_artinMapEquivOfMapEq_apply K 1 _ u

/-- The inverse on the image of wild inertia recovers the corresponding principal unit. -/
@[simp]
theorem artinMap_artinMapPrincipalUnitsEquiv_symm_apply
    (x : (wildInertiaSubgroup K).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)) :
    artinMap K ((artinMapPrincipalUnitsEquiv K).symm x) = x := by
  rw [← coe_artinMapPrincipalUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Reciprocity identifies the units of the ring of integers with the image of inertia in
`G_K^ab`. -/
def artinMapIntegerUnitsEquiv :
    𝒪[K]ˣ ≃ₜ* (inertiaSubgroup K).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure) :=
  unitFiltrationZeroContinuousMulEquivIntegerUnits.symm.trans
    (artinMapEquivOfMapEq K 0 (map_artinMap_unitFiltration_zero K))

/-- The inertia isomorphism sends an integral unit to its Artin symbol in `G_K^ab`. -/
@[simp]
theorem coe_artinMapIntegerUnitsEquiv_apply (u : 𝒪[K]ˣ) :
    (artinMapIntegerUnitsEquiv K u : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) := by
  rw [artinMapIntegerUnitsEquiv, ContinuousMulEquiv.trans_apply, coe_artinMapEquivOfMapEq_apply]
  exact congrArg (artinMap K)
    (Units.ext (coe_unitFiltrationZeroContinuousMulEquivIntegerUnits_symm u))

/-- The inverse on the image of inertia recovers the corresponding integral unit. -/
@[simp]
theorem artinMap_unitsMap_artinMapIntegerUnitsEquiv_symm_apply
    (x : (inertiaSubgroup K).map
      (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K)).topologicalClosure)) :
    artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K)
      ((artinMapIntegerUnitsEquiv K).symm x)) = x := by
  rw [← coe_artinMapIntegerUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

end TauCeti.ClassFieldTheory
