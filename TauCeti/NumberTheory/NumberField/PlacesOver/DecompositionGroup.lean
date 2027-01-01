/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Analysis.AbsoluteValue.Place
import TauCeti.Algebra.Algebra.Tower
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring
import TauCeti.Topology.Algebra.GroupAction.AbsoluteValue
import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Restricting decomposition groups of places to normal subextensions

Let `L / k` be an extension of fields, of finite or infinite degree, and `w` a place of `L`, finite
or infinite. The decomposition group of `w` is `MulAction.stabilizer (L ≃ₐ[k] L) w`. Restriction of
automorphisms to a normal subextension `M / k` maps it to the decomposition group of the place
`w.under M` below `w`. This homomorphism is continuous for the Krull topologies, and it is
surjective when `L / k` is Galois, because `Gal(L/M)` is transitive on the places above `w.under M`.
Its kernel is the decomposition group of `w` in `Gal(L/M)`.

## Main definitions

* `AbsoluteValue.Place.stabilizerRestrictHom`: restriction to `M`, as a homomorphism between
  decomposition groups.

## Main results

* `AbsoluteValue.Place.compactSpace_stabilizer`: the decomposition group of a place of a normal
  extension is compact.
* `AbsoluteValue.Place.map_stabilizer_restrictNormalHom`: the decomposition group of a place of a
  Galois extension `L / k` restricts onto that of the place below in a normal subextension `M / k`.
* `AbsoluteValue.Place.map_subtype_ker_stabilizerRestrictHom`: the kernel of the restriction
  homomorphism is the decomposition group in `Gal(L/M)`.
* `AbsoluteValue.Place.continuous_stabilizerRestrictHom`,
  `AbsoluteValue.Place.surjective_stabilizerRestrictHom`: the restriction homomorphism is
  continuous and surjective.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §9.
-/

public section

open MulAction

namespace AbsoluteValue.Place

variable {k L : Type*} [Field k] [Field L] [CharZero L] [Algebra k L]

/-- The decomposition group of a place of a normal extension is compact for the Krull topology. -/
instance compactSpace_stabilizer [Normal k L] (w : Place L) :
    CompactSpace (stabilizer (L ≃ₐ[k] L) w) := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[k] L) L :=
    continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_isOpen_of_isIntegral
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  rw [stabilizer_eq]
  exact isClosed_stabilizer w.val

/-- An automorphism over `M` acts on places in the same way as an automorphism over `k`. -/
@[simp]
theorem restrictScalars_smul {M : Type*} [Field M] [Algebra M L] [Algebra k M] [IsScalarTower k M L]
    (σ : L ≃ₐ[M] L) (w : Place L) : σ.restrictScalars k • w = σ • w :=
  ext fun x ↦ by
    have h : (σ.restrictScalars k)⁻¹ • x = σ⁻¹ • x := by
      rw [inv_smul_eq_iff, AlgEquiv.restrictScalars_smul, smul_inv_smul]
    rw [smul_apply, smul_apply, h]

variable (M : Type*) [Field M] [CharZero M] [Algebra M L] [Algebra k M] [IsScalarTower k M L]
  [Normal k M]

/-- The restriction of `σ` to a normal subextension `M / k` of `L / k` moves the restriction of a
place `w` of `L` to the restriction of `σ • w`. -/
@[simp]
theorem restrictNormalHom_smul_under (σ : L ≃ₐ[k] L) (w : Place L) :
    AlgEquiv.restrictNormalHom M σ • w.under M = (σ • w).under M :=
  ext fun x ↦ by
    rw [smul_apply, under_apply, under_apply, smul_apply, ← map_inv, AlgEquiv.smul_def,
      AlgEquiv.smul_def, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
      AlgEquiv.restrictNormal_commutes]

/-- **Decomposition groups restrict onto decomposition groups.** For a Galois extension `L / k`,
possibly infinite, and a normal subextension `M / k`, restriction to `M` maps the decomposition
group of a place `w` of `L` onto the decomposition group of the place of `M` below `w`. -/
@[simp]
theorem map_stabilizer_restrictNormalHom [IsGalois k L] (w : Place L) :
    (stabilizer (L ≃ₐ[k] L) w).map (AlgEquiv.restrictNormalHom M) =
      stabilizer (M ≃ₐ[k] M) (w.under M) := by
  refine le_antisymm ?_ fun σ hσ ↦ ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [mem_stabilizer_iff, restrictNormalHom_smul_under, mem_stabilizer_iff.mp hσ]
  -- a lift `τ` of `σ` moves `w` to a place over `w.under M`, which `Gal(L/M)` moves back to `w`
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := M) L σ
  have : IsGalois M L := .tower_top_of_isGalois k M L
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_under_eq (K := M) (w := τ • w) (w' := w) <| by
    rw [← restrictNormalHom_smul_under, mem_stabilizer_iff.mp hσ]
  refine ⟨ρ.restrictScalars k * τ, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, restrictScalars_smul, hρ]
  · rw [map_mul, mul_eq_right]
    -- automorphisms over `M` are the kernel of the restriction to `M`
    rw [← MonoidHom.mem_ker, ← AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    exact ⟨ρ, AlgEquiv.restrictScalarsHom_apply k ρ⟩

/-- **Restriction of decomposition groups.** Restriction of automorphisms to a normal subextension
`M / k` of `L / k`, as a homomorphism from the decomposition group of a place `w` of `L` to that of
the place of `M` below `w`. -/
noncomputable def stabilizerRestrictHom (w : Place L) :
    stabilizer (L ≃ₐ[k] L) w →* stabilizer (M ≃ₐ[k] M) (w.under M) :=
  ((AlgEquiv.restrictNormalHom M).comp (stabilizer (L ≃ₐ[k] L) w).subtype).codRestrict _ fun σ ↦ by
    rw [mem_stabilizer_iff, MonoidHom.comp_apply, Subgroup.subtype_apply,
      restrictNormalHom_smul_under, mem_stabilizer_iff.mp σ.property]

/-- `stabilizerRestrictHom` is restriction of automorphisms. -/
@[simp]
theorem coe_stabilizerRestrictHom_apply (w : Place L) (σ : stabilizer (L ≃ₐ[k] L) w) :
    (stabilizerRestrictHom M w σ : M ≃ₐ[k] M) =
      AlgEquiv.restrictNormalHom M (σ : L ≃ₐ[k] L) :=
  (rfl)

/-- **The kernel of the restriction of decomposition groups.** In `Gal(L/k)`, the kernel of the
restriction to `M` of the decomposition group of `w` is the decomposition group of `w` in
`Gal(L/M)`. -/
theorem map_subtype_ker_stabilizerRestrictHom (w : Place L) :
    (stabilizerRestrictHom (k := k) M w).ker.map (stabilizer (L ≃ₐ[k] L) w).subtype =
      (stabilizer (L ≃ₐ[M] L) w).map (AlgEquiv.restrictScalarsHom k) := by
  have hker (σ : stabilizer (L ≃ₐ[k] L) w) : σ ∈ (stabilizerRestrictHom (k := k) M w).ker ↔
      (σ : L ≃ₐ[k] L) ∈ (AlgEquiv.restrictScalarsHom (S := M) (A := L) k).range := by
    rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom, MonoidHom.mem_ker,
      MonoidHom.mem_ker, ← coe_stabilizerRestrictHom_apply, OneMemClass.coe_eq_one]
  ext σ
  simp only [Subgroup.mem_map, hker, MonoidHom.mem_range]
  constructor
  · rintro ⟨σ, ⟨τ, hτ⟩, rfl⟩
    refine ⟨τ, ?_, hτ⟩
    rw [mem_stabilizer_iff, ← restrictScalars_smul (k := k), ← AlgEquiv.restrictScalarsHom_apply,
      hτ, mem_stabilizer_iff.mp σ.property]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨⟨AlgEquiv.restrictScalarsHom k τ, ?_⟩, ⟨τ, rfl⟩, rfl⟩
    rw [mem_stabilizer_iff, AlgEquiv.restrictScalarsHom_apply, restrictScalars_smul,
      mem_stabilizer_iff.mp hτ]

/-- Restriction of decomposition groups is continuous for the Krull topologies. -/
theorem continuous_stabilizerRestrictHom (w : Place L) :
    Continuous (stabilizerRestrictHom (k := k) M w) := by
  have hcont : Continuous (AlgEquiv.restrictNormalHom M : (L ≃ₐ[k] L) →* (M ≃ₐ[k] M)) :=
    AlgHom.restrictNormalHom_toAlgHom (F := k) (M := M) (K := L) ▸
      (IsScalarTower.toAlgHom k M L).continuous_restrictNormalHom
  exact continuous_induced_rng.mpr (hcont.comp continuous_subtypeVal)

/-- For a Galois extension `L / k`, restriction of decomposition groups is surjective. -/
theorem surjective_stabilizerRestrictHom [IsGalois k L] (w : Place L) :
    Function.Surjective (stabilizerRestrictHom (k := k) M w) := fun σ ↦ by
  obtain ⟨τ, hτ, h⟩ := (map_stabilizer_restrictNormalHom (k := k) M w).ge σ.property
  exact ⟨⟨τ, hτ⟩, Subtype.ext h⟩

end AbsoluteValue.Place
