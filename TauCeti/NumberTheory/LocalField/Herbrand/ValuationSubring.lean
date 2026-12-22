/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.RingTheory.LocalRing.Herbrand.AbsoluteGaloisGroup
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# The absolute upper filtration of a local field relative to a valuation subring

For any field `K` and any valuation subring `O` of `AlgebraicClosure K`, the group
`ValuationSubring.absoluteUpperRamificationGroup K O u` is the set of `σ ∈ G_K` whose restriction
to every finite Galois intermediate field `M` lies in the image of the upper ramification group of
the decomposition group `D_M` of `O ∩ M`, acting on `O ∩ M`. For a nonarchimedean local field `K`,
`TauCeti.localAbsoluteUpperRamificationGroup K v` is instead built from the upper ramification
groups `Gal(M/K)^v` of the finite Galois levels `M`, each carrying the local-field structure that
extends the valuation of `K`, acting on the integer ring `𝒪[M]`. This file shows that the two
filtrations agree for every `O` lying over the valuation subring of `K`.

The comparison happens at a finite level. The valuation subring of a local field `K` is henselian,
so it has a unique prolongation to every algebraic extension `L` with a compatible valuative
relation, namely the valuation subring of `L` (`TauCeti.eq_valuationSubring_of_comap_eq`). Its
decomposition group is all of `L ≃ₐ[K] L` and its carrier is `𝒪[L]`, so for a finite extension `L`
the lower and upper ramification groups of the decomposition group acting on any prolongation are
the local-field ones (`lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup` and
`upperRamificationGroup_eq_map_upperRamificationGroup_decompositionSubgroup`, in the namespace
`TauCeti.LocalFieldsRamification`).
Applying this at every finite Galois level identifies `G_K^v` relative to `O` with
`TauCeti.localAbsoluteUpperRamificationGroup K v` for every `v ≥ -1`. Consequently, on a local
field, `G_K^0` relative to `O` is the inertia subgroup `TauCeti.inertiaSubgroup K`, and both the
closure `G_K^(0+)` of the union of the `G_K^w` with `w > 0` and the absolute first ramification
group relative to `O` are the wild inertia subgroup `TauCeti.wildInertiaSubgroup K`. So the
general statements about `ValuationSubring.absoluteUpperRamificationGroup` specialize to the
local-field filtration.

## Main results

* `TauCeti.eq_valuationSubring_of_comap_eq`: over a local field, a valuation subring of an algebraic
  extension lying over the valuation subring of the base is the valuation subring of the extension.
* `lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup`,
  `upperRamificationGroup_eq_map_upperRamificationGroup_decompositionSubgroup`, in the namespace
  `TauCeti.LocalFieldsRamification`: at a finite level, the lower and upper ramification groups
  of a local-field extension are those of the decomposition group of any prolongation of the
  valuation subring of the base.
* `ValuationSubring.absoluteUpperRamificationGroup_eq_localAbsoluteUpperRamificationGroup`:
  `G_K^v` relative to `O` is the local-field absolute upper ramification group.
* `ValuationSubring.map_restrictNormalHom_absoluteUpperRamificationGroup_eq_upperRamificationGroup`:
  restriction maps `G_K^v` relative to `O` onto the local-field upper ramification group of every
  finite Galois subextension.
* `ValuationSubring.absoluteUpperRamificationGroup_zero_eq_inertiaSubgroup`: `G_K^0` relative to
  `O` is the inertia subgroup.
* `ValuationSubring.absoluteFirstRamificationGroup_eq_wildInertiaSubgroup`,
  `ValuationSubring.topologicalClosure_iSup_absoluteUpperRamificationGroup_eq_wildInertiaSubgroup`:
  the absolute first ramification group relative to `O` and `G_K^(0+)` are the wild inertia
  subgroup.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3, Proposition 14.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, the paragraph after Proposition 3, for the upper filtration of an
  infinite Galois extension as the limit of the finite ones.
-/

public section

noncomputable section

open ValuativeRel TauCeti.IsLocalRing

namespace TauCeti

section Prolongation

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]

/-- **The prolongation of the valuation subring of a local field.** Let `L` be an algebraic
extension of a nonarchimedean local field `K`, with a valuative relation extending that of `K`.
A valuation subring `B` of `L` lying over the valuation subring of `K` is the valuation subring of
`L`: the valuation subring of `K` is henselian, so it has only one prolongation to `L`. -/
theorem eq_valuationSubring_of_comap_eq [Algebra.IsAlgebraic K L] {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring) :
    B = (valuation L).valuationSubring := by
  have hL : (valuation L).valuationSubring.comap (algebraMap K L) =
      (valuation K).valuationSubring := by
    ext x
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff, ValuativeExtension.valuation_algebraMap_le_one_iff]
  exact (ValuationSubring.existsUnique_comap_eq_of_henselianRing
    (L := L) (valuation K).valuationSubring).unique hB hL

end Prolongation

namespace LocalFieldsRamification

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  {B : ValuationSubring L}

/-- The inclusion of the decomposition group of a prolongation `B` of the valuation subring of `K`
into `L ≃ₐ[K] L` is bijective, and it pulls back the lower ramification groups on `𝒪[L]` to those
on `B`. -/
private theorem bijective_subtype_and_ramificationGroup_decompositionSubgroup_eq_comap
    (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring) :
    Function.Bijective (B.decompositionSubgroup K).subtype ∧
      ∀ i : ℤ, ramificationGroup (B.decompositionSubgroup K) B i =
        (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i).comap (B.decompositionSubgroup K).subtype := by
  obtain rfl := eq_valuationSubring_of_comap_eq hB
  have hD := decompositionSubgroup_valuationSubring_eq_top K L
  refine ⟨⟨Subtype.val_injective, fun σ ↦ ⟨⟨σ, hD ▸ Subgroup.mem_top σ⟩, rfl⟩⟩, fun i ↦ ?_⟩
  -- `Valuation.valuationSubring` is built on `Valuation.integer`, so the valuation subring of `L`
  -- and `𝒪[L]` are the same subring of `L`, and both actions apply the automorphism to elements
  -- of `L`.
  exact ramificationGroup_eq_comap_of_ringEquiv
    (φ := ((valuation L).valuationSubring.decompositionSubgroup K).subtype)
    (e := RingEquiv.refl 𝒪[L])
    (fun _ _ ↦ rfl) i

/-- **The lower filtration through a prolongation of the valuation subring.** Let `L` be a finite
extension of a nonarchimedean local field `K`, and `B` a valuation subring of `L` lying over the
valuation subring of `K` (necessarily that of `L`). Then the lower ramification group `G_i` of
`L / K` is the image of the lower ramification group of the decomposition group of `B` (here all
of `L ≃ₐ[K] L`) acting on `B`. -/
theorem lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup
    (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring) (i : ℤ) :
    lowerRamificationGroup K L i =
      (ramificationGroup (B.decompositionSubgroup K) B i).map
        (B.decompositionSubgroup K).subtype := by
  obtain ⟨hφ, he⟩ := bijective_subtype_and_ramificationGroup_decompositionSubgroup_eq_comap hB
  rw [he i, Subgroup.map_comap_eq_self_of_surjective hφ.2, lowerRamificationGroup_def]

/-- **The upper filtration through a prolongation of the valuation subring.** Let `L` be a finite
Galois extension of a nonarchimedean local field `K`, and `B` a valuation subring of `L` lying over
the valuation subring of `K` (necessarily that of `L`). Then for every `v ≥ -1` the upper
ramification group `Gal(L/K)^v` is the image of the upper ramification group of the decomposition
group of `B` (here all of `L ≃ₐ[K] L`) acting on `B`. -/
theorem upperRamificationGroup_eq_map_upperRamificationGroup_decompositionSubgroup [IsGalois K L]
    (hB : B.comap (algebraMap K L) = (valuation K).valuationSubring)
    (v : RamificationIndexDomain) :
    upperRamificationGroup K L v =
      (IsLocalRing.upperRamificationGroup (B.decompositionSubgroup K) B v).map
        (B.decompositionSubgroup K).subtype := by
  obtain ⟨hφ, he⟩ := bijective_subtype_and_ramificationGroup_decompositionSubgroup_eq_comap hB
  rw [upperRamificationGroup_eq_isLocalRing_upperRamificationGroup,
    upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap hφ he,
    Subgroup.map_comap_eq_self_of_surjective hφ.2]

end LocalFieldsRamification

end TauCeti

namespace ValuationSubring

open TauCeti TauCeti.LocalFieldsRamification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (O : ValuationSubring (AlgebraicClosure K))

/-- **The absolute upper filtration relative to `O` is the local-field one.** Let `K` be a
nonarchimedean local field and `O` a valuation subring of `AlgebraicClosure K` lying over the
valuation subring of `K`. Then for every `v ≥ -1` the absolute upper ramification group `G_K^v`
relative to `O` is `TauCeti.localAbsoluteUpperRamificationGroup K v`, the set of `σ` whose
restriction to every finite Galois intermediate field `M` lies in the local-field upper
ramification group `Gal(M/K)^v`. -/
theorem absoluteUpperRamificationGroup_eq_localAbsoluteUpperRamificationGroup
    (hO : O.comap (algebraMap K (AlgebraicClosure K)) =
      (ValuativeRel.valuation K).valuationSubring)
    (v : RamificationIndexDomain) :
    absoluteUpperRamificationGroup K O v = localAbsoluteUpperRamificationGroup K v := by
  ext σ
  rw [mem_absoluteUpperRamificationGroup_iff,
    mem_localAbsoluteUpperRamificationGroup_iff_forall_finiteGalois]
  refine forall_congr' fun M ↦ ?_
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) M.toIntermediateField
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) M.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    M.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) M.toIntermediateField
  rw [finiteGaloisUpperRamificationGroup_def,
    upperRamificationGroup_eq_map_upperRamificationGroup_decompositionSubgroup
      (O.comap_comap_algebraMap.trans hO)]
  -- `AlgEquiv.restrictNormalHom M` is `AlgEquiv.restrictNormal · M` bundled as a monoid hom
  exact Iff.rfl

/-- **The finite projections of the absolute upper filtration on a local field.** Let `K` be a
nonarchimedean local field and `O` a valuation subring of `AlgebraicClosure K` lying over the
valuation subring of `K`. For every finite Galois intermediate field `L`, with any compatible
local-field structure, and every `v ≥ -1`, restriction maps `G_K^v` relative to `O` onto the
local-field upper ramification group `Gal(L/K)^v`. -/
theorem map_restrictNormalHom_absoluteUpperRamificationGroup_eq_upperRamificationGroup
    (hO : O.comap (algebraMap K (AlgebraicClosure K)) =
      (ValuativeRel.valuation K).valuationSubring)
    (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    (v : RamificationIndexDomain) :
    (absoluteUpperRamificationGroup K O v).map (AlgEquiv.restrictNormalHom L) =
      upperRamificationGroup K L v := by
  rw [absoluteUpperRamificationGroup_eq_localAbsoluteUpperRamificationGroup O hO,
    map_restrictNormalHom_localAbsoluteUpperRamificationGroup]

/-- **`G_K^0` is inertia on a local field.** Let `K` be a nonarchimedean local field and `O` a
valuation subring of `AlgebraicClosure K` lying over the valuation subring of `K`. Then the
absolute upper ramification group `G_K^0` relative to `O` is the inertia subgroup
`TauCeti.inertiaSubgroup K`, the fixing subgroup of the maximal unramified extension. -/
theorem absoluteUpperRamificationGroup_zero_eq_inertiaSubgroup
    (hO : O.comap (algebraMap K (AlgebraicClosure K)) =
      (ValuativeRel.valuation K).valuationSubring) :
    absoluteUpperRamificationGroup K O 0 = TauCeti.inertiaSubgroup K :=
  (absoluteUpperRamificationGroup_eq_localAbsoluteUpperRamificationGroup O hO
    ⟨0, by norm_num⟩).trans (localAbsoluteUpperRamificationGroup_zero K)

/-- **The absolute first ramification group is wild inertia on a local field.** Let `K` be a
nonarchimedean local field and `O` a valuation subring of `AlgebraicClosure K` lying over the
valuation subring of `K`. Then the absolute first ramification group relative to `O`, the set of
`σ` restricting into the first lower ramification group `G_1` at every finite Galois level, is the
wild inertia subgroup `TauCeti.wildInertiaSubgroup K`. -/
theorem absoluteFirstRamificationGroup_eq_wildInertiaSubgroup
    (hO : O.comap (algebraMap K (AlgebraicClosure K)) =
      (ValuativeRel.valuation K).valuationSubring) :
    absoluteFirstRamificationGroup K O = wildInertiaSubgroup K := by
  ext σ
  -- `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)`, on which the finite-level
  -- criterion for wild inertia is stated
  refine O.mem_absoluteFirstRamificationGroup_iff.trans <| (forall_congr' fun M ↦ ?_).trans
    mem_wildInertiaSubgroup_iff_forall_restrictNormal_mem_finiteGaloisLowerRamificationGroup.symm
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) M.toIntermediateField
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) M.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    M.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) M.toIntermediateField
  rw [finiteGaloisLowerRamificationGroup_def,
    lowerRamificationGroup_eq_map_ramificationGroup_decompositionSubgroup
      (O.comap_comap_algebraMap.trans hO)]
  -- `AlgEquiv.restrictNormalHom M` is `AlgEquiv.restrictNormal · M` bundled as a monoid hom
  exact Iff.rfl

/-- **`G_K^(0+)` is wild inertia on a local field.** Let `K` be a nonarchimedean local field and
`O` a valuation subring of `AlgebraicClosure K` lying over the valuation subring of `K`. Then the
closure in the Krull topology of the union of the absolute upper ramification groups `G_K^w`
relative to `O` with `w > 0` is the wild inertia subgroup `TauCeti.wildInertiaSubgroup K`. -/
theorem topologicalClosure_iSup_absoluteUpperRamificationGroup_eq_wildInertiaSubgroup
    (hO : O.comap (algebraMap K (AlgebraicClosure K)) =
      (ValuativeRel.valuation K).valuationSubring) :
    (⨆ w : Set.Ioi (0 : ℝ), absoluteUpperRamificationGroup K O w).topologicalClosure =
      wildInertiaSubgroup K := by
  have hO' := absoluteUpperRamificationGroup_eq_localAbsoluteUpperRamificationGroup O hO
  rw [← topologicalClosure_biSup_pos_localAbsoluteUpperRamificationGroup K]
  congr 1
  refine le_antisymm (iSup_le fun w ↦ ?_) (iSup₂_le fun v hv ↦ ?_)
  · have hw : (-1 : ℝ) ≤ w := by linarith [w.property.out]
    rw [show (w : ℝ) = ((⟨w, hw⟩ : RamificationIndexDomain) : ℝ) from rfl, hO']
    exact le_iSup₂_of_le (f := fun (v : RamificationIndexDomain) (_ : 0 < (v : ℝ)) ↦
      localAbsoluteUpperRamificationGroup K v) ⟨w, hw⟩ w.property le_rfl
  · rw [← hO']
    exact le_iSup_of_le (⟨v, hv⟩ : Set.Ioi (0 : ℝ)) le_rfl

end ValuationSubring
