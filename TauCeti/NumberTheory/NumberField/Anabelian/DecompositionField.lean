/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.Analysis.AbsoluteValue.Place
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring

/-!
# Decomposition fields of places

For a place `w` of a Galois extension `L / K`, the decomposition field is the fixed field of
its stabilizer. It is the smallest intermediate field over which `w` is the unique extension of
its restriction. The stabilizer is closed in the Krull topology, so Mathlib's infinite Galois
correspondence identifies it with the fixing subgroup of the decomposition field.

Over any intermediate field `E`, the stabilizer maps into `Gal(L / K)` as the intersection of the
original stabilizer with the fixing subgroup of `E`. If `E` is the fixed field of a closed subgroup,
the intersection is with that subgroup itself.

For a finite place, indecomposability means that the restriction has exactly one finite place
above it. This is equivalent to the stabilizer over the base being the whole group.
-/

public section

namespace AbsoluteValue.Place

open IntermediateField MulAction

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- The stabilizer of a place in an algebraic extension is closed in the Krull topology. -/
theorem isClosed_stabilizer (w : Place L) [Algebra.IsAlgebraic K L] :
    IsClosed (stabilizer (L ≃ₐ[K] L) w : Set (L ≃ₐ[K] L)) := by
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[K] L) L :=
    continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_isOpen_of_isIntegral
  have h : (stabilizer (L ≃ₐ[K] L) w : Set (L ≃ₐ[K] L)) =
      ⋂ x : L, (fun σ : L ≃ₐ[K] L ↦ σ⁻¹ • x) ⁻¹' {y | w y = w x} := by
    ext σ
    simp only [SetLike.mem_coe, mem_stabilizer_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, ← smul_apply]
    exact ⟨fun h x ↦ congrArg (fun v : Place L ↦ v x) h, Place.ext⟩
  rw [h]
  exact isClosed_iInter fun x ↦ (isClosed_discrete _).preimage
    (continuous_inv.smul (continuous_const : Continuous (fun _ : L ≃ₐ[K] L ↦ x)))

/-- Restriction of scalars embeds the stabilizer over an intermediate field as the intersection
of its fixing subgroup with the stabilizer over the base. -/
theorem map_stabilizer_restrictScalarsHom (w : Place L) (E : IntermediateField K L) :
    (stabilizer (L ≃ₐ[E] L) w).map (AlgEquiv.restrictScalarsHom K) =
      E.fixingSubgroup ⊓ stabilizer (L ≃ₐ[K] L) w := by
  let r : (L ≃ₐ[E] L) →* (L ≃ₐ[K] L) := AlgEquiv.restrictScalarsHom K
  have hstab : (stabilizer (L ≃ₐ[K] L) w).comap r = stabilizer (L ≃ₐ[E] L) w := by
    ext σ
    rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff]
    have hs : r σ • w = σ • w := by
      ext x
      rw [smul_apply, smul_apply, ← map_inv]
      simp only [AlgEquiv.smul_def, r, AlgEquiv.restrictScalarsHom_apply,
        AlgEquiv.restrictScalars_apply]
    rw [hs]
  have hrange : r.range = E.fixingSubgroup := by
    dsimp only [r]
    rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.embeddingSubgroup_def]
    exact congrArg IntermediateField.fixingSubgroup E.fieldRange_val
  rw [← hstab, Subgroup.map_comap_eq, hrange]

/-- Over the fixed field of a closed subgroup, the decomposition group is the intersection of
that subgroup with the original decomposition group, via restriction of scalars. -/
theorem map_stabilizer_restrictScalarsHom_fixedField [IsGalois K L] (w : Place L)
    (H : ClosedSubgroup (L ≃ₐ[K] L)) :
    (stabilizer (L ≃ₐ[↥(fixedField H.toSubgroup)] L) w).map
      (AlgEquiv.restrictScalarsHom K) = H.toSubgroup ⊓ stabilizer (L ≃ₐ[K] L) w := by
  rw [map_stabilizer_restrictScalarsHom, InfiniteGalois.fixingSubgroup_fixedField H]

/-- A place is the unique extension of its restriction precisely when every automorphism over
the base fixes it. -/
theorem existsUnique_under_eq_iff_stabilizer_eq_top [CharZero K] [IsGalois K L] (w : Place L) :
    (∃! v : Place L, v.under K = w.under K) ↔ stabilizer (L ≃ₐ[K] L) w = ⊤ := by
  refine ⟨fun h ↦ top_unique fun σ _ ↦ mem_stabilizer_iff.mpr ?_, fun h ↦ ⟨w, rfl, ?_⟩⟩
  · exact h.unique (under_smul K σ w) rfl
  · intro v hv
    obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq hv.symm
    exact mem_stabilizer_iff.mp (h.symm ▸ Subgroup.mem_top σ)

/-- A finite place is the unique finite place above its restriction if and only if its stabilizer
is the whole Galois group. -/
theorem existsUnique_finite_under_eq_iff_stabilizer_eq_top [CharZero K] [IsGalois K L]
    (w : Place L) (hw : IsNonarchimedean w.val) :
    (∃! v : {v : Place L // IsNonarchimedean v.val}, v.val.under K = w.under K) ↔
      stabilizer (L ≃ₐ[K] L) w = ⊤ := by
  rw [← existsUnique_under_eq_iff_stabilizer_eq_top]
  refine Equiv.existsUnique_subtype_congr
    { toFun := fun v ↦ ⟨v.val.val, v.property⟩
      invFun := fun v ↦ ⟨⟨v.val, ?_⟩, v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_under_eq v.property.symm
  rwa [← hσ, val_smul, isNonarchimedean_smul_iff]

/-- The decomposition field of a place is the fixed field of its stabilizer. -/
def decompositionField (w : Place L) : IntermediateField K L :=
  fixedField (stabilizer (L ≃ₐ[K] L) w)

/-- The decomposition field written as a Galois fixed field. -/
theorem decompositionField_def (w : Place L) :
    w.decompositionField = fixedField (stabilizer (L ≃ₐ[K] L) w) := (rfl)

/-- Membership in the decomposition field means being fixed by every automorphism that
preserves the place. -/
@[simp]
theorem mem_decompositionField_iff (w : Place L) (x : L) :
    x ∈ w.decompositionField (K := K) ↔ ∀ σ : L ≃ₐ[K] L, σ • w = w → σ x = x := by
  rw [decompositionField, mem_fixedField_iff]
  simp only [mem_stabilizer_iff]

/-- The subgroup fixing the decomposition field is the stabilizer of the place. -/
@[simp]
theorem fixingSubgroup_decompositionField [IsGalois K L] (w : Place L) :
    (w.decompositionField (K := K)).fixingSubgroup = stabilizer (L ≃ₐ[K] L) w :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, w.isClosed_stabilizer⟩

/-- A place is the unique extension of its restriction to an intermediate field if and only if
that intermediate field contains the decomposition field. -/
theorem decompositionField_le_iff [IsGalois K L] (w : Place L) (E : IntermediateField K L) :
    w.decompositionField ≤ E ↔ ∃! v : Place L, v.under E = w.under E := by
  have hle : w.decompositionField ≤ E ↔ E.fixingSubgroup ≤ stabilizer (L ≃ₐ[K] L) w := by
    simpa only [InfiniteGalois.fixedField_fixingSubgroup, fixingSubgroup_decompositionField] using
      le_fixedField_iff_le_fixingSubgroup E.fixingSubgroup (w.decompositionField (K := K))
  rw [hle, existsUnique_under_eq_iff_stabilizer_eq_top,
    ← (Subgroup.map_injective (AlgEquiv.restrictScalarsHom_injective K)).eq_iff,
    map_stabilizer_restrictScalarsHom, Subgroup.map_top,
    TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.embeddingSubgroup_def]
  have hfieldRange : (IsScalarTower.toAlgHom K E L).fieldRange = E := E.fieldRange_val
  rw [hfieldRange, inf_eq_left]

/-- The decomposition field is the least intermediate field over which the place is the unique
extension of its restriction. -/
theorem isLeast_decompositionField [IsGalois K L] (w : Place L) :
    IsLeast {E : IntermediateField K L | ∃! v : Place L, v.under E = w.under E}
      (w.decompositionField (K := K)) :=
  ⟨(w.decompositionField_le_iff _).mp le_rfl, fun _ h ↦ (w.decompositionField_le_iff _).mpr h⟩

end AbsoluteValue.Place
