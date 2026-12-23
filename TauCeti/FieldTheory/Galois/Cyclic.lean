/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Cyclic Galois extensions

Let `L/F` be Galois. If one automorphism `σ` generates the whole Galois group by its
integer powers, the extension is finite. For any intermediate field `M`, the power
`σ ^ [M : F]` generates `Gal(L/M)`, fixes exactly `M` and has order `[L : M]`.

In a finite cyclic Galois extension, the degree of an intermediate field determines it.
The Galois correspondence identifies this degree with the index of the fixing subgroup,
and a cyclic group has at most one subgroup of each index.

## Main results

* `IsGalois.finiteDimensional_of_zpowers_eq_top` proves finiteness when the integer powers
  of a single automorphism exhaust the Galois group.
* `IntermediateField.eq_iff_finrank_eq_of_isCyclic`: intermediate fields of a finite cyclic
  Galois extension are equal if and only if they have the same degree.
* `IntermediateField.zpowers_pow_finrank_eq_fixingSubgroup`: the degree of an intermediate field
  gives the power of a generator fixing precisely that field.
* `IsGalois.orderOf_eq_finrank_of_forall_mem_zpowers`: a generator of the Galois group has order
  equal to the degree.
* `AlgEquiv.apply_eq_self_iff_mem_range_algebraMap`: the fixed elements of a generator are exactly
  the scalars.
* `AlgEquiv.mem_range_algebraMap_of_fixedField_pow`: the same descent for an element fixed by `σ`,
  when `σ` generates the Galois group of the field fixed by `σ ^ r`.
* `AlgEquiv.relativeGenerator`: the corresponding generator over any intermediate field,
  with fixed points given by the image of the intermediate field and order equal to the
  degree of the top step.
-/

public section

open Module

namespace IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- In a finite Galois extension with cyclic Galois group, two intermediate fields are equal if
and only if they have the same degree. -/
theorem eq_iff_finrank_eq_of_isCyclic [FiniteDimensional F L] [IsGalois F L]
    [IsCyclic Gal(L/F)] {E₁ E₂ : IntermediateField F L} :
    E₁ = E₂ ↔ finrank F E₁ = finrank F E₂ := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← IsGalois.fixedField_fixingSubgroup E₁, ← IsGalois.fixedField_fixingSubgroup E₂]
  refine congrArg fixedField (IsCyclic.subgroup_eq_iff_index_eq.mpr ?_)
  rwa [← finrank_eq_fixingSubgroup_index, ← finrank_eq_fixingSubgroup_index]

/-- In a cyclic Galois extension, raising a generator to the degree of an
intermediate field gives a generator of its fixing subgroup. -/
theorem zpowers_pow_finrank_eq_fixingSubgroup [IsGalois F L] (E : IntermediateField F L)
    {σ : Gal(L/F)} (hσ : Subgroup.zpowers σ = ⊤) :
    Subgroup.zpowers (σ ^ finrank F E) = E.fixingSubgroup := by
  have : IsCyclic Gal(L/F) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, hσ⟩
  rw [IsCyclic.subgroup_eq_iff_index_eq, finrank_eq_fixingSubgroup_index,
    ← zpow_natCast, Subgroup.index_zpowers_zpow hσ, orderOf_eq_card_of_zpowers_eq_top hσ]
  simpa only [Int.gcd_natCast_natCast] using Nat.gcd_eq_left E.fixingSubgroup.index_dvd_card

end IntermediateField

/-- A Galois extension is finite if every automorphism is an integer power of `σ`. -/
theorem IsGalois.finiteDimensional_of_zpowers_eq_top {F L : Type*} [Field F] [Field L]
    [Algebra F L] [IsGalois F L] (σ : Gal(L/F)) (hσ : Subgroup.zpowers σ = ⊤) :
    FiniteDimensional F L := by
  -- Baire gives an open singleton in the countable cover of the Krull group.
  have : T2Space Gal(L/F) := krullTopology_t2
  have hc : (⋃ n : ℤ, ({σ ^ n} : Set Gal(L/F))) = Set.univ := by
    refine Set.eq_univ_of_forall fun τ ↦ ?_
    have hτ : τ ∈ Subgroup.zpowers σ := by rw [hσ]; exact Subgroup.mem_top τ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨n, h⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_singleton) hc
  have ho : IsOpen ({σ ^ n} : Set Gal(L/F)) := by
    obtain ⟨x, hx⟩ := h
    have he : x = σ ^ n := interior_subset hx
    rw [← interior_eq_iff_isOpen]
    exact Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr (he ▸ hx))
  have : DiscreteTopology Gal(L/F) := (MulAction.IsPretransitive.discreteTopology_iff
    Gal(L/F) (σ ^ n)).mpr ho
  have : Finite Gal(L/F) := finite_of_compact_of_discrete
  exact IsGalois.finiteDimensional_of_finite F L

namespace IsGalois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {τ : L ≃ₐ[K] L}

/-- If `τ` generates the Galois group of `L / K`, then the order of `τ` is the degree `[L : K]`. -/
theorem orderOf_eq_finrank_of_forall_mem_zpowers (hτ : ∀ ρ, ρ ∈ Subgroup.zpowers τ) :
    orderOf τ = finrank K L := by
  have := finiteDimensional_of_zpowers_eq_top τ ((Subgroup.eq_top_iff' _).2 hτ)
  rw [orderOf_eq_card_of_forall_mem_zpowers hτ, card_aut_eq_finrank]

end IsGalois

namespace AlgEquiv

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  (σ : Gal(L/F)) (M : Type*) [Field M] [Algebra F M] [Algebra M L] [IsScalarTower F M L]
  (hσ : Subgroup.zpowers σ = ⊤)

include hσ

/-- A generator of a cyclic Galois extension raised to the degree of the
intermediate field fixes precisely the elements of that field. -/
theorem pow_finrank_apply_eq_self_iff (x : L) :
    (σ ^ finrank F M) x = x ↔ x ∈ (algebraMap M L).range := by
  have := IsGalois.finiteDimensional_of_zpowers_eq_top σ hσ
  let E := (IsScalarTower.toAlgHom F M L).fieldRange
  rw [(IsScalarTower.toAlgHom F M L).equivFieldRange.toLinearEquiv.finrank_eq,
    ← IntermediateField.mem_fixedField_zpowers_iff, E.zpowers_pow_finrank_eq_fixingSubgroup hσ,
    IsGalois.fixedField_fixingSubgroup]
  simp only [E, AlgHom.mem_fieldRange, RingHom.mem_range, IsScalarTower.coe_toAlgHom']

/-- **Descent in a cyclic Galois extension**: if `σ` generates the Galois group of `L / F`, then the
elements of `L` fixed by `σ` are exactly those that come from `F`. -/
theorem apply_eq_self_iff_mem_range_algebraMap (x : L) :
    σ x = x ↔ x ∈ (algebraMap F L).range := by
  simpa only [finrank_self, pow_one] using σ.pow_finrank_apply_eq_self_iff F hσ x

/-- The generator of the top step of a cyclic Galois tower induced by a generator
of the full extension, obtained by raising it to the degree of the bottom step. -/
noncomputable def relativeGenerator : Gal(L/M) :=
  ofCommutes (σ ^ finrank F M).toRingEquiv fun a ↦
    (σ.pow_finrank_apply_eq_self_iff M hσ _).mpr (RingHom.mem_range_self _ a)

@[simp↓] theorem relativeGenerator_apply (x : L) :
    σ.relativeGenerator M hσ x = (σ ^ finrank F M) x := by
  rw [relativeGenerator, ofCommutes_apply, coe_toRingEquiv]

/-- The fixed points of the induced generator are precisely the scalars from `M`. -/
theorem relativeGenerator_apply_eq_self_iff (x : L) :
    σ.relativeGenerator M hσ x = x ↔ x ∈ (algebraMap M L).range := by
  rw [relativeGenerator_apply, pow_finrank_apply_eq_self_iff σ M hσ]

/-- The induced automorphism generates the Galois group over the intermediate field. -/
theorem zpowers_relativeGenerator : Subgroup.zpowers (σ.relativeGenerator M hσ) = ⊤ := by
  have := IsGalois.finiteDimensional_of_zpowers_eq_top σ hσ
  have := FiniteDimensional.right F M L
  apply TauCeti.zpowers_eq_top_of_range_eq_fixedPoints
  ext x
  rw [Function.mem_fixedPoints_iff]
  exact (σ.relativeGenerator_apply_eq_self_iff M hσ x).symm

/-- The induced generator has order equal to the degree of the top step. -/
theorem orderOf_relativeGenerator : orderOf (σ.relativeGenerator M hσ) = finrank M L := by
  have := IsGalois.tower_top_of_isGalois F M L
  exact IsGalois.orderOf_eq_finrank_of_forall_mem_zpowers
    ((Subgroup.eq_top_iff' _).1 (σ.zpowers_relativeGenerator M hσ))

end AlgEquiv

/-- **Descent through the fixed field of a power**: let the field fixed by `σ ^ r` be Galois over
`F`, and let `σ` restrict on it to a generator `τ` of its Galois group. Then each element of `L`
fixed by `σ` comes from `F`. The extension `L / F` itself need not be Galois. -/
theorem AlgEquiv.mem_range_algebraMap_of_fixedField_pow {F L : Type*} [Field F] [Field L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (r : ℕ)
    [IsGalois F (IntermediateField.fixedField (Subgroup.zpowers (σ ^ r)))]
    {τ : IntermediateField.fixedField (Subgroup.zpowers (σ ^ r)) ≃ₐ[F]
      IntermediateField.fixedField (Subgroup.zpowers (σ ^ r))}
    (hτ : Subgroup.zpowers τ = ⊤) (hτσ : ∀ y, (τ y : L) = σ y) {x : L} (hx : σ x = x) :
    x ∈ (algebraMap F L).range := by
  have hmem : x ∈ IntermediateField.fixedField (Subgroup.zpowers (σ ^ r)) :=
    (IntermediateField.mem_fixedField_zpowers_iff _ _).2 (by
      rw [AlgEquiv.coe_pow]
      exact Function.iterate_fixed hx r)
  obtain ⟨a, ha⟩ := (τ.apply_eq_self_iff_mem_range_algebraMap hτ ⟨x, hmem⟩).1
    (Subtype.ext ((hτσ _).trans hx))
  exact ⟨a, congrArg Subtype.val ha⟩
