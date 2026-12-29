/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Subgroups of Galois groups

For a tower of fields `E ⊆ F ⊆ K` in which `K` is Galois over `E` with Galois group `G` and
Galois over `F` with Galois group a subgroup `H` of `G`, the index of `H` in `G` is the degree
`[F : E]`. This is the counting half of the Galois correspondence, in the `IsGaloisGroup` form:
Mathlib's `IsGaloisGroup.card_eq_finrank` gives `Nat.card H = [K : F]` and
`Nat.card G = [K : E]`, and the tower law cancels `[K : F]`.

For any extension `M / K`, every subgroup `H` of `Gal(M/K)` is a Galois group of `M` over
its fixed field `M ^ H`. Mathlib's `IsGaloisGroup.subgroup` records this for the fixed points of a
subgroup of an abstract Galois group; the instance here is the `IntermediateField.fixedField`
form, which Mathlib's ring-of-integers instance then lifts to `𝓞 (M ^ H) ⊆ 𝓞 M`.

## Main results

* `IsGalois.fieldRange_toAlgHom_iff`: in a tower `K ⊆ L ⊆ M`, the field `M` is Galois over `L`
  exactly when it is Galois over the image of `L`.
* `IsGaloisGroup.index_eq_finrank`: `H.index = Module.finrank E F`.
* `IsGaloisGroup.fixedField`: `H` is a Galois group of `M` over `IntermediateField.fixedField H`.
* `IsGaloisGroup.range_restrictScalarsHom`: the image of `Gal(M/L)` in `Gal(M/K)` under
  restriction of scalars is a Galois group of `M / L`.
* `TauCeti.comap_toAlgAut_fixingSubgroup_fieldRange`: for a tower `K ⊆ L ⊆ Ω` and a group `Γ`
  acting on `Ω` by `K`-algebra automorphisms, the preimage of the fixing subgroup of `L` under
  `MulSemiringAction.toAlgAut` is the subgroup of `Γ` fixing `L` pointwise.

## Provenance

Built directly on Mathlib's `IsGaloisGroup.card_eq_finrank` and `Module.finrank_mul_finrank`,
and on the faithful subgroup action and the definition of `IntermediateField.fixedField`.
-/

public section

/-- In a tower of fields `M / L / K`, the extension `M / L` is Galois exactly when `M` is Galois
over the image of `L`, as an intermediate field of `M / K`. -/
theorem IsGalois.fieldRange_toAlgHom_iff {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    IsGalois (IsScalarTower.toAlgHom K L M).fieldRange M ↔ IsGalois L M := by
  let e := (IsScalarTower.toAlgHom K L M).equivFieldRange
  have he (x : L) : (e x : M) = algebraMap L M x := AlgHom.equivFieldRange_apply_coe _ x
  exact ⟨fun _ ↦ .of_equiv_equiv (f := e.symm.toRingEquiv) (g := .refl M) <| RingHom.ext fun x ↦ by
    simp [← he], fun _ ↦ .of_equiv_equiv (f := e.toRingEquiv) (g := .refl M) <| RingHom.ext he⟩

namespace IsGaloisGroup

/-- **The index of a subgroup is the degree of its fixed field.** If `K` is Galois over `E` with
Galois group `G` and `H` is a subgroup of `G` whose fixed field is `F`, then `H.index = [F : E]`.
This is `IsGaloisGroup.card_eq_finrank` at the two ends of the tower `E ⊆ F ⊆ K`, combined with
the tower law for degrees. -/
theorem index_eq_finrank {G : Type*} [Group G] (H : Subgroup G) (E F K : Type*) [Field E]
    [Field F] [Field K] [Algebra E F] [Algebra F K] [Algebra E K] [IsScalarTower E F K]
    [FiniteDimensional F K] [MulSemiringAction G K] [IsGaloisGroup G E K] [IsGaloisGroup H F K] :
    H.index = Module.finrank E F := by
  have h : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
  rw [card_eq_finrank H F K, card_eq_finrank G E K, ← Module.finrank_mul_finrank E F K] at h
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h

/-- **A subgroup is the Galois group over its fixed field.** For any extension `M / K` and a
subgroup `H` of `Gal(M/K)`, the action of `H` on `M` makes it a Galois group of `M / M ^ H`. -/
instance fixedField {K M : Type*} [Field K] [Field M] [Algebra K M]
    (H : Subgroup (M ≃ₐ[K] M)) : IsGaloisGroup H ↥(IntermediateField.fixedField H) M where
  faithful := inferInstance
  commutes := ⟨fun g a b ↦ by
    -- The subgroup action evaluates the underlying automorphism, and fixed-field scalar
    -- multiplication is multiplication by the coerced field element. `change` exposes these
    -- definitions so `map_mul` and fixed-field membership apply to the resulting equality.
    change g.val (a.val * b) = a.val * g.val b
    rw [map_mul, (IntermediateField.mem_fixedField_iff H a.val).1 a.property g g.property]⟩
  isInvariant := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- **The image of `Gal(M/L)` in `Gal(M/K)` is a Galois group of `M / L`.** For a tower of fields
`K ⊆ L ⊆ M` with `M / L` Galois, the subgroup of `Gal(M/K)` obtained by restricting scalars from
`Gal(M/L)` is a Galois group of `M` over `L`. -/
theorem range_restrictScalarsHom (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois L M] :
    IsGaloisGroup (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range L M := by
  have hf : Function.Injective (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)) :=
    AlgEquiv.restrictScalarsHom_injective K
  have : SMulCommClass (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range L M :=
    ⟨fun ⟨_, τ, rfl⟩ e x ↦ by simp [Subgroup.mk_smul, AlgEquiv.smul_def, Algebra.smul_def]⟩
  exact of_mulEquiv_algEquiv (MonoidHom.ofInjective hf).symm fun h x ↦ by
    rw [Subgroup.smul_def, AlgEquiv.smul_def, ← MonoidHom.apply_ofInjective_symm hf h,
      AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply]

end IsGaloisGroup

namespace TauCeti

/-- The preimage under `toAlgAut Γ K Ω` of the Galois fixing subgroup of the image of `L` in `Ω`
is the subgroup of `Γ` fixing `Set.range (algebraMap L Ω)` pointwise. -/
theorem comap_toAlgAut_fixingSubgroup_fieldRange {Γ K L Ω : Type*} [Group Γ] [Field K] [Field L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
    [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω] :
    (IntermediateField.fixingSubgroup (IsScalarTower.toAlgHom K L Ω).fieldRange).comap
        (MulSemiringAction.toAlgAut Γ K Ω) =
      fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  ext g
  simp [mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
    MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply]

end TauCeti
