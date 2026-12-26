/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Primitive.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Type
import TauCeti.NumberTheory.NumberField.CMType.Primitive.Unique
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Primitivity of the reflex type and the double reflex

Let `Φ` be a CM type on a field `E`, let `τ : E → ℂ` be an embedding, and let `Φ*` be the reflex
type `TauCeti.CMType.reflexType Φ τ`, a CM type on the reflex field `E* ⊆ ℂ`. Its own reflex type
for the inclusion `E* ⊆ ℂ` is the **double reflex** `Φ**`, a CM type on the reflex field
`E** ⊆ ℂ` of `Φ*`, which lies in `τ(E)` (`TauCeti.CMType.reflexField_reflexType_le`).

Membership in the double reflex is read off from `Φ` itself: for an automorphism `σ` of `ℂ`, the
restriction of `σ` to `E**` lies in `Φ**` exactly when `σ ∘ τ` lies in `Φ`
(`TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`). From this:

* the reflex type `Φ*` is primitive (`TauCeti.CMType.isPrimitive_reflexType`);
* if `Φ` is induced from a subfield `F` of `E`, then `E** ⊆ τ(F)`
  (`TauCeti.CMType.reflexField_reflexType_le_map`), while `Φ` is induced from the subfield
  `F₀ = τ⁻¹(E**)` (`TauCeti.CMType.exists_induced_comap_reflexField_reflexType_eq`);
* hence `F₀` is the unique subfield of `E` carrying a primitive CM type that induces `Φ`, the
  primitive core of `(E, Φ)` (`TauCeti.CMType.exists_isPrimitive_induced_eq_iff`). Under the
  isomorphism `τ : F₀ ≅ E**`, its primitive type is the double reflex `Φ**`, by the membership
  criterion above;
* the double reflex recovers the original pair, `E** = τ(E)`, exactly when `Φ` is primitive
  (`TauCeti.CMType.isPrimitive_iff_reflexField_reflexType_eq_fieldRange`).

Since the reflex type is defined through automorphisms of `ℂ` rather than through a chosen finite
Galois closure `L` of `E`, none of these statements depends on such a choice.

## Main results

* `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`: membership in the double reflex.
* `TauCeti.CMType.isPrimitive_reflexType`: the reflex type is primitive.
* `TauCeti.CMType.exists_isPrimitive_induced_eq_iff`: the primitive core of `(E, Φ)` is
  `τ⁻¹(E**)`.
* `TauCeti.CMType.isPrimitive_iff_reflexField_reflexType_eq_fieldRange`: `Φ` is primitive exactly
  when `E** = τ(E)`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Examples 1.19 and 1.28, pp.14, 18.
-/

public section

namespace TauCeti.CMType

section General

variable {E : Type*} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E] [StarCompCommute E]

/-- **Membership in the double reflex.** The restriction of an automorphism `σ` of `ℂ` to the
reflex field `E**` of the reflex type `Φ*` lies in the reflex type of `Φ*` for the inclusion
`E* ⊆ ℂ` exactly when `σ ∘ τ` lies in `Φ`. -/
theorem comp_val_mem_reflexType_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {σ : RingAut ℂ} :
    (σ : ℂ →+* ℂ).comp
        ((Φ.reflexType τ).reflexField.val : (Φ.reflexType τ).reflexField →+* ℂ) ∈
      (Φ.reflexType τ).reflexType (Φ.reflexField.val : Φ.reflexField →+* ℂ) ↔
      (σ : ℂ →+* ℂ).comp τ ∈ Φ := by
  rw [comp_val_mem_reflexType_iff, comp_val_mem_reflexType_iff, RingEquiv.symm_symm]

end General

section Field

variable {E : Type*} [Field E] [NumberField E] [StarCompCommute E]

/-- **The reflex type is primitive.** For a CM type `Φ` on a field `E` and an embedding
`τ : E → ℂ`, the reflex type `Φ*` on the reflex field `E*` is induced from no proper subfield
of `E*`. -/
theorem isPrimitive_reflexType (Φ : CMType E) (τ : E →+* ℂ) : (Φ.reflexType τ).IsPrimitive := by
  refine (isPrimitive_iff _).mpr ?_
  rintro F ⟨Φ₀, hΦ₀⟩
  -- An automorphism `σ` of `ℂ` fixing `F` preserves `Φ`, so it fixes `E*`.
  have hle : Φ.reflexField ≤ IntermediateField.lift F := by
    refine TauCeti.IsAlgClosed.le_iff_fixingSubgroup_le.mpr fun σ hσ ↦
      (Φ.mem_fixingSubgroup_reflexField_iff σ).mpr fun φ ↦ ?_
    obtain ⟨ρ, rfl⟩ := RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic τ φ
    -- `σ ∘ ρ ∘ τ` and `ρ ∘ τ` lie in `Φ` exactly when the restrictions of `(σ ∘ ρ)⁻¹` and `ρ⁻¹`
    -- to `E*` lie in `Φ*`, and these restrictions agree on `F`.
    have h₁ := comp_val_mem_reflexType_iff (Φ := Φ) (τ := τ) (σ := (ρ.trans σ.toRingEquiv).symm)
    have h₂ := comp_val_mem_reflexType_iff (Φ := Φ) (τ := τ) (σ := ρ.symm)
    rw [RingEquiv.symm_symm] at h₁ h₂
    have he : ((ρ.trans σ.toRingEquiv : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp τ =
        (σ : ℂ →+* ℂ).comp ((ρ : ℂ →+* ℂ).comp τ) :=
      RingHom.ext fun _ ↦ rfl
    rw [← he, ← h₁, ← h₂, ← hΦ₀, mem_induced, mem_induced]
    refine Eq.to_iff (congrArg (· ∈ Φ₀) (RingHom.ext fun x ↦ ?_))
    have hx : σ.symm (x : ℂ) = x := (σ.symm_apply_eq).mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
        ((IntermediateField.mem_lift _).mpr x.property)).symm
    simp [hx]
  rw [eq_top_iff]
  exact fun x _ ↦ (IntermediateField.mem_lift x).mp (hle x.property)

/-- **The double reflex lies in the field of an inducing type.** If `Φ` is induced from a
subfield `F` of `E`, then the reflex field `E**` of the reflex type `Φ*` lies in `τ(F)`. For
`F = E` this is `TauCeti.CMType.reflexField_reflexType_le`. -/
theorem reflexField_reflexType_le_map {Φ : CMType E} {F : IntermediateField ℚ E}
    (hF : ∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField ≤ F.map τ.toRatAlgHom := by
  -- An automorphism `σ` of `ℂ` fixing `τ(F)` preserves `Φ*`, so it fixes `E**`.
  refine TauCeti.IsAlgClosed.le_iff_fixingSubgroup_le.mpr fun σ hσ ↦
    ((Φ.reflexType τ).mem_fixingSubgroup_reflexField_iff σ).mpr fun ψ ↦ ?_
  obtain ⟨ρ, hρ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  obtain rfl : (ρ : ℂ →+* ℂ).comp (Φ.reflexField.val : Φ.reflexField →+* ℂ) = ψ := RingHom.ext hρ
  -- `σ ∘ ρ` and `ρ` restrict into `Φ*` exactly when `(σ ∘ ρ)⁻¹ ∘ τ` and `ρ⁻¹ ∘ τ` lie in `Φ`, and
  -- these embeddings agree on `F`.
  rw [← RingHom.comp_assoc]
  refine (comp_val_mem_reflexType_iff (σ := ρ.trans σ.toRingEquiv)).trans
    (Iff.trans ?_ comp_val_mem_reflexType_iff.symm)
  refine (exists_induced_algebraMap_eq_iff Φ).mp hF _ _ fun x ↦ ?_
  have hx : σ.symm (τ x) = τ x := (σ.symm_apply_eq).mpr
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨x, x.property, rfl⟩).symm
  simp [hx]

/-- **`Φ` is induced from the preimage of the double reflex field.** The CM type `Φ` is induced
from the subfield `τ⁻¹(E**)` of `E`, where `E**` is the reflex field of the reflex type `Φ*`. -/
theorem exists_induced_comap_reflexField_reflexType_eq (Φ : CMType E) (τ : E →+* ℂ) :
    ∃ Φ₀ : CMType ((Φ.reflexType τ).reflexField.comap τ.toRatAlgHom),
      Φ₀.induced (algebraMap _ E) = Φ := by
  refine (exists_induced_algebraMap_eq_iff Φ).mpr fun φ ψ h ↦ ?_
  obtain ⟨ρ₁, rfl⟩ := RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic τ φ
  obtain ⟨ρ₂, rfl⟩ := RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic τ ψ
  -- `ρ₁` and `ρ₂` agree on `E** ⊆ τ(E)`, so they restrict to the same element of `Φ**`.
  refine comp_val_mem_reflexType_reflexType_iff.symm.trans
    (Iff.trans (Eq.to_iff (congrArg (· ∈ _) (RingHom.ext fun y ↦ ?_)))
      comp_val_mem_reflexType_reflexType_iff)
  obtain ⟨x, hx⟩ := Φ.reflexField_reflexType_le τ y.property
  have hx' : τ x = y := hx
  have hmem : x ∈ (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom := by
    simp [hx']
  simpa [hx'] using h ⟨x, hmem⟩

/-- **The double reflex is the primitive core.** A subfield `F` of `E` carries a primitive CM type
inducing `Φ` exactly when `F = τ⁻¹(E**)`, where `E**` is the reflex field of the reflex type `Φ*`.
By `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`, the primitive type on `τ⁻¹(E**)`
corresponds to the double reflex `Φ**` under `τ`. -/
theorem exists_isPrimitive_induced_eq_iff (Φ : CMType E) (τ : E →+* ℂ)
    (F : IntermediateField ℚ E) :
    (∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ ∧ Φ₀.IsPrimitive) ↔
      F = (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom := by
  obtain ⟨F₁, ⟨Φ₁, hΦ₁, hprim⟩, huniq⟩ := Φ.existsUnique_isPrimitive_induced_eq
  -- The primitive core `F₁` lies in `τ⁻¹(E**)`, from which `Φ` is induced, and conversely
  -- `E** ⊆ τ(F₁)`.
  have hF₁ : F₁ = (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom := by
    refine le_antisymm (le_of_isPrimitive_of_exists_induced_eq hΦ₁ hprim
      (Φ.exists_induced_comap_reflexField_reflexType_eq τ)) fun x hx ↦ ?_
    obtain ⟨y, hy, hyx⟩ := reflexField_reflexType_le_map ⟨Φ₁, hΦ₁⟩ τ hx
    rwa [τ.injective hyx] at hy
  exact ⟨fun h ↦ (huniq F h).trans hF₁, fun h ↦ h ▸ hF₁ ▸ ⟨Φ₁, hΦ₁, hprim⟩⟩

/-- **The double reflex recovers a primitive pair.** A CM type `Φ` on `E` is primitive exactly
when the reflex field `E**` of its reflex type `Φ*` is all of `τ(E)`. In that case `Φ**`
corresponds to `Φ` under `τ`, by `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`. -/
theorem isPrimitive_iff_reflexField_reflexType_eq_fieldRange (Φ : CMType E) (τ : E →+* ℂ) :
    Φ.IsPrimitive ↔ (Φ.reflexType τ).reflexField = τ.toRatAlgHom.fieldRange := by
  rw [isPrimitive_iff]
  refine ⟨fun h ↦ le_antisymm (Φ.reflexField_reflexType_le τ) ?_, fun h F hF ↦ ?_⟩
  · have htop := h _ (Φ.exists_induced_comap_reflexField_reflexType_eq τ)
    rintro _ ⟨x, rfl⟩
    exact IntermediateField.mem_comap.mp (htop ▸ IntermediateField.mem_top : x ∈ _)
  · rw [eq_top_iff]
    intro x _
    have hx : τ x ∈ (Φ.reflexType τ).reflexField := h ▸ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := reflexField_reflexType_le_map hF τ hx
    rwa [τ.injective hyx] at hy

end Field

end TauCeti.CMType
