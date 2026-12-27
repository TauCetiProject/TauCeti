/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Primitive.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Type
import TauCeti.NumberTheory.NumberField.CMType.Primitive.Unique
import TauCeti.FieldTheory.Galois.FixedField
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
  primitive core of `(E, Φ)`
  (`TauCeti.CMType.exists_isPrimitive_induced_eq_iff_eq_comap_reflexField_reflexType`);
* the double reflex recovers the original embedded field, `E** = τ(E)`, exactly when `Φ` is
  primitive (`TauCeti.CMType.isPrimitive_iff_reflexField_reflexType_eq_fieldRange`).

These results identify the fields `F₀` and `E**`. We do not state separately that the types agree,
that is, that the isomorphism `F₀ ≅ E**` given by `τ` carries the primitive type on `F₀` to `Φ**`.
This follows from the membership criterion, since every embedding of `E**` extends to an
automorphism of `ℂ`.

Since the reflex type is defined through automorphisms of `ℂ` rather than through a chosen finite
Galois closure `L` of `E`, none of these statements depends on such a choice.

## Main results

* `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`: membership in the double reflex.
* `TauCeti.CMType.isPrimitive_reflexType`: the reflex type is primitive.
* `TauCeti.CMType.exists_isPrimitive_induced_eq_iff_eq_comap_reflexField_reflexType`: the
  primitive core of `(E, Φ)` is `τ⁻¹(E**)`.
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
    refine IntermediateField.le_iff_fixingSubgroup_le.mpr fun σ hσ ↦
      (Φ.mem_fixingSubgroup_reflexField_iff σ).mpr fun φ ↦ ?_
    obtain ⟨ρ, rfl⟩ := RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic τ φ
    -- `σ ∘ ρ ∘ τ` and `ρ ∘ τ` lie in `Φ` exactly when the restrictions of `ρ⁻¹ ∘ σ⁻¹` and `ρ⁻¹`
    -- to `E*` lie in `Φ*`, and these restrictions agree on `F` because `σ⁻¹` fixes `F`.
    have h₁ := comp_comp_val_mem_reflexType_iff (Φ := Φ) (τ := τ) (σ := ρ.symm)
      (ρ := σ.toRingEquiv.symm)
    have h₂ := comp_val_mem_reflexType_iff (Φ := Φ) (τ := τ) (σ := ρ.symm)
    rw [RingEquiv.symm_symm, RingEquiv.symm_symm, AlgEquiv.toRingEquiv_toRingHom] at h₁
    rw [RingEquiv.symm_symm] at h₂
    rw [← h₁, ← h₂]
    refine (exists_induced_algebraMap_eq_iff _).mp ⟨Φ₀, hΦ₀⟩ _ _ fun x ↦ ?_
    have hx : σ.symm x = x := by
      simpa using (IntermediateField.mem_fixingSubgroup_iff _ _).mp (inv_mem hσ) _
        ((IntermediateField.mem_lift _).mpr x.property)
    simp [hx]
  rw [eq_top_iff]
  exact fun x _ ↦ (IntermediateField.mem_lift x).mp (hle x.property)

/-- If `Φ` is induced from a subfield `F` of `E`, then `τ⁻¹(E**) ⊆ F`. -/
private theorem comap_reflexField_reflexType_le {Φ : CMType E} {F : IntermediateField ℚ E}
    (hF : ∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom ≤ F :=
  ((IntermediateField.gc_map_comap τ.toRatAlgHom).monotone_u
    (reflexField_reflexType_le_map hF τ)).trans (IntermediateField.comap_map _ F).le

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
  have hx' : τ x = y := (τ.toRatAlgHom_apply x).symm.trans hx
  have hmem : x ∈ (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom := by
    simp [hx']
  have h' : (ρ₁ : ℂ →+* ℂ) (τ x) = (ρ₂ : ℂ →+* ℂ) (τ x) := by
    simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h ⟨x, hmem⟩
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, IntermediateField.coe_val]
  rw [← hx']
  exact h'

/-- **The double reflex is the primitive core.** A subfield `F` of `E` carries a primitive CM type
inducing `Φ` exactly when `F = τ⁻¹(E**)`, where `E**` is the reflex field of the reflex type `Φ*`.
This identifies the field only. That `τ` carries the primitive type to the double reflex `Φ**` is
not part of the statement; it follows from
`TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`. -/
theorem exists_isPrimitive_induced_eq_iff_eq_comap_reflexField_reflexType (Φ : CMType E)
    (τ : E →+* ℂ) (F : IntermediateField ℚ E) :
    (∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ ∧ Φ₀.IsPrimitive) ↔
      F = (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom := by
  obtain ⟨F₁, ⟨Φ₁, hΦ₁, hprim⟩, huniq⟩ := Φ.existsUnique_isPrimitive_induced_eq
  -- The primitive core `F₁` lies in `τ⁻¹(E**)`, from which `Φ` is induced, and conversely
  -- `E** ⊆ τ(F₁)`.
  have hF₁ : F₁ = (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom :=
    le_antisymm (le_of_isPrimitive_of_exists_induced_eq hΦ₁ hprim
      (Φ.exists_induced_comap_reflexField_reflexType_eq τ))
      (comap_reflexField_reflexType_le ⟨Φ₁, hΦ₁⟩ τ)
  refine ⟨fun h ↦ (huniq F h).trans hF₁, ?_⟩
  rintro rfl
  subst hF₁
  exact ⟨Φ₁, hΦ₁, hprim⟩

/-- **The double reflex recovers the field of a primitive type.** A CM type `Φ` on `E` is
primitive exactly when the reflex field `E**` of its reflex type `Φ*` is all of `τ(E)`. This
identifies the field only. That `Φ**` then corresponds to `Φ` under `τ` is not part of the
statement; it follows from `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`. -/
theorem isPrimitive_iff_reflexField_reflexType_eq_fieldRange (Φ : CMType E) (τ : E →+* ℂ) :
    Φ.IsPrimitive ↔ (Φ.reflexType τ).reflexField = τ.toRatAlgHom.fieldRange := by
  rw [isPrimitive_iff]
  refine ⟨fun h ↦ le_antisymm (Φ.reflexField_reflexType_le τ) ?_, fun h F hF ↦ ?_⟩
  · have htop := h _ (Φ.exists_induced_comap_reflexField_reflexType_eq τ)
    rintro _ ⟨x, rfl⟩
    exact IntermediateField.mem_comap.mp (eq_top_iff.mp htop IntermediateField.mem_top)
  · refine eq_top_iff.mpr (le_trans ?_ (comap_reflexField_reflexType_le hF τ))
    rw [h, AlgHom.fieldRange_eq_map, IntermediateField.comap_map]

end Field

end TauCeti.CMType
