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
(`TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`, in
`TauCeti.NumberTheory.NumberField.CMType.Reflex.Type`). From this:

* the reflex type `Φ*` is primitive (`TauCeti.CMType.isPrimitive_reflexType`);
* if `Φ` is induced from a subfield `F` of `E`, then `E** ⊆ τ(F)`
  (`TauCeti.CMType.reflexField_reflexType_le_map`), while `Φ` is induced from the subfield
  `F₀ = τ⁻¹(E**)` (`TauCeti.CMType.exists_induced_comap_reflexField_reflexType_eq`);
* hence `F₀` is the unique subfield of `E` carrying a primitive CM type that induces `Φ`, the
  primitive core of `(E, Φ)`
  (`TauCeti.CMType.exists_isPrimitive_induced_eq_iff_eq_comap_reflexField_reflexType`);
* the double reflex recovers the original embedded field, `E** = τ(E)`, exactly when `Φ` is
  primitive (`TauCeti.CMType.isPrimitive_iff_reflexField_reflexType_eq_fieldRange`).

The types agree as well: `Φ` is induced by `Φ**` along any lift `E** → E` of the inclusion
`E** ⊆ ℂ` through `τ` (`TauCeti.CMType.induced_reflexType_reflexType_eq`), and for primitive `Φ`
there is such a lift that is an isomorphism `E** ≅ E`, so the double reflex recovers `(E, Φ)`
(`TauCeti.CMType.IsPrimitive.exists_ringEquiv_induced_reflexType_reflexType_eq`).

Since the reflex type is defined through automorphisms of `ℂ` rather than through a chosen finite
Galois closure `L` of `E`, none of these statements depends on such a choice.

## Main results

* `TauCeti.CMType.isPrimitive_reflexType`: the reflex type is primitive.
* `TauCeti.CMType.exists_isPrimitive_induced_eq_iff_eq_comap_reflexField_reflexType`: the
  primitive core of `(E, Φ)` is `τ⁻¹(E**)`.
* `TauCeti.CMType.isPrimitive_iff_reflexField_reflexType_eq_fieldRange`: `Φ` is primitive exactly
  when `E** = τ(E)`.
* `TauCeti.CMType.IsPrimitive.exists_ringEquiv_induced_reflexType_reflexType_eq`: for primitive
  `Φ`, the double reflex `(E**, Φ**)` is isomorphic to `(E, Φ)` over `τ`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Examples 1.19 and 1.28, pp.14, 18.
-/

public section

namespace TauCeti.CMType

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

/-- **The double reflex is the primitive core.** A subfield `F` of `E` carries a primitive CM type
inducing `Φ` exactly when `F = τ⁻¹(E**)`, where `E**` is the reflex field of the reflex type `Φ*`.
The double reflex `Φ**` induces `Φ` along any lift `E** → E` of the inclusion through `τ`
(`TauCeti.CMType.induced_reflexType_reflexType_eq`). -/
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
primitive exactly when the reflex field `E**` of its reflex type `Φ*` is all of `τ(E)`. The
corresponding isomorphism of pairs `(E**, Φ**) ≅ (E, Φ)` is
`TauCeti.CMType.IsPrimitive.exists_ringEquiv_induced_reflexType_reflexType_eq`. -/
theorem isPrimitive_iff_reflexField_reflexType_eq_fieldRange (Φ : CMType E) (τ : E →+* ℂ) :
    Φ.IsPrimitive ↔ (Φ.reflexType τ).reflexField = τ.toRatAlgHom.fieldRange := by
  rw [isPrimitive_iff]
  refine ⟨fun h ↦ le_antisymm (Φ.reflexField_reflexType_le τ) ?_, fun h F hF ↦ ?_⟩
  · have htop := h _ (Φ.exists_induced_comap_reflexField_reflexType_eq τ)
    rintro _ ⟨x, rfl⟩
    exact IntermediateField.mem_comap.mp (eq_top_iff.mp htop IntermediateField.mem_top)
  · refine eq_top_iff.mpr (le_trans ?_ (comap_reflexField_reflexType_le hF τ))
    rw [h, AlgHom.fieldRange_eq_map, IntermediateField.comap_map]

/-- **The double reflex recovers a primitive pair.** If `Φ` is primitive, then the inclusion
`E** ⊆ ℂ` lifts through `τ` to an isomorphism `e : E** ≅ E`, and `Φ` is induced by the double
reflex `Φ**` along `e`. -/
theorem IsPrimitive.exists_ringEquiv_induced_reflexType_reflexType_eq {Φ : CMType E}
    (hΦ : Φ.IsPrimitive) (τ : E →+* ℂ) :
    ∃ e : (Φ.reflexType τ).reflexField ≃+* E,
      τ.comp e = ((Φ.reflexType τ).reflexField.val : (Φ.reflexType τ).reflexField →+* ℂ) ∧
      ((Φ.reflexType τ).reflexType (Φ.reflexField.val : Φ.reflexField →+* ℂ)).induced e = Φ := by
  obtain ⟨j, hj, hind⟩ := Φ.exists_induced_reflexType_reflexType_eq τ
  -- Since `E** = τ(E)`, every `x : E` is `j` of `τ x`.
  have hsurj : Function.Surjective j := fun x ↦ by
    have hx : τ x ∈ (Φ.reflexType τ).reflexField := by
      rw [(isPrimitive_iff_reflexField_reflexType_eq_fieldRange Φ τ).mp hΦ]
      exact ⟨x, rfl⟩
    exact ⟨⟨τ x, hx⟩, τ.injective (RingHom.congr_fun hj ⟨τ x, hx⟩)⟩
  exact ⟨RingEquiv.ofBijective j ⟨j.injective, hsurj⟩, hj, hind⟩

end Field

end TauCeti.CMType
