/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.IsCM
import TauCeti.Algebra.Ring.Hom
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The reflex CM type

Let `Φ` be a CM type on `E`, with reflex field `E* ⊆ ℂ`, and let `τ : E → ℂ` be an embedding. Every
embedding `ψ : E* → ℂ` extends to an automorphism `σ` of `ℂ`, and whether `σ⁻¹ ∘ τ` lies in `Φ` does
not depend on the extension, because two extensions differ by an automorphism fixing `E*`, which
preserves `Φ`. The **reflex type** `Φ*` consists of the `ψ` for which `σ⁻¹ ∘ τ ∈ Φ`. It is a CM type
on `E*`.

Milne takes for `τ` the inclusion of a CM field `E ⊆ ℂ`, chooses a finite Galois extension `L`
of `ℚ` in `ℂ` containing `E`, puts `Φ_L = {σ ∈ Gal(L/ℚ) : σ|_E ∈ Φ}`, writes `Φ_L⁻¹` as a disjoint
union of cosets `ψ_j Gal(L/E*)`, and defines `Φ* = {ψ_j|_{E*}}`. Since every automorphism of `L`
extends to `ℂ`, this is the same set of embeddings. An abstract field `E` has no preferred
embedding, so `τ` is an argument here; changing it to `σ ∘ τ` changes `Φ*` to `σΦ*`.

The definition makes sense on every finite-dimensional `ℚ`-algebra whose complex embeddings satisfy
`TauCeti.CMType.StarCompCommute`. On a product of CM fields `τ` factors through one of the factors,
and `Φ*` depends only on the component of `Φ` there.

## Main definitions

* `TauCeti.CMType.reflexType Φ τ`: the reflex type `Φ*` on `E*`.

## Main results

* `TauCeti.CMType.mem_reflexType_iff`: if `σ` extends `ψ`, then `ψ ∈ Φ*` exactly when
  `σ⁻¹ ∘ τ ∈ Φ`.
* `TauCeti.CMType.comp_inclusion_mem_reflexType_iff_symm_comp_mem`: the same for the restriction to
  `E*` of an embedding of a larger subfield of `ℂ`.
* `TauCeti.CMType.mem_reflexType_star_iff`: the reflex type of the complementary type is
  complementary.
* `TauCeti.CMType.reflexType_comp`: `Φ*` for the embedding `σ ∘ τ` is `σΦ*`.
* `TauCeti.CMType.reflexField_reflexType_le_map`: if `Φ` is induced from a subfield `F` of `E`, then
  the reflex field of `Φ*` lies in `τ(F)`.
* `TauCeti.CMType.comp_val_mem_reflexType_reflexType_iff`: membership in the double reflex, the
  reflex type of `Φ*` for the inclusion `E* ⊆ ℂ`, is read off from `Φ`.
* `TauCeti.CMType.reflexField_reflexType_le`: the reflex field of `Φ*` lies in `τ(E)`.
* `TauCeti.CMType.comap_reflexField_reflexType_le`,
  `TauCeti.CMType.exists_induced_comap_reflexField_reflexType_eq`: the preimage under `τ` of the
  reflex field of `Φ*` lies in every subfield from which `Φ` is induced, and `Φ` is induced
  from it.
* `TauCeti.CMType.induced_reflexType_reflexType_eq`,
  `TauCeti.CMType.exists_induced_reflexType_reflexType_eq`: `Φ` is induced by the double reflex
  along any lift `E** → E` of the inclusion `E** ⊆ ℂ` through `τ`, and such a lift exists.
* `TauCeti.CMType.comp_inclusion_mem_reflexType_iff`: on a field `k` containing `φ(E)` for all
  `φ ∈ Φ`, an embedding `ρ` restricts into `Φ*` exactly when `ρ ∘ φ = τ` for some `φ ∈ Φ`.
* `TauCeti.CMType.StarCompCommute.of_coe_eq_singleton`: a ring with a one-element CM type has
  `TauCeti.CMType.StarCompCommute`.
* `TauCeti.CMType.coe_reflexType_of_coe_eq_singleton`: if `Φ = {φ}`, as for an imaginary quadratic
  field, then `Φ*` for the embedding `φ` is the inclusion `E* ⊆ ℂ`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Example 1.28, p.18.
-/

public section

namespace TauCeti.CMType

variable {E : Type*} [CommRing E]

variable [Algebra ℚ E] [FiniteDimensional ℚ E] [StarCompCommute E]

/-- Whether some extension `σ'` of `ψ` to `ℂ` has `τ ∈ σ'Φ` can be tested on any one extension `σ`,
since two extensions agree on `E*`. -/
private theorem exists_extension_mem_smul_iff {Φ : CMType E} {τ : E →+* ℂ}
    {ψ : Φ.reflexField →+* ℂ} {σ : RingAut ℂ} (hσ : ∀ x : Φ.reflexField, σ x = ψ x) :
    (∃ σ' : RingAut ℂ, (∀ x : Φ.reflexField, σ' x = ψ x) ∧ τ ∈ σ' • Φ) ↔ τ ∈ σ • Φ := by
  refine ⟨fun ⟨σ', hσ', h⟩ ↦ ?_, fun h ↦ ⟨σ, hσ, h⟩⟩
  rwa [Φ.smul_eq_smul_of_eqOn_reflexField fun x hx ↦ (hσ ⟨x, hx⟩).trans (hσ' ⟨x, hx⟩).symm]

/-- The **reflex type** `Φ*` of a CM type `Φ` on `E`, with respect to an embedding `τ : E → ℂ`: the
CM type on the reflex field `E*` consisting of the restrictions to `E*` of the automorphisms `σ` of
`ℂ` with `σ⁻¹ ∘ τ ∈ Φ`, that is, with `τ ∈ σΦ`. By `TauCeti.CMType.mem_reflexType_iff`, membership
of `ψ` can be tested on any extension of `ψ` to `ℂ`. -/
def reflexType (Φ : CMType E) (τ : E →+* ℂ) : CMType Φ.reflexField where
  carrier := {ψ | ∃ σ : RingAut ℂ, (∀ x : Φ.reflexField, σ x = ψ x) ∧ τ ∈ σ • Φ}
  star_mem_iff' ψ := by
    obtain ⟨σ, hσ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
    have hstar (x : Φ.reflexField) : (starRingAut * σ : RingAut ℂ) x = star ψ x := by
      simp [RingHom.star_apply, hσ]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_extension_mem_smul_iff hσ,
      exists_extension_mem_smul_iff hstar, mul_smul, starRingAut_smul, mem_star]

/-- **Membership in the reflex type** is tested on any extension `σ` of `ψ` to an automorphism of
`ℂ`: `ψ ∈ Φ*` exactly when `σ⁻¹ ∘ τ ∈ Φ`. -/
theorem mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {ψ : Φ.reflexField →+* ℂ} {σ : RingAut ℂ}
    (hσ : ∀ x : Φ.reflexField, σ x = ψ x) :
    ψ ∈ Φ.reflexType τ ↔ (σ.symm : ℂ →+* ℂ).comp τ ∈ Φ := by
  rw [← mem_smul]
  exact exists_extension_mem_smul_iff hσ

/-- **Membership in the reflex type for embeddings of a larger field.** Let `ρ` be an embedding of a
field `k ⊆ ℂ` containing `E*`, and `σ` an automorphism of `ℂ` that extends `ρ`. The restriction of
`ρ` to `E*` lies in the reflex type exactly when `σ⁻¹ ∘ τ` lies in `Φ`. -/
theorem comp_inclusion_mem_reflexType_iff_symm_comp_mem {Φ : CMType E} {τ : E →+* ℂ}
    {k : IntermediateField ℚ ℂ} (hk : Φ.reflexField ≤ k) {ρ : k →+* ℂ} {σ : RingAut ℂ}
    (hσ : ∀ x : k, σ x = ρ x) :
    ρ.comp (IntermediateField.inclusion hk) ∈ Φ.reflexType τ ↔ (σ.symm : ℂ →+* ℂ).comp τ ∈ Φ :=
  mem_reflexType_iff fun x ↦ hσ (IntermediateField.inclusion hk x)

/-- The restriction of an automorphism `σ` of `ℂ` to `E*` lies in the reflex type exactly when
`σ⁻¹ ∘ τ` lies in `Φ`. -/
@[simp]
theorem comp_val_mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {σ : RingAut ℂ} :
    (σ : ℂ →+* ℂ).comp (Φ.reflexField.val : Φ.reflexField →+* ℂ) ∈ Φ.reflexType τ ↔
      (σ.symm : ℂ →+* ℂ).comp τ ∈ Φ :=
  mem_reflexType_iff fun _ ↦ rfl

/-- The restriction of a composite `σ ∘ ρ` of automorphisms of `ℂ` to `E*` lies in the reflex type
exactly when `ρ⁻¹ ∘ σ⁻¹ ∘ τ` lies in `Φ`. For `ρ = 1` this is
`TauCeti.CMType.comp_val_mem_reflexType_iff`. -/
theorem comp_comp_val_mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {σ ρ : RingAut ℂ} :
    (σ : ℂ →+* ℂ).comp ((ρ : ℂ →+* ℂ).comp (Φ.reflexField.val : Φ.reflexField →+* ℂ)) ∈
        Φ.reflexType τ ↔
      (ρ.symm : ℂ →+* ℂ).comp ((σ.symm : ℂ →+* ℂ).comp τ) ∈ Φ := by
  rw [mem_reflexType_iff (σ := ρ.trans σ) fun x ↦ by simp, RingEquiv.symm_trans,
    RingEquiv.toRingHom_trans, RingHom.comp_assoc]

/-- **Membership in the double reflex.** The restriction of an automorphism `σ` of `ℂ` to the
reflex field `E**` of the reflex type `Φ*` lies in the reflex type of `Φ*` for the inclusion
`E* ⊆ ℂ` exactly when `σ ∘ τ` lies in `Φ`. -/
theorem comp_val_mem_reflexType_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {σ : RingAut ℂ} :
    (σ : ℂ →+* ℂ).comp
        ((Φ.reflexType τ).reflexField.val : (Φ.reflexType τ).reflexField →+* ℂ) ∈
      (Φ.reflexType τ).reflexType (Φ.reflexField.val : Φ.reflexField →+* ℂ) ↔
      (σ : ℂ →+* ℂ).comp τ ∈ Φ := by
  rw [comp_val_mem_reflexType_iff, comp_val_mem_reflexType_iff, RingEquiv.symm_symm]

/-- The inclusion `E* ⊆ ℂ` lies in the reflex type exactly when `τ` lies in `Φ`. -/
@[simp]
theorem val_mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} :
    (Φ.reflexField.val : Φ.reflexField →+* ℂ) ∈ Φ.reflexType τ ↔ τ ∈ Φ :=
  mem_reflexType_iff (σ := 1) fun _ ↦ rfl

/-- **Change of the embedding.** The reflex type with respect to `σ ∘ τ` is the image under `σ` of
the reflex type with respect to `τ`. -/
@[simp]
theorem reflexType_comp (Φ : CMType E) (σ : RingAut ℂ) (τ : E →+* ℂ) :
    Φ.reflexType ((σ : ℂ →+* ℂ).comp τ) = σ • Φ.reflexType τ := by
  ext ψ
  obtain ⟨ρ, hρ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  have h (x : Φ.reflexField) : (ρ.trans σ.symm : RingAut ℂ) x = (σ.symm : ℂ →+* ℂ).comp ψ x := by
    simp [hρ]
  have hc : ((ρ.trans σ.symm).symm : ℂ →+* ℂ).comp τ =
      (ρ.symm : ℂ →+* ℂ).comp ((σ : ℂ →+* ℂ).comp τ) := by
    ext x
    simp
  rw [mem_smul, mem_reflexType_iff hρ, mem_reflexType_iff h, hc]

/-- The reflex type of the complementary type is the complement of the reflex type, once both are
read on the common reflex field of `Φ` and `star Φ`. -/
theorem mem_reflexType_star_iff {Φ : CMType E} {τ : E →+* ℂ} {ψ : Φ.reflexField →+* ℂ} :
    ψ.comp (IntermediateField.inclusion Φ.reflexField_star.le) ∈ (star Φ).reflexType τ ↔
      ψ ∉ Φ.reflexType τ := by
  obtain ⟨σ, hσ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  have h (x : (star Φ).reflexField) :
      σ x = ψ.comp (IntermediateField.inclusion Φ.reflexField_star.le) x :=
    hσ (IntermediateField.inclusion Φ.reflexField_star.le x)
  rw [mem_reflexType_iff h, mem_reflexType_iff hσ, mem_star]

/-- **The double reflex lies in the field of an inducing type.** If `Φ` is induced from a
subfield `F` of `E`, then the reflex field `E**` of the reflex type `Φ*` lies in `τ(F)`. For
`F = E` this is `TauCeti.CMType.reflexField_reflexType_le`. -/
theorem reflexField_reflexType_le_map {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [StarCompCommute E] {Φ : CMType E} {F : IntermediateField ℚ E}
    (hF : ∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField ≤ F.map τ.toRatAlgHom := by
  -- An automorphism `σ` of `ℂ` fixing `τ(F)` preserves `Φ*`, so it fixes `E**`.
  refine IntermediateField.le_iff_fixingSubgroup_le.mpr fun σ hσ ↦
    ((Φ.reflexType τ).mem_fixingSubgroup_reflexField_iff σ).mpr fun ψ ↦ ?_
  obtain ⟨ρ, hρ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  obtain rfl : (ρ : ℂ →+* ℂ).comp (Φ.reflexField.val : Φ.reflexField →+* ℂ) = ψ := RingHom.ext hρ
  -- `σ ∘ ρ` and `ρ` restrict into `Φ*` exactly when `ρ⁻¹ ∘ σ⁻¹ ∘ τ` and `ρ⁻¹ ∘ τ` lie in `Φ`, and
  -- these embeddings agree on `F` because `σ⁻¹` fixes `τ(F)`.
  rw [← AlgEquiv.toRingEquiv_toRingHom, comp_comp_val_mem_reflexType_iff,
    comp_val_mem_reflexType_iff]
  refine (exists_induced_algebraMap_eq_iff Φ).mp hF _ _ fun x ↦ ?_
  have hx : σ.symm (τ x) = τ x := by
    simpa using (IntermediateField.mem_fixingSubgroup_iff _ _).mp (inv_mem hσ) _
      ((IntermediateField.mem_map _).mpr ⟨x, x.property, τ.toRatAlgHom_apply x⟩)
  simp [hx]

/-- **The reflex field of the reflex type lies in `τ(E)`.** This is the case `F = E` of
`TauCeti.CMType.reflexField_reflexType_le_map`, since every CM type is induced from itself. -/
theorem reflexField_reflexType_le {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [StarCompCommute E] (Φ : CMType E) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField ≤ τ.toRatAlgHom.fieldRange := by
  rw [AlgHom.fieldRange_eq_map]
  exact reflexField_reflexType_le_map (exists_induced_top_eq Φ) τ

/-- If `Φ` is induced from a subfield `F` of `E`, then `τ⁻¹(E**) ⊆ F`. -/
theorem comap_reflexField_reflexType_le {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] [StarCompCommute E] {Φ : CMType E} {F : IntermediateField ℚ E}
    (hF : ∃ Φ₀ : CMType F, Φ₀.induced (algebraMap F E) = Φ) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField.comap τ.toRatAlgHom ≤ F :=
  ((IntermediateField.gc_map_comap τ.toRatAlgHom).monotone_u
    (reflexField_reflexType_le_map hF τ)).trans (IntermediateField.comap_map _ F).le

/-- **The double reflex induces `Φ`.** If `j : E** → E` lifts the inclusion `E** ⊆ ℂ` through `τ`,
then `Φ` is induced along `j` by the double reflex `Φ**`, the reflex type of `Φ*` for the inclusion
`E* ⊆ ℂ`. Such a `j` exists by `TauCeti.CMType.exists_induced_reflexType_reflexType_eq`. -/
theorem induced_reflexType_reflexType_eq {E : Type*} [Field E] [NumberField E]
    [StarCompCommute E] (Φ : CMType E) {τ : E →+* ℂ} {j : (Φ.reflexType τ).reflexField →+* E}
    (hj : τ.comp j = ((Φ.reflexType τ).reflexField.val : (Φ.reflexType τ).reflexField →+* ℂ)) :
    ((Φ.reflexType τ).reflexType (Φ.reflexField.val : Φ.reflexField →+* ℂ)).induced j = Φ := by
  ext φ
  obtain ⟨ρ, rfl⟩ := RingHom.exists_ringEquiv_comp_eq_of_isAlgebraic τ φ
  rw [mem_induced, RingHom.comp_assoc, hj, comp_val_mem_reflexType_reflexType_iff]

/-- **The double reflex induces `Φ` along a lift of `τ`.** Since `E** ⊆ τ(E)`
(`TauCeti.CMType.reflexField_reflexType_le`), the inclusion `E** ⊆ ℂ` lifts through `τ` to some
`j : E** → E`, and `Φ` is induced along `j` by the double reflex `Φ**`. -/
theorem exists_induced_reflexType_reflexType_eq {E : Type*} [Field E] [NumberField E]
    [StarCompCommute E] (Φ : CMType E) (τ : E →+* ℂ) :
    ∃ j : (Φ.reflexType τ).reflexField →+* E,
      τ.comp j = ((Φ.reflexType τ).reflexField.val : (Φ.reflexType τ).reflexField →+* ℂ) ∧
      ((Φ.reflexType τ).reflexType (Φ.reflexField.val : Φ.reflexField →+* ℂ)).induced j = Φ := by
  have h (y : (Φ.reflexType τ).reflexField) :
      ∃ x, τ x = ((Φ.reflexType τ).reflexField.val : _ →+* ℂ) y := by
    obtain ⟨x, hx⟩ := Φ.reflexField_reflexType_le τ y.property
    exact ⟨x, (τ.toRatAlgHom_apply x).symm.trans hx⟩
  have hj := RingHom.codRestrictOfInjective_comp _ τ τ.injective h
  exact ⟨_, hj, Φ.induced_reflexType_reflexType_eq hj⟩

/-- **`Φ` is induced from the preimage of the double reflex field.** The CM type `Φ` is induced
from the subfield `τ⁻¹(E**)` of `E`, where `E**` is the reflex field of the reflex type `Φ*`. -/
theorem exists_induced_comap_reflexField_reflexType_eq {E : Type*} [Field E] [NumberField E]
    [StarCompCommute E] (Φ : CMType E) (τ : E →+* ℂ) :
    ∃ Φ₀ : CMType ((Φ.reflexType τ).reflexField.comap τ.toRatAlgHom),
      Φ₀.induced (algebraMap _ E) = Φ := by
  obtain ⟨j, hj, hind⟩ := Φ.exists_induced_reflexType_reflexType_eq τ
  refine (exists_induced_algebraMap_eq_iff Φ).mpr fun φ ψ h ↦ ?_
  -- `Φ` is induced along `j`, and `φ`, `ψ` agree on `j(E**) ⊆ τ⁻¹(E**)`.
  rw [← SetLike.ext_iff.mp hind φ, ← SetLike.ext_iff.mp hind ψ, mem_induced, mem_induced]
  refine Eq.to_iff (congrArg (· ∈ _) (RingHom.ext fun y ↦ h ⟨j y, ?_⟩))
  simp [← RingHom.comp_apply τ j, hj]

/-- **A one-element CM type forces `StarCompCommute`.** If `Φ = {φ}`, then `φ` and its conjugate are
the only embeddings, so composition with an endomorphism of `ℂ` fixes both or exchanges them. -/
theorem StarCompCommute.of_coe_eq_singleton {F : Type*} [CommRing F] {Φ : CMType F} {φ : F →+* ℂ}
    (hΦ : (Φ : Set (F →+* ℂ)) = {φ}) : StarCompCommute F where
  star_comp σ ψ := by
    have hmem (χ : F →+* ℂ) : χ ∈ Φ ↔ χ = φ := by rw [← SetLike.mem_coe, hΦ, Set.mem_singleton_iff]
    have hne : σ.comp (star ψ) ≠ σ.comp ψ := fun h ↦ Φ.ringHom_star_ne_self ψ <|
      RingHom.ext fun x ↦ σ.injective (RingHom.congr_fun h x)
    have heq {χ χ' : F →+* ℂ} (h : χ ∈ Φ ↔ χ' ∈ Φ) : χ = χ' := by
      by_cases hχ : χ ∈ Φ
      · rw [(hmem χ).mp hχ, (hmem χ').mp (h.mp hχ)]
      · have h₁ := (hmem _).mp ((Φ.star_mem_iff χ).mpr hχ)
        have h₂ := (hmem _).mp ((Φ.star_mem_iff χ').mpr (mt h.mpr hχ))
        exact star_injective (h₁.trans h₂.symm)
    refine heq ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra h'
      exact hne (heq (iff_of_false h' ((Φ.star_mem_iff _).mp h)))
    · exact (Φ.star_mem_iff _).mpr fun h' ↦ hne (heq (iff_of_true h h'))

/-- **The reflex type of a one-element type.** If `Φ = {φ}`, as on an imaginary quadratic field,
then its reflex type with respect to `φ` consists of the inclusion `E* ⊆ ℂ`. -/
theorem coe_reflexType_of_coe_eq_singleton {Φ : CMType E} {φ : E →+* ℂ}
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ}) :
    (Φ.reflexType φ : Set (Φ.reflexField →+* ℂ)) = {(Φ.reflexField.val : _ →+* ℂ)} := by
  have hmem {ψ : E →+* ℂ} : ψ ∈ Φ ↔ ψ = φ := by
    rw [← SetLike.mem_coe, hΦ, Set.mem_singleton_iff]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨val_mem_reflexType_iff.mpr (hmem.mpr rfl), ?_⟩
  intro ψ hψ
  obtain ⟨σ, hσ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  -- `σ⁻¹ ∘ φ = φ`, so `σ` preserves `{φ}` and fixes `E*`.
  rw [SetLike.mem_coe, mem_reflexType_iff hσ, hmem] at hψ
  have hfix : (AlgEquiv.ofCommutes σ fun q ↦ by simp : ℂ ≃ₐ[ℚ] ℂ) ∈
      Φ.reflexField.fixingSubgroup := by
    refine (Φ.mem_fixingSubgroup_reflexField_iff _).mpr fun χ ↦ ?_
    rw [hmem, hmem]
    constructor
    · intro h
      rw [← hψ, ← h]
      ext x
      simp
    · rintro rfl
      ext x
      simpa using (RingEquiv.symm_apply_eq σ).mp (RingHom.congr_fun hψ x) |>.symm
  ext x
  rw [← hσ]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix x x.property

/-- If `k` contains the images `φ(E)` for `φ ∈ Φ`, an embedding `ρ` of `k` restricts to an element
of the reflex type exactly when `ρ ∘ φ = τ` for some `φ ∈ Φ`. -/
theorem comp_inclusion_mem_reflexType_iff {E : Type*} [Field E] [NumberField E]
    [StarCompCommute E] {Φ : CMType E} {τ : E →+* ℂ}
    {k : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ k]
    (hk : ∀ φ ∈ Φ, φ.toRatAlgHom.fieldRange ≤ k) {ρ : k →+* ℂ} :
    ρ.comp (IntermediateField.inclusion (reflexField_le_of_forall_fieldRange_le hk)) ∈
        Φ.reflexType τ ↔
      ∃ (φ : E →+* ℂ) (hφ : φ ∈ Φ), ∀ c : E, ρ ⟨φ c, hk φ hφ ⟨c, rfl⟩⟩ = τ c := by
  obtain ⟨σ, hσ⟩ := k.exists_ringEquiv_apply_eq_of_isAlgebraic ρ
  have h (x : Φ.reflexField) : σ x =
      ρ.comp (IntermediateField.inclusion (reflexField_le_of_forall_fieldRange_le hk)) x :=
    hσ (IntermediateField.inclusion (reflexField_le_of_forall_fieldRange_le hk) x)
  rw [mem_reflexType_iff h]
  constructor
  · exact fun hτ ↦ ⟨_, hτ, fun c ↦ (hσ _).symm.trans (σ.apply_symm_apply (τ c))⟩
  · rintro ⟨φ, hφ, hρ⟩
    convert hφ
    ext c
    exact (RingEquiv.symm_apply_eq σ).mpr ((hρ c).symm.trans (hσ _).symm)

end TauCeti.CMType
