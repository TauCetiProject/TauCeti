/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.IsCM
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
* `TauCeti.CMType.mem_reflexType_star_iff`: the reflex type of the complementary type is
  complementary.
* `TauCeti.CMType.reflexType_comp`: `Φ*` for the embedding `σ ∘ τ` is `σΦ*`.
* `TauCeti.CMType.reflexField_reflexType_le`: the reflex field of `Φ*` lies in `τ(E)`.
* `TauCeti.CMType.comp_inclusion_mem_reflexType_iff`: on a field `k` containing `φ(E)` for all
  `φ ∈ Φ`, an embedding `ρ` restricts into `Φ*` exactly when `ρ ∘ φ = τ` for some `φ ∈ Φ`.
* `TauCeti.CMType.coe_reflexType_of_coe_eq_singleton`: if `Φ = {φ}`, as for an imaginary quadratic
  field, then `Φ*` for the embedding `φ` is the inclusion `E* ⊆ ℂ`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Example 1.28, p.18.
-/

public section

namespace TauCeti.CMType

variable {E : Type*} [CommRing E]

section Stabilizer

variable [StarCompCommute E] [Finite (E →+* ℂ)]

/-- Two automorphisms of `ℂ` that agree on the reflex field of `Φ` move `Φ` to the same CM type. -/
theorem smul_eq_smul_of_eqOn_reflexField (Φ : CMType E) {σ σ' : RingAut ℂ}
    (h : Set.EqOn σ σ' Φ.reflexField) : σ • Φ = σ' • Φ := by
  -- `ρ = σ⁻¹ ∘ σ'` fixes the reflex field, so it preserves `Φ`.
  let ρ : ℂ ≃ₐ[ℚ] ℂ := .ofCommutes (σ'.trans σ.symm) fun q ↦ by simp
  have hρ : ρ ∈ Φ.reflexField.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦
      (RingEquiv.symm_apply_eq σ).mpr (h hx).symm
  ext ψ
  rw [mem_smul, mem_smul]
  refine Iff.trans ?_ ((Φ.mem_fixingSubgroup_reflexField_iff ρ).mp hρ _)
  congr! 1
  ext x
  simp [ρ]

end Stabilizer

variable [Algebra ℚ E] [FiniteDimensional ℚ E] [StarCompCommute E]

/-- The **reflex type** `Φ*` of a CM type `Φ` on `E`, with respect to an embedding `τ : E → ℂ`: the
CM type on the reflex field `E*` consisting of the restrictions to `E*` of the automorphisms `σ` of
`ℂ` with `σ⁻¹ ∘ τ ∈ Φ`, that is, with `τ ∈ σΦ`. By `TauCeti.CMType.mem_reflexType_iff`, membership
of `ψ` can be tested on any extension of `ψ` to `ℂ`. -/
def reflexType (Φ : CMType E) (τ : E →+* ℂ) : CMType Φ.reflexField where
  carrier := {ψ | ∃ σ : RingAut ℂ, (∀ x : Φ.reflexField, σ x = ψ x) ∧ τ ∈ σ • Φ}
  star_mem_iff' ψ := by
    have key {ψ : Φ.reflexField →+* ℂ} {σ : RingAut ℂ} (hσ : ∀ x : Φ.reflexField, σ x = ψ x) :
        (∃ σ : RingAut ℂ, (∀ x : Φ.reflexField, σ x = ψ x) ∧ τ ∈ σ • Φ) ↔ τ ∈ σ • Φ := by
      refine ⟨fun ⟨σ', hσ', h⟩ ↦ ?_, fun h ↦ ⟨σ, hσ, h⟩⟩
      rwa [Φ.smul_eq_smul_of_eqOn_reflexField fun x hx ↦
        (hσ ⟨x, hx⟩).trans (hσ' ⟨x, hx⟩).symm]
    obtain ⟨σ, hσ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
    have hstar (x : Φ.reflexField) : (starRingAut * σ : RingAut ℂ) x = star ψ x := by
      simp [RingHom.star_apply, hσ]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, key hσ, key hstar, mul_smul, starRingAut_smul,
      mem_star]

/-- **Membership in the reflex type** is tested on any extension `σ` of `ψ` to an automorphism of
`ℂ`: `ψ ∈ Φ*` exactly when `σ⁻¹ ∘ τ ∈ Φ`. -/
theorem mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {ψ : Φ.reflexField →+* ℂ} {σ : RingAut ℂ}
    (hσ : ∀ x : Φ.reflexField, σ x = ψ x) :
    ψ ∈ Φ.reflexType τ ↔ (σ.symm : ℂ →+* ℂ).comp τ ∈ Φ := by
  rw [← mem_smul]
  refine ⟨fun ⟨σ', hσ', h⟩ ↦ ?_, fun h ↦ ⟨σ, hσ, h⟩⟩
  rwa [Φ.smul_eq_smul_of_eqOn_reflexField fun x hx ↦ (hσ ⟨x, hx⟩).trans (hσ' ⟨x, hx⟩).symm]

/-- The restriction of an automorphism `σ` of `ℂ` to `E*` lies in the reflex type exactly when
`σ⁻¹ ∘ τ` lies in `Φ`. -/
@[simp]
theorem comp_val_mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} {σ : RingAut ℂ} :
    (σ : ℂ →+* ℂ).comp (Φ.reflexField.val : Φ.reflexField →+* ℂ) ∈ Φ.reflexType τ ↔
      (σ.symm : ℂ →+* ℂ).comp τ ∈ Φ :=
  mem_reflexType_iff fun _ ↦ rfl

/-- The inclusion `E* ⊆ ℂ` lies in the reflex type exactly when `τ` lies in `Φ`. -/
@[simp]
theorem val_mem_reflexType_iff {Φ : CMType E} {τ : E →+* ℂ} :
    (Φ.reflexField.val : Φ.reflexField →+* ℂ) ∈ Φ.reflexType τ ↔ τ ∈ Φ :=
  mem_reflexType_iff (σ := 1) fun _ ↦ rfl

/-- **Change of the embedding.** The reflex type with respect to `σ ∘ τ` is the image under `σ` of
the reflex type with respect to `τ`. -/
theorem reflexType_comp (Φ : CMType E) (σ : RingAut ℂ) (τ : E →+* ℂ) :
    Φ.reflexType ((σ : ℂ →+* ℂ).comp τ) = σ • Φ.reflexType τ := by
  ext ψ
  obtain ⟨ρ, hρ⟩ := Φ.reflexField.exists_ringEquiv_apply_eq_of_isAlgebraic ψ
  have h (x : Φ.reflexField) : (ρ.trans σ.symm : RingAut ℂ) x = (σ.symm : ℂ →+* ℂ).comp ψ x := by
    simp [hρ]
  rw [mem_smul, mem_reflexType_iff hρ, mem_reflexType_iff h]
  congr! 1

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

/-- **The reflex field of the reflex type lies in `τ(E)`.** An automorphism fixing `τ(E)` preserves
the reflex type, hence fixes its reflex field. -/
theorem reflexField_reflexType_le {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [StarCompCommute E] (Φ : CMType E) (τ : E →+* ℂ) :
    (Φ.reflexType τ).reflexField ≤ τ.toRatAlgHom.fieldRange := by
  intro z hz
  suffices z ∈ Set.range (algebraMap τ.toRatAlgHom.fieldRange ℂ) by
    obtain ⟨x, rfl⟩ := this
    exact x.property
  refine (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed z).mpr fun σ ↦ ?_
  have hτ : ((σ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp τ = τ :=
    RingHom.ext fun x ↦ σ.commutes ⟨τ x, x, rfl⟩
  have hσ := Φ.reflexType_comp (σ : ℂ ≃+* ℂ) τ
  rw [hτ] at hσ
  refine (IntermediateField.mem_fixingSubgroup_iff _ (σ.restrictScalars ℚ)).mp
    (((Φ.reflexType τ).mem_fixingSubgroup_reflexField_iff _).mpr fun ψ ↦ ?_) z hz
  conv_lhs => rw [hσ]
  exact comp_mem_smul_iff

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
