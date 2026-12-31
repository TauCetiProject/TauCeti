/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Conjugacy classes of homomorphisms with values in a subgroup

Let `S` be a subgroup of a group `K`. The inclusion of `S` induces a map from the conjugacy classes
of homomorphisms to `S` to those of homomorphisms to `K`. This file describes the image and the
injectivity of this map by homomorphisms to `K` with values in `S`.

## Main results

* `MonoidHom.ConjugacyClass.mem_range_postcomp_subtype_iff`: the image consists of the classes of
  the homomorphisms with a conjugate that has values in `S`.
* `MonoidHom.ConjugacyClass.postcomp_subtype_injective_iff`: the map is injective exactly when
  conjugate homomorphisms with values in `S` are conjugate by an element of `S`.
-/

public section

namespace MonoidHom.ConjugacyClass

variable {G K : Type*} [Monoid G] [Group K]

/-- A homomorphism is conjugate to one with values in the subgroup `S` exactly when some conjugate
of it has all its values in `S`. -/
theorem mem_range_postcomp_subtype_iff {S : Subgroup K} {ρ : G →* K} :
    ρ.conjugacyClass ∈ Set.range (postcomp S.subtype) ↔ ∃ k : K, ∀ x, k * ρ x * k⁻¹ ∈ S := by
  constructor
  · rintro ⟨c, hc⟩
    revert hc
    refine c.induction_on fun σ hσ ↦ ?_
    rw [postcomp_conjugacyClass, conjugacyClass_eq_iff] at hσ
    obtain ⟨k, hk⟩ := hσ
    refine ⟨k, fun x ↦ ?_⟩
    have hx := DFunLike.congr_fun hk x
    simp only [comp_apply, Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply] at hx
    exact hx ▸ (σ x).property
  · rintro ⟨k, hk⟩
    refine ⟨(((MulAut.conj k).toMonoidHom.comp ρ).codRestrict S hk).conjugacyClass, ?_⟩
    rw [postcomp_conjugacyClass, conjugacyClass_eq_iff]
    exact ⟨k, MonoidHom.ext fun x ↦ by simp⟩

/-- The inclusion of a subgroup `S` is injective on conjugacy classes of homomorphisms exactly when
any two conjugate homomorphisms with values in `S` are conjugate by an element of `S`. -/
theorem postcomp_subtype_injective_iff {S : Subgroup K} :
    Function.Injective (postcomp S.subtype : ConjugacyClass G S → ConjugacyClass G K) ↔
      ∀ ρ σ : G →* K, (∀ x, ρ x ∈ S) → (∀ x, σ x ∈ S) → ρ.conjugacyClass = σ.conjugacyClass →
        ∃ k ∈ S, ρ = (MulAut.conj k).toMonoidHom.comp σ := by
  constructor
  · intro h ρ σ hρ hσ hρσ
    obtain ⟨k, hk⟩ := conjugacyClass_eq_iff.mp <| @h (ρ.codRestrict S hρ).conjugacyClass
      (σ.codRestrict S hσ).conjugacyClass <| by
        rw [postcomp_conjugacyClass, postcomp_conjugacyClass]
        convert hρσ <;> ext <;> simp
    exact ⟨k, k.property, MonoidHom.ext fun x ↦ by
      simpa using congrArg Subtype.val (DFunLike.congr_fun hk x)⟩
  · refine fun h c d ↦ c.induction_on fun ρ ↦ d.induction_on fun σ hρσ ↦ ?_
    rw [postcomp_conjugacyClass, postcomp_conjugacyClass] at hρσ
    obtain ⟨k, hkS, hk⟩ := h _ _ (fun x ↦ (ρ x).property) (fun x ↦ (σ x).property) hρσ
    exact conjugacyClass_eq_iff.mpr ⟨⟨k, hkS⟩, MonoidHom.ext fun x ↦ Subtype.ext <| by
      simpa using DFunLike.congr_fun hk x⟩

end MonoidHom.ConjugacyClass
