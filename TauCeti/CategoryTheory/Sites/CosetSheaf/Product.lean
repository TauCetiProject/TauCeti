/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import TauCeti.CategoryTheory.Sites.CosetSheaf.Basic

/-!
# Products of quotient sheaves of group presheaves

Let `i : N ⟶ G`, `i₁ : N₁ ⟶ G₁` and `i₂ : N₂ ⟶ G₂` be morphisms of presheaves of groups on a site,
and let `β₁ : G ⟶ G₁` and `β₂ : G ⟶ G₂` be jointly surjective onto `G₁ × G₂`, the image of `N` being
the preimage of the product of the images of `N₁` and `N₂`. For example, `G = G₁ × G₂` and
`N = N₁ × N₂`. Then the induced maps of the coset sheaves of
`TauCeti.CategoryTheory.cosetSheaf` exhibit `G/N` as the product of `G₁/N₁` and `G₂/N₂`: this holds
for the presheaves of cosets, and sheafification preserves finite limits.

## Main declarations

* `TauCeti.CategoryTheory.cosetPresheaf.isLimitBinaryFanMap`: the product of coset presheaves.
* `TauCeti.CategoryTheory.cosetSheaf.isLimitBinaryFanMap`: the product of coset sheaves.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w' w v u

noncomputable section

section Presheaf

variable {D : Type u} [Category.{v} D] {N G N₁ G₁ N₂ G₂ : D ⥤ GrpCat.{w}} {i : N ⟶ G}
  {i₁ : N₁ ⟶ G₁} {i₂ : N₂ ⟶ G₂}

/-- **Products of coset presheaves.** Suppose that `β₁` and `β₂` are jointly surjective onto
`G₁ × G₂`, and that a section of `G` comes from `N` exactly when its two components come from `N₁`
and `N₂`. Then the induced maps exhibit the presheaf of cosets of `N` in `G` as the product of the
presheaves of cosets of `N₁` in `G₁` and of `N₂` in `G₂`. -/
def cosetPresheaf.isLimitBinaryFanMap (β₁ : G ⟶ G₁) (β₂ : G ⟶ G₂)
    (h₁ : ∀ X, ∀ n ∈ (i.app X).hom.range, β₁.app X n ∈ (i₁.app X).hom.range)
    (h₂ : ∀ X, ∀ n ∈ (i.app X).hom.range, β₂.app X n ∈ (i₂.app X).hom.range)
    (hsurj : ∀ X (g₁ : G₁.obj X) (g₂ : G₂.obj X), ∃ g, β₁.app X g = g₁ ∧ β₂.app X g = g₂)
    (hmem : ∀ X g, β₁.app X g ∈ (i₁.app X).hom.range → β₂.app X g ∈ (i₂.app X).hom.range →
      g ∈ (i.app X).hom.range) :
    IsLimit (BinaryFan.mk (cosetPresheaf.map.{w'} β₁ h₁) (cosetPresheaf.map.{w'} β₂ h₂)) := by
  refine evaluationJointlyReflectsLimits _ fun X ↦ (isLimitMapConeBinaryFanEquiv _ _ _).symm ?_
  have hbij : Function.Bijective fun q : (cosetPresheaf.{w'} i).obj X ↦
      ((cosetPresheaf.map.{w'} β₁ h₁).app X q, (cosetPresheaf.map.{w'} β₂ h₂).app X q) := by
    refine ⟨fun q q' hq ↦ ?_, fun ⟨q₁, q₂⟩ ↦ ?_⟩
    · induction q using cosetPresheaf.induction_on i with | h g =>
      induction q' using cosetPresheaf.induction_on i with | h g' =>
      obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.mp hq
      simp only [cosetPresheaf.map_app_mk, cosetPresheaf.mk_eq_mk_iff, ← map_inv, ← map_mul]
        at hq₁ hq₂
      exact (cosetPresheaf.mk_eq_mk_iff i X g g').mpr (hmem X _ hq₁ hq₂)
    · induction q₁ using cosetPresheaf.induction_on i₁ with | h g₁ =>
      induction q₂ using cosetPresheaf.induction_on i₂ with | h g₂ =>
      obtain ⟨g, rfl, rfl⟩ := hsurj X g₁ g₂
      exact ⟨cosetPresheaf.mk i X g, by simp⟩
  exact (Types.binaryProductLimit _ _).ofIsoLimit
    (BinaryFan.ext (Equiv.ofBijective _ hbij).toIso (by ext; rfl) (by ext; rfl)).symm

end Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {N G N₁ G₁ N₂ G₂ : Cᵒᵖ ⥤ GrpCat.{w}} {i : N ⟶ G} {i₁ : N₁ ⟶ G₁} {i₂ : N₂ ⟶ G₂}
  [HasSheafify J (Type (max w w'))]

/-- **Products of coset sheaves.** Suppose that `β₁` and `β₂` are jointly surjective onto
`G₁ × G₂`, and that a section of `G` comes from `N` exactly when its two components come from `N₁`
and `N₂`. Then the induced maps exhibit the coset sheaf `G/N` as the product of `G₁/N₁` and
`G₂/N₂`. -/
def cosetSheaf.isLimitBinaryFanMap (β₁ : G ⟶ G₁) (β₂ : G ⟶ G₂)
    (h₁ : ∀ X, ∀ n ∈ (i.app X).hom.range, β₁.app X n ∈ (i₁.app X).hom.range)
    (h₂ : ∀ X, ∀ n ∈ (i.app X).hom.range, β₂.app X n ∈ (i₂.app X).hom.range)
    (hsurj : ∀ X (g₁ : G₁.obj X) (g₂ : G₂.obj X), ∃ g, β₁.app X g = g₁ ∧ β₂.app X g = g₂)
    (hmem : ∀ X g, β₁.app X g ∈ (i₁.app X).hom.range → β₂.app X g ∈ (i₂.app X).hom.range →
      g ∈ (i.app X).hom.range) :
    IsLimit (BinaryFan.mk (cosetSheaf.map.{w'} J β₁ h₁) (cosetSheaf.map.{w'} J β₂ h₂)) :=
  (mapIsLimitOfPreservesOfIsLimit (presheafToSheaf J (Type (max w w'))) _ _
    (cosetPresheaf.isLimitBinaryFanMap β₁ β₂ h₁ h₂ hsurj hmem)).ofIsoLimit
      (BinaryFan.ext (Iso.refl _) (by simp [cosetSheaf.map_def]) (by simp [cosetSheaf.map_def]))

end

end TauCeti.CategoryTheory
