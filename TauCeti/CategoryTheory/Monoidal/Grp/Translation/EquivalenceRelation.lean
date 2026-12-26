/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# The translation relation

Let `i : H ⟶ G` be a morphism into a monoid object of a cartesian monoidal category. Right
translation along `i` is the morphism `G ⊗ H ⟶ G`, `(x, c) ↦ x · i c`
(`TauCeti.rightTranslationAlong`). Together with the first projection it relates `a` to `b` when
`b = a · i c` for some `c` (`TauCeti.ofPairHom_rightTranslationAlong_iff`).

If `G` is a group object and `i` a monomorphism, the two morphisms are jointly monic
(`TauCeti.jointlyMono₂_rightTranslationAlong`). If moreover `H` is a group object and `i` a
homomorphism, they form an internal equivalence relation
(`TauCeti.isEquivalenceRelation_rightTranslationAlong`); the fibre product it needs is
`(G ⊗ H) ⊗ H`, the pullback of the first projection `G ⊗ H ⟶ G` along translation.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {H G : C}

section Translation

variable [MonObj G] (i : H ⟶ G)

variable {i} in
/-- The translation relation of `i` relates `a` to `b` exactly when `b = a * i c` for a point `c`
of `H`. -/
theorem ofPairHom_rightTranslationAlong_iff {T : C} {a b : T ⟶ G} :
    CategoryTheory.Rel.ofPairHom (fst G H) (rightTranslationAlong i) T a b ↔
      ∃ c : T ⟶ H, a * (c ≫ i) = b := by
  rw [CategoryTheory.Rel.ofPairHom_iff]
  constructor
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨r ≫ snd G H, by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨lift a c, lift_fst _ _, lift_comp_rightTranslationAlong i a c⟩

end Translation

/-- The first projection and right translation along a monomorphism into a group object are jointly
monic. -/
theorem jointlyMono₂_rightTranslationAlong [GrpObj G] (i : H ⟶ G) [Mono i] :
    JointlyMono₂ (fst G H) (rightTranslationAlong i) := by
  refine ⟨fun _ f g h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _ h₁ ?_⟩
  simpa only [comp_rightTranslationAlong, h₁, mul_right_inj, ← Category.assoc,
    cancel_mono] using h₂

section EquivalenceRelation

variable [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] [Mono i]

/-- Translation along a monomorphism of group objects `i : H ⟶ G` and the first projection form
an internal equivalence relation on `G`. -/
theorem isEquivalenceRelation_rightTranslationAlong :
    IsEquivalenceRelation (fst G H) (rightTranslationAlong i) := by
  have : HasPullback (rightTranslationAlong i) (fst G H) :=
    (isPullback_fst_whiskerRight (rightTranslationAlong i) H).hasPullback
  refine CategoryTheory.isEquivalenceRelation_iff.mpr ⟨jointlyMono₂_rightTranslationAlong i,
    fun T ↦ ⟨fun a ↦ ofPairHom_rightTranslationAlong_iff.2 ⟨1, by simp⟩, fun hab ↦ ?_,
      fun hab hbd ↦ ?_⟩⟩
  · obtain ⟨c, rfl⟩ := ofPairHom_rightTranslationAlong_iff.1 hab
    exact ofPairHom_rightTranslationAlong_iff.2 ⟨c⁻¹, by simp [GrpObj.inv_comp]⟩
  · obtain ⟨c, rfl⟩ := ofPairHom_rightTranslationAlong_iff.1 hab
    obtain ⟨c', rfl⟩ := ofPairHom_rightTranslationAlong_iff.1 hbd
    exact ofPairHom_rightTranslationAlong_iff.2
      ⟨c * c', by simp [MonObj.mul_comp, _root_.mul_assoc]⟩

end EquivalenceRelation

end TauCeti
