/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Actions of group objects in a slice category are base changes of the group

Let a group object `G` over `S` act on `X` over `S`, and let `b : B ⟶ G` be a point of `G` with
values in `B`. The morphism `(t, x) ↦ b(t) x` from `B × X` to `X` is the base change of `B ⟶ S`
along `X ⟶ S`: the automorphism `(t, x) ↦ (t, b(t) x)` of `B × X` identifies it with the
projection, whose square is `CategoryTheory.Over.isPullback_snd_left_fst_left`.

## Main results

* `CategoryTheory.Over.isPullback_whiskerRight_smul_left`: the cartesian square of the action
  through a point `b : B ⟶ G`.
* `CategoryTheory.Over.isPullback_smul_left`: the cartesian square of the action `G × X ⟶ X`.
* `CategoryTheory.Over.isPullback_associator_snd_smul_left`: the cartesian square of
  `(t, g, x) ↦ g x` from `B × G × X` to `X`.

For the cocycle condition of a linearisation, take `b` to be multiplication in the first result
and `B = G` in the third. The remaining square is the projection square
`CategoryTheory.Over.isPullback_whiskerRight_snd_left` for multiplication.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C}

/-- Let `b` be a `B`-valued point of `G`. The morphism `(t, x) ↦ b(t) x` from `B × X` to `X` is
the base change of `B ⟶ S` along `X ⟶ S`. -/
theorem isPullback_whiskerRight_smul_left {G B : Over S} [GrpObj G] (b : B ⟶ G) (X : Over S)
    [ModObj G X] :
    IsPullback ((b ▷ X).left ≫ γ[G,X].left) (fst B X).left X.hom B.hom := by
  rw [← Over.comp_left]
  have hact : (b ▷ X) ≫ γ[G,X] = (fst B X ≫ b) • snd B X := by
    rw [TauCeti.comp_smul_eq_fst_smul_snd, whiskerRight_fst, whiskerRight_snd]
  -- The shear `(t, x) ↦ (t, b(t) x)`, with inverse `(t, x) ↦ (t, b(t)⁻¹ x)`.
  let σ : B ⊗ X ≅ B ⊗ X :=
    { hom := lift (fst B X) ((fst B X ≫ b) • snd B X)
      inv := lift (fst B X) ((fst B X ≫ b)⁻¹ • snd B X)
      hom_inv_id := by ext1 <;> simp [ModObj.comp_smul, GrpObj.comp_inv]
      inv_hom_id := by ext1 <;> simp [ModObj.comp_smul] }
  refine (isPullback_snd_left_fst_left B X).of_iso' ((Over.forget S).mapIso σ) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [σ, hact]
  · simp [σ]

/-- The action `G × X ⟶ X` is the base change of `G ⟶ S` along `X ⟶ S`. -/
theorem isPullback_smul_left (G X : Over S) [GrpObj G] [ModObj G X] :
    IsPullback γ[G,X].left (fst G X).left X.hom G.hom := by
  simpa only [id_whiskerRight, Over.id_left, Category.id_comp] using
    isPullback_whiskerRight_smul_left (𝟙 G) X

/-- Let a group object `G` act on `X`. The morphism `(t, g, x) ↦ g x` from `B × G × X` to `X` is the
base change of `B × G ⟶ S` along `X ⟶ S`. -/
theorem isPullback_associator_snd_smul_left (B G X : Over S) [GrpObj G] [ModObj G X] :
    IsPullback (((α_ B G X).hom ≫ snd B (G ⊗ X)).left ≫ γ[G,X].left) (fst (B ⊗ G) X).left X.hom
      (B ⊗ G).hom := by
  have h : (α_ B G X).hom ≫ snd B (G ⊗ X) = snd B G ▷ X := by ext1 <;> simp
  rw [h]
  exact isPullback_whiskerRight_smul_left (snd B G) X

end CategoryTheory.Over
