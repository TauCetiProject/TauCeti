/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Comparison isomorphism for iterated pullbacks along a commuting square

Given a morphism `f : Y ⟶ S` and a commuting square `b ≫ a = d ≫ c` of base changes
`U ⟶ T₁ ⟶ S` and `U ⟶ T₂ ⟶ S` in a category with pullbacks, iterated pullback pasting yields a
canonical isomorphism `pullback (pullback.snd f a) b ≅ pullback (pullback.snd f c) d` over `U`.
We record its projection compatibilities, symmetry, and equivariance with respect to compatible
endomorphisms `σ : U ⟶ U` over `T₁` and `τ : T₂ ⟶ T₂` over `S` satisfying `σ ≫ d = d ≫ τ`.

## Main definitions

* `CategoryTheory.Limits.iteratedPullbackComparisonIso`: for `b ≫ a = d ≫ c`, the canonical
  isomorphism `pullback (pullback.snd f a) b ≅ pullback (pullback.snd f c) d`.

## Main results

* `CategoryTheory.Limits.iteratedPullbackComparisonIso_hom_snd`,
  `CategoryTheory.Limits.iteratedPullbackComparisonIso_hom_fst_fst`,
  `CategoryTheory.Limits.iteratedPullbackComparisonIso_inv_snd`,
  `CategoryTheory.Limits.iteratedPullbackComparisonIso_inv_fst_fst`: projection compatibilities
  with the base `U` and source `Y`.
* `CategoryTheory.Limits.iteratedPullbackComparisonIso_symm`: symmetry of the comparison
  isomorphism.
* `CategoryTheory.Limits.iteratedPullbackComparisonIso_hom_naturality`: equivariance with respect
  to compatible endomorphisms `σ : U ⟶ U` and `τ : T₂ ⟶ T₂`.
-/

public section

open CategoryTheory

universe u v

namespace CategoryTheory.Limits

variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]

/-- For a morphism `f : Y ⟶ S` and a commuting square `b ≫ a = d ≫ c` of base changes
`U ⟶ T₁ ⟶ S` and `U ⟶ T₂ ⟶ S`, the canonical isomorphism between the two iterated pullbacks
`(Y ×_S T₁) ×_{T₁} U` and `(Y ×_S T₂) ×_{T₂} U`. -/
noncomputable def iteratedPullbackComparisonIso {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    pullback (pullback.snd f a) b ≅ pullback (pullback.snd f c) d :=
  pullbackLeftPullbackSndIso f a b ≪≫
    pullback.congrHom rfl h ≪≫
    (pullbackLeftPullbackSndIso f c d).symm

@[reassoc (attr := simp)]
theorem iteratedPullbackComparisonIso_hom_snd {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    (iteratedPullbackComparisonIso f a b c d h).hom ≫ pullback.snd (pullback.snd f c) d =
      pullback.snd (pullback.snd f a) b := by
  simp [iteratedPullbackComparisonIso]

@[reassoc (attr := simp)]
theorem iteratedPullbackComparisonIso_hom_fst_fst {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    (iteratedPullbackComparisonIso f a b c d h).hom ≫
      pullback.fst (pullback.snd f c) d ≫ pullback.fst f c =
      pullback.fst (pullback.snd f a) b ≫ pullback.fst f a := by
  simp [iteratedPullbackComparisonIso]

@[reassoc (attr := simp)]
theorem iteratedPullbackComparisonIso_inv_snd {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    (iteratedPullbackComparisonIso f a b c d h).inv ≫ pullback.snd (pullback.snd f a) b =
      pullback.snd (pullback.snd f c) d := by
  simp [iteratedPullbackComparisonIso]

@[reassoc (attr := simp)]
theorem iteratedPullbackComparisonIso_inv_fst_fst {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    (iteratedPullbackComparisonIso f a b c d h).inv ≫
      pullback.fst (pullback.snd f a) b ≫ pullback.fst f a =
      pullback.fst (pullback.snd f c) d ≫ pullback.fst f c := by
  simp [iteratedPullbackComparisonIso]

/-- Symmetry of `iteratedPullbackComparisonIso`. -/
@[simp]
theorem iteratedPullbackComparisonIso_symm {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c) :
    (iteratedPullbackComparisonIso f a b c d h).symm =
      iteratedPullbackComparisonIso f c d a b h.symm := by
  ext <;> simp [iteratedPullbackComparisonIso]

/-- Equivariance of `iteratedPullbackComparisonIso`: given endomorphisms `σ : U ⟶ U` over `T₁`
and `τ : T₂ ⟶ T₂` over `S` intertwined by `d : U ⟶ T₂` (`σ ≫ d = d ≫ τ`), the comparison
isomorphism intertwines the induced base-change endomorphisms on `(Y ×_S T₁) ×_{T₁} U` and
`(Y ×_S T₂) ×_{T₂} U`. -/
theorem iteratedPullbackComparisonIso_hom_naturality {Y S T₁ T₂ U : 𝒞}
    (f : Y ⟶ S) (a : T₁ ⟶ S) (b : U ⟶ T₁) (c : T₂ ⟶ S) (d : U ⟶ T₂)
    (h : b ≫ a = d ≫ c)
    (σ : U ⟶ U) (τ : T₂ ⟶ T₂)
    (hσb : σ ≫ b = b) (hτc : τ ≫ c = c) (hσd : σ ≫ d = d ≫ τ) :
    pullback.map (pullback.snd f a) b (pullback.snd f a) b (𝟙 _) σ (𝟙 _)
        (by simp) (by simp [hσb]) ≫
      (iteratedPullbackComparisonIso f a b c d h).hom =
    (iteratedPullbackComparisonIso f a b c d h).hom ≫
      pullback.map (pullback.snd f c) d (pullback.snd f c) d
        (pullback.map f c f c (𝟙 Y) τ (𝟙 S) (by simp) (by simp [hτc])) σ τ
        (by simp) (by simp [hσd]) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst,
        iteratedPullbackComparisonIso_hom_fst_fst, Category.comp_id,
        pullback.lift_fst_assoc]
    · simp only [Category.assoc, pullback.condition,
        iteratedPullbackComparisonIso_hom_snd_assoc, pullback.lift_snd_assoc, hσd]
  · simp only [Category.assoc, pullback.lift_snd, iteratedPullbackComparisonIso_hom_snd,
      iteratedPullbackComparisonIso_hom_snd_assoc]

end CategoryTheory.Limits
