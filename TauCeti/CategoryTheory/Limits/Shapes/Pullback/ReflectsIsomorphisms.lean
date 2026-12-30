/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Descent of pullback squares

Consider two adjacent commutative squares
```
X₁ ⟶ X₂ ⟶ X₃
|     |     |
v     v     v
Y₁ ⟶ Y₂ ⟶ Y₃
```
If the right square is a pullback, then the left square is one if and only if the outer rectangle
is. If the left square and the outer rectangle are pullbacks, the right square need not be one. It
is one when base change along `Y₁ ⟶ Y₂` reflects isomorphisms
(`CategoryTheory.IsPullback.of_left_of_reflectsIsomorphisms`): being a pullback descends along
`Y₁ ⟶ Y₂`. This holds when every base change of `Y₁ ⟶ Y₂` is an effective epimorphism
(`TauCeti.reflectsIsomorphisms_pullback`), and so for every flat surjective morphism of schemes
which is quasi-compact or locally of finite presentation.

## Main results

* `CategoryTheory.IsPullback.of_left_of_reflectsIsomorphisms`: descent of pullback squares.
-/

public section

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- **Descent of pullback squares.** In a commutative rectangle made of two adjacent squares,
suppose that the left square and the outer rectangle are pullbacks, and that base change along the
lower left morphism `h₂₁` reflects isomorphisms. Then the right square is a pullback. -/
theorem CategoryTheory.IsPullback.of_left_of_reflectsIsomorphisms {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {h₁₁ : X₁ ⟶ X₂} {h₁₂ : X₂ ⟶ X₃} {h₂₁ : Y₁ ⟶ Y₂} {h₂₂ : Y₂ ⟶ Y₃} {v₁₁ : X₁ ⟶ Y₁} {v₁₂ : X₂ ⟶ Y₂}
    {v₁₃ : X₃ ⟶ Y₃} [HasPullback v₁₃ h₂₂] [HasPullbacksAlong h₂₁]
    [(Over.pullback h₂₁).ReflectsIsomorphisms]
    (h : IsPullback (h₁₁ ≫ h₁₂) v₁₁ v₁₃ (h₂₁ ≫ h₂₂)) (hl : IsPullback h₁₁ v₁₁ v₁₂ h₂₁)
    (hw : h₁₂ ≫ v₁₃ = v₁₂ ≫ h₂₂) : IsPullback h₁₂ v₁₂ v₁₃ h₂₂ := by
  -- the comparison with the chosen pullback is an isomorphism after base change along `h₂₁`
  let u : Over.mk v₁₂ ⟶ Over.mk (pullback.snd v₁₃ h₂₂) := Over.homMk (pullback.lift h₁₂ v₁₂ hw)
  have h' : IsPullback (pullback.fst (pullback.snd v₁₃ h₂₂) h₂₁ ≫ pullback.fst v₁₃ h₂₂)
      (pullback.snd _ _) v₁₃ (h₂₁ ≫ h₂₂) :=
    (IsPullback.of_hasPullback _ _).paste_horiz (.of_hasPullback _ _)
  have hu : ((Over.pullback h₂₁).map u).left =
      hl.isoPullback.inv ≫ (h.isoIsPullback _ _ h').hom := by
    rw [Iso.eq_inv_comp]
    apply h'.hom_ext <;> simp [u]
  have : IsIso ((Over.forget _).map ((Over.pullback h₂₁).map u)) := by
    rw [Over.forget_map, hu]
    infer_instance
  have : IsIso ((Over.pullback h₂₁).map u) := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso u := isIso_of_reflects_iso u (Over.pullback h₂₁)
  have : IsIso (pullback.lift h₁₂ v₁₂ hw) := by
    simpa only [Over.forget_map, u, Over.homMk_left] using
      (inferInstance : IsIso ((Over.forget _).map u))
  exact .of_iso_pullback ⟨hw⟩ (asIso (pullback.lift h₁₂ v₁₂ hw)) (by simp) (by simp)
