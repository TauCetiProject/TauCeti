/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# The intersection of the two slices of a product of schemes

Let `P = X ×_S B` be a product of schemes over `S`, and let `x₀` and `b₀` be sections of `X` and of
`B` over `S`. The slices `X × {b₀}` and `{x₀} × B` are the images of sections `sX : X ⟶ P` and
`sB : B ⟶ P` of the projections. Their intersection is the closed subscheme of the ideal sheaf
`ker sX ⊔ ker sB`.

## Main results

* `CategoryTheory.IsPullback.ker_sup_ker_le_ker_comp`: the base point `(x₀, b₀)` lies on the
  intersection of the two slices.
* `CategoryTheory.IsPullback.isIso_ker_sup_ker_subschemeι_comp`: if the slices are closed
  immersions, then they meet exactly in the base point.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

variable {S X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S}

/-- The base point `(x₀, b₀)` of a product of schemes over `S` lies on the intersection
`V(ker sX ⊔ ker sB)` of the two slices `X × {b₀}` and `{x₀} × B`. -/
theorem ker_sup_ker_le_ker_comp (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _) :
    sX.ker ⊔ sB.ker ≤ (x₀ ≫ sX).ker :=
  sup_le (Scheme.Hom.le_ker_comp _ _)
    (H.comp_slice_eq_comp_slice hsX hsXb hsB hsBx hx₀ hb₀ ▸ Scheme.Hom.le_ker_comp _ _)

/-- **The two slices of a product meet exactly in the base point.** For `P = X ×_S B` with sections
`x₀` of `X` and `b₀` of `B`, the intersection `V(ker sX ⊔ ker sB)` of the slices `X × {b₀}` and
`{x₀} × B` maps isomorphically to `S`. -/
theorem isIso_ker_sup_ker_subschemeι_comp (H : IsPullback pX π f b) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    (hb₀ : b₀ ≫ b = 𝟙 _) [IsClosedImmersion sX] [IsClosedImmersion sB] :
    IsIso ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := by
  have hker := (sX.ker ⊔ sB.ker).ker_subschemeι
  -- The intersection is contained in each of the slices.
  have huX := IsClosedImmersion.lift_fac sX _ (le_sup_left.trans hker.ge)
  have huB := IsClosedImmersion.lift_fac sB _ (le_sup_right.trans hker.ge)
  have h₁ : (sX.ker ⊔ sB.ker).subschemeι ≫ pX =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ x₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ pX =
        (IsClosedImmersion.lift sB _ (le_sup_right.trans hker.ge) ≫ b) ≫ x₀ := by
      rw [Category.assoc, ← hsBx, reassoc_of% huB]
    rw [reassoc_of% this, this, hx₀, Category.comp_id]
  have h₂ : (sX.ker ⊔ sB.ker).subschemeι ≫ π =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ b₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ π =
        (IsClosedImmersion.lift sX _ (le_sup_left.trans hker.ge) ≫ f) ≫ b₀ := by
      rw [Category.assoc, ← hsXb, reassoc_of% huX]
    rw [H.w, reassoc_of% this, this, hb₀, Category.comp_id]
  have : Mono ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := ⟨fun g h hgh ↦ by
    rw [← cancel_mono (sX.ker ⊔ sB.ker).subschemeι]
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, hgh, Category.assoc]
    · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, hgh, Category.assoc]⟩
  have : IsSplitEpi ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) :=
    ⟨⟨IsClosedImmersion.lift _ (x₀ ≫ sX)
      (hker.trans_le (H.ker_sup_ker_le_ker_comp hsX hsXb hsB hsBx hx₀ hb₀)), by
      rw [IsClosedImmersion.lift_fac_assoc, Category.assoc, reassoc_of% hsX, hx₀]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end CategoryTheory.IsPullback
