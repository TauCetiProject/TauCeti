/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# The intersection and the union of the two slices of a product of schemes

Let `P = X ×_S B` be a product of schemes over `S`, and let `x₀` and `b₀` be sections of `X` and of
`B` over `S`. The slices `X × {b₀}` and `{x₀} × B` are the images of sections `sX : X ⟶ P` and
`sB : B ⟶ P` of the projections. Suppose that `sX` and `sB` are closed immersions, for instance
because `X` and `B` are separated over `S`. Then the slices are the closed subschemes of the ideal
sheaves `ker sX` and `ker sB`, their intersection is that of `ker sX ⊔ ker sB`, and their union that
of `ker sX ⊓ ker sB`.

## Main results

* `CategoryTheory.IsPullback.ker_sup_ker_le_ker_comp`: the base point `(x₀, b₀)` lies on
  `V(ker sX ⊔ ker sB)`, whether or not the slices are closed immersions.
* `CategoryTheory.IsPullback.isIso_ker_sup_ker_subschemeι_comp`: if the slices are closed
  immersions, then they meet exactly in the base point.
* `CategoryTheory.IsPullback.flat_ker_inf_ker_subschemeι_comp`: if the slices are closed immersions
  and `X` and `B` are flat over `S`, then the union of the two slices is flat over `S`.
* `CategoryTheory.IsPullback.exists_apply_eq_and_mem_support_of_le_ker`: a closed subscheme that
  contains a section, such as the union of the two slices, meets every fibre of a base change.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

variable {S X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S}

/-- The base point `(x₀, b₀)` of a product of schemes over `S` lies on the closed subscheme
`V(ker sX ⊔ ker sB)`, which is the intersection of the two slices `X × {b₀}` and `{x₀} × B` if they
are closed immersions. -/
theorem ker_sup_ker_le_ker_comp (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B)
    {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) :
    sX.ker ⊔ sB.ker ≤ (x₀ ≫ sX).ker :=
  sup_le (Scheme.Hom.le_ker_comp _ _)
    (H.comp_slice_eq_comp_slice hsX hsXb hsB hsBx hx₀ ▸ Scheme.Hom.le_ker_comp _ _)

/-- **The two slices of a product meet exactly in the base point.** For `P = X ×_S B` with sections
`x₀` of `X` and `b₀` of `B`, if the slices `X × {b₀}` and `{x₀} × B` are closed immersions, then
their intersection `V(ker sX ⊔ ker sB)` maps isomorphically to `S`. -/
theorem isIso_ker_sup_ker_subschemeι_comp (H : IsPullback pX π f b) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    [IsClosedImmersion sX] [IsClosedImmersion sB] :
    IsIso ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := by
  have := epi_of_epi_fac hx₀
  have hb₀ := H.toCommSq.section_comp_eq_id_of_slice hsX hsXb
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
      (hker.trans_le (H.ker_sup_ker_le_ker_comp hsX hsXb hsB hsBx hx₀)), by
      rw [IsClosedImmersion.lift_fac_assoc, Category.assoc, reassoc_of% hsX, hx₀]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- **The union of the two slices of a product is flat.** Let `P = X ×_S B` with sections `x₀` of
`X` and `b₀` of `B`, and suppose that the slices `X × {b₀}` and `{x₀} × B` are closed immersions. If
`X` and `B` are flat over `S`, then so is the union `V(ker sX ⊓ ker sB)` of the slices, because the
slices meet in a copy of `S`. -/
theorem flat_ker_inf_ker_subschemeι_comp (H : IsPullback pX π f b) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P}
    (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _)
    [IsClosedImmersion sX] [IsClosedImmersion sB] [Flat f] [Flat b] :
    Flat ((sX.ker ⊓ sB.ker).subschemeι ≫ pX ≫ f) := by
  have := H.isIso_ker_sup_ker_subschemeι_comp hsX hsXb hsB hsBx hx₀
  have : Flat (sX ≫ pX ≫ f) := by rwa [reassoc_of% hsX]
  have : Flat (sB ≫ pX ≫ f) := by rwa [H.w, reassoc_of% hsB]
  infer_instance

/-- **A closed subscheme containing a section meets every fibre.** Let `σ` be a section of
`p : P ⟶ S` that lies on the closed subscheme `V(I)` of `P`, and let `Z = P ×_S T` be the base
change of `P` along any morphism `T ⟶ S`. Over every point of `T` there is a point of `Z` whose
image in `P` lies on `V(I)`. -/
theorem exists_apply_eq_and_mem_support_of_le_ker {p : P ⟶ S} {T Z : Scheme.{u}} {t : T ⟶ S}
    {g : Z ⟶ P} {z : Z ⟶ T} (H : IsPullback g z p t) {σ : S ⟶ P} (hσ : σ ≫ p = 𝟙 S)
    {I : P.IdealSheafData} (hI : I ≤ σ.ker) (w : T) : ∃ y, z y = w ∧ g y ∈ I.support := by
  let e : T ⟶ Z := H.lift (t ≫ σ) (𝟙 T) (by rw [Category.assoc, hσ, Category.comp_id,
    Category.id_comp])
  refine ⟨e w, by simp [e, ← Scheme.Hom.comp_apply], ?_⟩
  rw [← Scheme.Hom.comp_apply, H.lift_fst]
  exact Scheme.IdealSheafData.support_antitone (hI.trans (Scheme.Hom.le_ker_comp _ _))
    (Scheme.Hom.range_subset_ker_support _ ⟨w, rfl⟩)

end CategoryTheory.IsPullback
