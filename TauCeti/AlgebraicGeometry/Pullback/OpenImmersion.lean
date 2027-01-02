/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open subschemes of fibre products

For opens `U` of `X` and `V` of `Y`, the open subscheme `U ×_S V` of `X ×_S Y` is the intersection
of the inverse images of `U` and `V`. For an open immersion `i : V ⟶ X ×_S U` and a morphism `ψ : U'
⟶ U`, the pullback of `V → U` along `ψ` is open in `X ×_S U'`, by pasting the two pullback squares.

For a cartesian square `X' = X ×_S S'`, the fibre products `U ×_W W'` of affine opens `U` of `X` and
`W'` of `S'` lying over an affine open `W` of `S` form an affine open cover of `X'`.

If the images of a family of morphisms together are dense, so are those of their pullbacks along an
open morphism, such as an open immersion.

## Main results

* `AlgebraicGeometry.Scheme.Pullback.exists_isOpenImmersion_pullback_of_isOpenImmersion`: the open
  immersion of `V ×_U U'` into `X ×_S U'`, compatible with both projections.
* `AlgebraicGeometry.Scheme.Pullback.opensRange_map`: the pullback of two open immersions has image
  the intersection of the inverse images of their ranges.
* `AlgebraicGeometry.Scheme.Pullback.snd_preimage_le_fst_preimage`: the preimage in `X ×_S Y` of an
  open of `Y` over `U ⊆ S` lies over the preimage of `U` in `X`.
* `CategoryTheory.IsPullback.isAffineOpen_preimage_inf_preimage`: in a cartesian square, the open
  of `X'` over affine opens `U` and `W'` lying over an affine open of `S` is affine.
* `CategoryTheory.CommSq.iSup_preimage_inf_preimage_affineOpens_eq_top`: these opens cover `X'`.
* `AlgebraicGeometry.Scheme.Hom.dense_iUnion_range_pullback_snd`: the pullbacks along an open
  morphism of a family of morphisms with jointly dense images have jointly dense images.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Pullback pasting for an open immersion `i : V → pullback f φ`: the pullback of `V → U` along
`ψ : U' → U` is an open immersion `j` into `pullback f (ψ ≫ φ)`, compatible with both
projections. -/
theorem Scheme.Pullback.exists_isOpenImmersion_pullback_of_isOpenImmersion
    {X S U U' V : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S) (i : V ⟶ pullback f φ)
    [IsOpenImmersion i] (ψ : U' ⟶ U) :
    ∃ j : pullback (i ≫ pullback.snd f φ) ψ ⟶ pullback f (ψ ≫ φ), IsOpenImmersion j ∧
      j ≫ pullback.fst f (ψ ≫ φ) =
        pullback.fst (i ≫ pullback.snd f φ) ψ ≫ i ≫ pullback.fst f φ ∧
      j ≫ pullback.snd f (ψ ≫ φ) = pullback.snd (i ≫ pullback.snd f φ) ψ := by
  let g := i ≫ pullback.snd f φ
  let a := pullback.map g ψ (pullback.snd f φ) ψ i (𝟙 U') (𝟙 U)
    (by simp [g]) (by simp)
  have : IsOpenImmersion a := Scheme.pullback_map_isOpenImmersion ..
  refine ⟨a ≫ (pullbackLeftPullbackSndIso f φ ψ).hom, inferInstance, ?_, ?_⟩
  · simp [a, g]
  · simp [a, g]


/-- The pullback of two open immersions has image the intersection of the inverse images
of their ranges under the two projections. -/
theorem Scheme.Pullback.opensRange_map {X Y S U V : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (i : U ⟶ X) (j : V ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    (pullback.map (i ≫ f) (j ≫ g) f g i j (𝟙 S)
      (Category.comp_id _) (Category.comp_id _)).opensRange =
      pullback.fst f g ⁻¹ᵁ i.opensRange ⊓ pullback.snd f g ⁻¹ᵁ j.opensRange := by
  apply TopologicalSpace.Opens.ext
  exact Scheme.Pullback.range_map (i ≫ f) (j ≫ g) f g i j (𝟙 S)
    (Category.comp_id _) (Category.comp_id _)

/-- In `X ×_S Y`, the preimage of an open `V ⊆ g⁻¹ U` of `Y` lies in the preimage of the open
`f⁻¹ U` of `X`. -/
theorem Scheme.Pullback.snd_preimage_le_fst_preimage {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) {U : S.Opens} {V : Y.Opens} (hVU : V ≤ g ⁻¹ᵁ U) :
    pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  exact Scheme.Hom.preimage_mono _ hVU

section AffineCover

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- In a cartesian square `X' = X ×_S S'`, let `U` and `W'` be affine opens of `X` and `S'` lying
over an affine open `W` of `S`. Then the open `g'⁻¹ U ⊓ f'⁻¹ W'` of `X'` is affine: it is the fibre
product `U ×_W W'`. -/
theorem _root_.CategoryTheory.IsPullback.isAffineOpen_preimage_inf_preimage
    (H : IsPullback g' f' f g) {W : S.Opens} (hW : IsAffineOpen W) {U : X.Opens}
    (hU : IsAffineOpen U) {W' : S'.Opens} (hW' : IsAffineOpen W') (hUW : U ≤ f ⁻¹ᵁ W)
    (hW'W : W' ≤ g ⁻¹ᵁ W) : IsAffineOpen (g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W') :=
  have : IsAffine W := hW
  have : IsAffine U := hU
  have : IsAffine W' := hW'
  .of_isIso (Scheme.Hom.isPullback_resLE H hW'W hUW rfl).isoPullback.hom

/-- In a commutative square `g' ≫ f = f' ≫ g` of schemes, the opens `g'⁻¹ U ⊓ f'⁻¹ W'` cover `X'`,
where `U` and `W'` run over the affine opens of `X` and `S'` that lie over a common affine open `W`
of `S`. If the square is cartesian, these opens are affine
(`CategoryTheory.IsPullback.isAffineOpen_preimage_inf_preimage`). -/
theorem _root_.CategoryTheory.CommSq.iSup_preimage_inf_preimage_affineOpens_eq_top
    (sq : CommSq g' f' f g) :
    ⨆ i : {i : S.affineOpens × X.affineOpens × S'.affineOpens //
      i.2.1.val ≤ f ⁻¹ᵁ i.1.val ∧ i.2.2.val ≤ g ⁻¹ᵁ i.1.val},
      g' ⁻¹ᵁ i.val.2.1.val ⊓ f' ⁻¹ᵁ i.val.2.2.val = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨W, hW, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f (g' x)))
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ W) hxW
  have hxW' : f' x ∈ g ⁻¹ᵁ W := by
    rwa [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
  obtain ⟨W', hW', hxW', hW'W⟩ := exists_isAffineOpen_mem_and_subset hxW'
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨⟨⟨W, hW⟩, ⟨U, hU⟩, ⟨W', hW'⟩⟩, hUW, hW'W⟩, hxU, hxW'⟩

end AffineCover

/-- The pullbacks along an open morphism `o : U ⟶ X`, for example an open immersion, of a family of
morphisms to `X` whose images together are dense in `X` have images that together are dense in
`U`. -/
theorem Scheme.Hom.dense_iUnion_range_pullback_snd {X U : Scheme.{u}} (o : U ⟶ X)
    (ho : IsOpenMap o) {J : Type*} {T : J → Scheme.{u}} (y : ∀ j, T j ⟶ X)
    (hy : Dense (⋃ j, Set.range (y j))) :
    Dense (⋃ j, Set.range (pullback.snd (y j) o)) := by
  simpa only [Scheme.Pullback.range_snd, Set.preimage_iUnion] using
    hy.preimage ho

end AlgebraicGeometry
