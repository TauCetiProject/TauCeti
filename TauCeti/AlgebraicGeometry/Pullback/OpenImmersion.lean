/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Pullbacks and open immersions

For an open immersion `i : V ⟶ X ×_S U` and a morphism `ψ : U' ⟶ U`, the pullback of `V → U`
along `ψ` is open in `X ×_S U'`, by pasting the two pullback squares.

The two components of `Scheme.stalkMapIsoOfIsPullback` are the stalk maps of the
open immersions, after identifying the source points of the left component.

## Main results

* `AlgebraicGeometry.Scheme.Pullback.exists_isOpenImmersion_pullback_of_isOpenImmersion`: the open
  immersion of `V ×_U U'` into `X ×_S U'`, compatible with both projections.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The target component of the stalk square is the stalk map of the base-changed immersion. -/
@[simp]
lemma Scheme.stalkMapIsoOfIsPullback_hom_right {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsOpenImmersion g] (p : P) :
    (stalkMapIsoOfIsPullback h p (fst p) rfl).hom.right = fst.stalkMap p := by
  simp [stalkMapIsoOfIsPullback]

/-- The source component is the stalk map of the open immersion, preceded by the
identification of the two image points in the base. -/
@[simp]
lemma Scheme.stalkMapIsoOfIsPullback_hom_left {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [IsOpenImmersion g] (p : P) :
    (stalkMapIsoOfIsPullback h p (fst p) rfl).hom.left =
      (TopCat.Presheaf.stalkCongr Z.presheaf
        (.of_eq (congrArg (fun k : P ⟶ Z ↦ k p) h.w))).hom ≫ g.stalkMap (snd p) :=
  rfl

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

end AlgebraicGeometry
