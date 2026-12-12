/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Properties of relatively glued schemes

Let `d` be a relative gluing datum (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`) over a
locally directed open cover `𝒰` of a scheme `S`: schemes `Xᵢ` over the members `Uᵢ` of `𝒰`, with
transition maps exhibiting `Xᵢ` as the part of `Xⱼ` over `Uᵢ`. The glued scheme `X` lies over `S`,
and its part over `Uᵢ` is `Xᵢ`
(`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.isPullback_natTrans_ι_toBase`). Hence the
structure morphism `X ⟶ S` has every property local on the target which all the
morphisms `Xᵢ ⟶ Uᵢ` have (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.toBase_mem`).

## References

* [The Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH), relative gluing.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Cover.RelativeGluingData

variable {S : Scheme.{u}} {𝒰 : S.OpenCover} [Category 𝒰.I₀] [𝒰.LocallyDirected]
  [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] (d : 𝒰.RelativeGluingData)

/-- The glued scheme has every property local on the target which the structure morphisms of the
glued schemes have. -/
theorem toBase_mem (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, P (d.natTrans.app i)) : P d.toBase := by
  refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover 𝒰 fun i ↦ ?_
  -- The part of the glued scheme over `𝒰.X i` is the `i`-th glued scheme.
  have H := (d.isPullback_natTrans_ι_toBase i).flip
  refine (P.arrow_mk_iso_iff (Arrow.isoMk H.isoPullback (Iso.refl _) ?_)).mp (h i)
  rw [Iso.refl_hom, Category.comp_id]
  exact H.isoPullback_hom_snd

end AlgebraicGeometry.Scheme.Cover.RelativeGluingData
