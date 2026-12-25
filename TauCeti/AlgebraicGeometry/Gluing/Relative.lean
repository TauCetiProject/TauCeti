/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.RelativeGluing
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Properties of relatively glued schemes

Let `d` be a relative gluing datum (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`) over a
locally directed open cover `𝒰` of a scheme `S`: schemes `Xᵢ` over the members `Uᵢ` of `𝒰`, with
transition maps exhibiting `Xᵢ` as the part of `Xⱼ` over `Uᵢ`. The glued scheme `X` lies over `S`,
and its part over `Uᵢ` is `Xᵢ`
(`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.isPullback_natTrans_ι_toBase`). Hence the
structure morphism `X ⟶ S` has every property local on the target which all the
morphisms `Xᵢ ⟶ Uᵢ` have (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.toBase_mem`).

For a gluing over the directed affine cover of `Y`, the charts over a family of affine opens
covering `Y` suffice to test equality of morphisms out of the glued scheme
(`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.hom_ext_of_isOpenCover`). For a morphism
`f : Y ⟶ X`, this applies to the affine opens of `Y` mapping into affine opens of `X`
(`AlgebraicGeometry.Scheme.Cover.RelativeGluingData.hom_ext_of_affinePairs`).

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

/-- Two maps out of a scheme glued relatively over the affine opens of `Y` are equal if they agree
on the charts over a family of affine opens covering `Y`. -/
theorem hom_ext_of_isOpenCover {Y : Scheme.{u}} (d : Y.directedAffineCover.RelativeGluingData)
    {I : Type*} {V : I → Y.affineOpens} (hV : TopologicalSpace.IsOpenCover fun i ↦ (V i).val)
    {Z : Scheme.{u}} {a b : d.glued ⟶ Z}
    (h : ∀ i, colimit.ι d.functor (V i) ≫ a = colimit.ι d.functor (V i) ≫ b) : a = b := by
  let 𝒰 := Y.openCoverOfIsOpenCover _ hV
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ d.toBase) a b fun i ↦ ?_
  -- The given cover and the directed affine cover both use the inclusion of this open.
  have H := (d.isPullback_natTrans_ι_toBase (V i)).flip
  have K := 𝒰.isPullback_pullbackHom d.toBase i
  dsimp only [𝒰, Scheme.openCoverOfIsOpenCover_f] at K
  rw [Scheme.directedAffineCover_f Y (V i)] at H
  exact (H.isoIsPullback_inv_fst_assoc _ _ K a).symm.trans <|
    (congrArg ((H.isoIsPullback _ _ K).inv ≫ ·) (h i)).trans
      (H.isoIsPullback_inv_fst_assoc _ _ K b)

/-- Test equality of maps out of a relatively glued scheme over `Y` on charts whose
base opens map into affine opens of `X`. These base opens form a basis of `Y`. -/
theorem hom_ext_of_affinePairs {X Y : Scheme.{u}} (d : Y.directedAffineCover.RelativeGluingData)
    (f : Y ⟶ X) {Z : Scheme.{u}} {a b : d.glued ⟶ Z}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      colimit.ι d.functor V ≫ a = colimit.ι d.functor V ≫ b) : a = b :=
  d.hom_ext_of_isOpenCover
    (.mk <| (iSup_range' (fun U ↦ U) _).symm.trans
      f.isBasis_range_affineOpens_le_preimage.isOpenCover.iSup_eq_top)
    fun p ↦ h _ _ p.property

end AlgebraicGeometry.Scheme.Cover.RelativeGluingData
