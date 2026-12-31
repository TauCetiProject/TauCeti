/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Open subschemes of fibre products

For opens `U` of `X` and `V` of `Y`, the open subscheme `U ×_S V` of `X ×_S Y` is the intersection
of the inverse images of `U` and `V`. For an open immersion `i : V ⟶ X ×_S U` and a morphism `ψ : U'
⟶ U`, the pullback of `V → U` along `ψ` is open in `X ×_S U'`, by pasting the two pullback squares.

For a cartesian square `X' = X ×_S S'`, the fibre products `U ×_W W'` of affine opens `U` of `X` and
`W'` of `S'` lying over an affine open `W` of `S` form an affine open cover of `X'`.

If the images of a family of morphisms together are dense, so are those of their pullbacks along an
open morphism, such as an open immersion.

The forgetful functor from schemes to locally ringed spaces preserves pullbacks. The proof
uses affine-cover reductions following Mathlib.AlgebraicGeometry.Pullbacks and
`Scheme.Pullback.hasPullback_of_cover`.

## Main results

* `CategoryTheory.IsPullback.toLRSHom`: the forgetful functor preserves pullback squares.

* `AlgebraicGeometry.Scheme.Pullback.exists_isOpenImmersion_pullback_of_isOpenImmersion`: the open
  immersion of `V ×_U U'` into `X ×_S U'`, compatible with both projections.
* `AlgebraicGeometry.Scheme.Pullback.opensRange_map`: the pullback of two open immersions has image
  the intersection of the inverse images of their ranges.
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

namespace AlgebraicGeometry.Scheme.Pullback

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

private theorem isPullback_toLRSHom_of_openCover
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (𝒰 : X.OpenCover) (hw : a ≫ f = b ≫ g)
    (hloc : ∀ i, IsPullback (pullback.snd a (𝒰.f i)).toLRSHom
      (pullback.fst a (𝒰.f i) ≫ b).toLRSHom (𝒰.f i ≫ f).toLRSHom g.toLRSHom) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  let U (i : 𝒰.I₀) : TopologicalSpace.Opens (X.toLocallyRingedSpace) := (𝒰.f i).opensRange
  have hU : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  let D (i : 𝒰.I₀) := (𝒰.X i).toLocallyRingedSpace
  let j (i : 𝒰.I₀) := (𝒰.f i).toLRSHom
  have hj (i : 𝒰.I₀) : Set.range (j i).base = (U i : Set (X.toLocallyRingedSpace)) :=
    (Scheme.Hom.coe_opensRange (𝒰.f i)).symm
  let P (i : 𝒰.I₀) := (pullback a (𝒰.f i)).toLocallyRingedSpace
  let k (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i)).toLRSHom
  let c (i : 𝒰.I₀) := (pullback.snd a (𝒰.f i)).toLRSHom
  let d (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i) ≫ b).toLRSHom
  have hc (i : 𝒰.I₀) : IsPullback (k i) (c i) a.toLRSHom (j i) :=
    (IsPullback.of_hasPullback _ _).map Scheme.forgetToLocallyRingedSpace
  have hd (i : 𝒰.I₀) : IsPullback (c i) (d i) (j i ≫ f.toLRSHom) g.toLRSHom := by
    simpa only [c, d, j, ← Scheme.Hom.comp_toLRSHom] using hloc i
  have hk (i : 𝒰.I₀) : k i ≫ b.toLRSHom = d i := (Scheme.Hom.comp_toLRSHom _ _).symm
  have hw' : a.toLRSHom ≫ f.toLRSHom = b.toLRSHom ≫ g.toLRSHom := by
    simpa only [← Scheme.Hom.comp_toLRSHom] using congrArg Scheme.Hom.toLRSHom hw
  exact LocallyRingedSpace.isPullback_of_openCover U hU a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom
    D j hj P k c d hc hd hk hw'


open Opposite
private theorem isPullback_toLRSHom_of_isAffine
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Y] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  have : IsAffine W := .of_isPullback h
  have : Spec.toLocallyRingedSpace.IsRightAdjoint :=
    ΓSpec.locallyRingedSpaceAdjunction.isRightAdjoint
  have hp := isPushout_appTop_of_isPullback h
  have hl := Spec.toLocallyRingedSpace.map_isPullback hp.op.flip
  let E := Scheme.forgetToLocallyRingedSpace
  refine hl.of_iso'
    (E.mapIso W.isoSpec) (E.mapIso X.isoSpec) (E.mapIso Y.isoSpec) (E.mapIso Z.isoSpec)
    ?_ ?_ ?_ ?_
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality a)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality b)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality f)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality g)


private theorem isPullback_restrict
    {W X Y Z X' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : X' ⟶ X) :
    IsPullback (pullback.snd a j) (pullback.fst a j ≫ b) (j ≫ f) g :=
  ((IsPullback.of_hasPullback a j).paste_horiz h.flip).flip

private theorem isPullback_toLRSHom_of_affine_left
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply IsPullback.flip
  apply isPullback_toLRSHom_of_openCover Y.affineCover h.flip.w
  intro i
  have : IsAffine (Y.affineCover.X i) := Y.isAffine_affineCover i
  exact isPullback_toLRSHom_of_isAffine (isPullback_restrict h.flip (Y.affineCover.f i))

private theorem isPullback_toLRSHom_of_affine_base
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover X.affineCover h.w
  intro i
  have : IsAffine (X.affineCover.X i) := X.isAffine_affineCover i
  exact isPullback_toLRSHom_of_affine_left (isPullback_restrict h (X.affineCover.f i))



private theorem isPullback_toLRSHom_of_affine_open
    {W X Y Z Z' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : Z' ⟶ Z) [IsOpenImmersion j] [IsAffine Z'] :
    IsPullback (pullback.snd a (pullback.fst f j)).toLRSHom
      (pullback.fst a (pullback.fst f j) ≫ b).toLRSHom
      (pullback.fst f j ≫ f).toLRSHom g.toLRSHom := by
  let x := pullback.fst f j
  let xz := pullback.snd f j
  let c := pullback.snd a x
  let d := pullback.fst a x ≫ b
  have hi := (IsPullback.of_hasPullback a x).lift_of_comp_eq h.flip
    (.of_hasPullback g j) (pullback.condition (f := f) (g := j)).symm
  have ha := isPullback_toLRSHom_of_affine_base hi.flip
  have hb : IsPullback (pullback.fst g j).toLRSHom (pullback.snd g j).toLRSHom
      g.toLRSHom j.toLRSHom :=
    (IsPullback.of_hasPullback g j).map Scheme.forgetToLocallyRingedSpace
  have hp := (ha.flip.paste_horiz hb).flip
  simpa only [← Scheme.Hom.comp_toLRSHom, IsPullback.lift_fst, pullback.condition,
    x, xz, c, d] using hp

/-- The forgetful functor from schemes to locally ringed spaces preserves pullback squares.
The proof follows the affine-cover reduction in Mathlib.AlgebraicGeometry.Pullbacks,
including `Scheme.Pullback.hasPullback_of_cover`. -/
theorem _root_.CategoryTheory.IsPullback.toLRSHom
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover (Z.affineCover.pullback₁ f) h.w
  intro i
  have : IsAffine (Z.affineCover.X i) := Z.isAffine_affineCover i
  have : IsOpenImmersion (Z.affineCover.f i) := Z.affineCover.map_prop i
  exact isPullback_toLRSHom_of_affine_open h (Z.affineCover.f i)

end AlgebraicGeometry.Scheme.Pullback
