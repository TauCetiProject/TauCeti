/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Factoring through immersions after a schematic cover

A morphism factors through an immersion if it does so after precomposition with a
surjective, scheme-theoretically dominant morphism. Surjectivity detects containment in
the open part of the immersion; schematic dominance detects the equations of its closed
part. No flatness or reducedness is required.

This allows equivariant morphisms to restrict to locally closed scheme-theoretic images,
including images with nonreduced scheme structure.

The file also records that immersions are stable under composition with open immersions
on either side (`AlgebraicGeometry.IsImmersion.respectsLeft_isOpenImmersion`,
`AlgebraicGeometry.IsImmersion.respectsRight_isOpenImmersion`). The second one is the
hypothesis of Mathlib's `AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup`, which
checks that a morphism is an immersion over opens covering its range.

The construction uses Mathlib's `Scheme.Hom.liftCoborder`, `IsOpenImmersion.lift`,
`IsClosedImmersion.lift`, and the ideal-sheaf formula `Scheme.Hom.ker_comp`, through
`Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant`.

For a quasi-compact immersion `i`, the ideal sheaf of the closed immersion `i.liftCoborder` into
the open `i.coborderRange` is the restriction of the ideal sheaf `ker i`
(`Scheme.Hom.ker_liftCoborder`). The underlying set of `i.coborderRange` is `coborder (Set.range i)`
(`Scheme.Hom.coe_coborderRange`). For a closed immersion, this open is all of `Y`
(`Scheme.Hom.coborderRange_eq_top`). A pullback square of closed immersions therefore gives a
pullback square of the closed immersions `liftCoborder` (`Scheme.Hom.isPullback_liftCoborder`),
along the induced morphism of opens `Scheme.Hom.coborderRangeMap`. For a closed immersion followed
by an open immersion, the open contains the image of the open immersion
(`Scheme.Hom.opensRange_le_coborderRange_comp`).
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {W X Y Z : Scheme.{u}}

/-- A factorization through an immersion exists uniquely if it exists after a
surjective, scheme-theoretically dominant morphism. -/
theorem existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (i : Z ⟶ Y) [IsImmersion i] (g : X ⟶ Y)
    (p : W ⟶ X) [Surjective p] [IsSchemeTheoreticallyDominant p]
    (a : W ⟶ Z) (h : a ≫ i = p ≫ g) : ∃! l : X ⟶ Z, l ≫ i = g := by
  have hrange : Set.range g ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := p.surjective x
    exact ⟨a w, congrArg (fun f : W ⟶ Y ↦ f w) h⟩
  have hopen : Set.range i ⊆ Set.range i.coborderRange.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_coborder
  let gU := IsOpenImmersion.lift i.coborderRange.ι g (hrange.trans hopen)
  have hgU : gU ≫ i.coborderRange.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hU : a ≫ i.liftCoborder = p ≫ gU := by
    rw [← cancel_mono i.coborderRange.ι]
    simpa only [Category.assoc, i.liftCoborder_ι, hgU] using h
  have hker : i.liftCoborder.ker ≤ gU.ker := by
    calc
      i.liftCoborder.ker ≤ (a ≫ i.liftCoborder).ker := a.le_ker_comp _
      _ = (p ≫ gU).ker := congrArg Scheme.Hom.ker hU
      _ = gU.ker := p.ker_comp_of_isSchemeTheoreticallyDominant gU
  let l := IsClosedImmersion.lift i.liftCoborder gU hker
  have hl : l ≫ i = g := by
    calc
      l ≫ i = l ≫ i.liftCoborder ≫ i.coborderRange.ι := by rw [i.liftCoborder_ι]
      _ = gU ≫ i.coborderRange.ι := by rw [← Category.assoc, IsClosedImmersion.lift_fac]
      _ = g := hgU
  exact ⟨l, hl, fun l' hl' ↦ (cancel_mono i).mp (hl'.trans hl.symm)⟩

/-- For a quasi-compact immersion `i : Z ⟶ Y`, the ideal sheaf of the closed immersion
`i.liftCoborder` of `Z` into the open `i.coborderRange` is the restriction of `ker i` to that open.
For a closed immersion, `i.coborderRange` is all of `Y`. -/
theorem ker_liftCoborder (i : Z ⟶ Y) [IsImmersion i] [QuasiCompact i] :
    i.liftCoborder.ker = i.ker.comap i.coborderRange.ι := by
  -- `i.liftCoborder` is the base change of the closed immersion `i.imageι` along the open.
  rw [← (IsImmersion.isPullback_toImage_liftCoborder i).flip.isoPullback_hom_fst,
    ker_comp_of_isIso, IdealSheafData.ker_fst_of_isClosedImmersion, imageι,
    IdealSheafData.ker_subschemeι]

/-- The underlying set of the open `i.coborderRange` is the coborder of the range of `i`. -/
@[simp]
theorem coe_coborderRange (i : Z ⟶ Y) [IsImmersion i] :
    (i.coborderRange : Set Y) = coborder (Set.range i) :=
  rfl

/-- The open `i.coborderRange` of a closed immersion `i : Z ⟶ Y` is all of `Y`. -/
theorem coborderRange_eq_top (i : Z ⟶ Y) [IsClosedImmersion i] : i.coborderRange = ⊤ :=
  TopologicalSpace.Opens.ext <| by
    rw [coe_coborderRange, coborder_eq_univ_iff.mpr i.isClosedEmbedding.isClosed_range,
      TopologicalSpace.Opens.coe_top]

/-- The inclusion of the open `i.coborderRange` of a closed immersion `i` is an isomorphism. -/
instance isIso_coborderRange_ι (i : Z ⟶ Y) [IsClosedImmersion i] : IsIso i.coborderRange.ι := by
  rw [coborderRange_eq_top, ← Scheme.topIso_hom]
  infer_instance

/-- For a closed immersion `j : Z ⟶ X` and an open immersion `o : X ⟶ Y`, the image of `o` lies in
the open `(j ≫ o).coborderRange` in which `Z` is closed. -/
theorem opensRange_le_coborderRange_comp (j : Z ⟶ X) [IsClosedImmersion j] (o : X ⟶ Y)
    [IsOpenImmersion o] : o.opensRange ≤ (j ≫ o).coborderRange := by
  rintro _ ⟨x, rfl⟩
  -- The preimage under `o` of the coborder of the range of `j ≫ o` is the coborder of the closed
  -- range of `j`, which is all of `X`.
  rw [← SetLike.mem_coe, coe_coborderRange, ← Set.mem_preimage,
    ← o.isOpenEmbedding.coborder_preimage, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, o.isOpenEmbedding.injective.preimage_image,
    coborder_eq_univ_iff.mpr j.isClosedEmbedding.isClosed_range]
  exact Set.mem_univ x

section Pullback

variable {X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsClosedImmersion i] [IsClosedImmersion i']

/-- For a closed immersion `i'`, the open `i'.coborderRange` is all of `Y'`; the morphism
`i'.coborderRange ⟶ i.coborderRange` induced by `f : Y' ⟶ Y` through these identifications. -/
noncomputable def coborderRangeMap (i : X ⟶ Y) [IsClosedImmersion i] (i' : X' ⟶ Y')
    [IsClosedImmersion i'] (f : Y' ⟶ Y) : (i'.coborderRange : Scheme.{u}) ⟶ i.coborderRange :=
  i'.coborderRange.ι ≫ f ≫ inv i.coborderRange.ι

/-- The morphism `coborderRangeMap i i' f` is the inclusion of `i'.coborderRange`, followed by `f`
and the inverse of the inclusion of `i.coborderRange`. -/
theorem coborderRangeMap_def (i : X ⟶ Y) [IsClosedImmersion i] (i' : X' ⟶ Y')
    [IsClosedImmersion i'] (f : Y' ⟶ Y) :
    coborderRangeMap i i' f = i'.coborderRange.ι ≫ f ≫ inv i.coborderRange.ι :=
  (rfl)

/-- The morphism `coborderRangeMap i i' f`, followed by the inclusion of `i.coborderRange`, is
the inclusion of `i'.coborderRange` followed by `f`. -/
@[reassoc (attr := simp)]
theorem coborderRangeMap_ι (f : Y' ⟶ Y) :
    coborderRangeMap i i' f ≫ i.coborderRange.ι = i'.coborderRange.ι ≫ f := by
  simp [coborderRangeMap]

/-- A pullback square of closed immersions gives a pullback square of the closed immersions
`liftCoborder` into the opens `coborderRange`, which are isomorphic to the targets. -/
theorem isPullback_liftCoborder (h : IsPullback i' g f i) :
    IsPullback i'.liftCoborder g (coborderRangeMap i i' f) i.liftCoborder :=
  h.of_iso (Iso.refl _) (asIso i'.coborderRange.ι).symm (Iso.refl _)
    (asIso i.coborderRange.ι).symm (by simp [← cancel_mono i'.coborderRange.ι]) (by simp)
    (by simp [← cancel_mono i.coborderRange.ι]) (by simp [← cancel_mono i.coborderRange.ι])

end Pullback

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- Immersions are stable under precomposition with open immersions. -/
instance IsImmersion.respectsLeft_isOpenImmersion :
    MorphismProperty.RespectsLeft @IsImmersion @IsOpenImmersion where
  precomp _ hi _ hf := by have := hi; have := hf; infer_instance

/-- Immersions are stable under postcomposition with open immersions. -/
instance IsImmersion.respectsRight_isOpenImmersion :
    MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion where
  postcomp _ hi _ hf := by have := hi; have := hf; infer_instance

end AlgebraicGeometry

/-- The inverse image of an affine open along an immersion is affine if that open is contained
in the immersion's coborder. -/
theorem AlgebraicGeometry.IsAffineOpen.preimage_of_isImmersion
    {X Y : AlgebraicGeometry.Scheme} {U : Y.Opens} (hU : AlgebraicGeometry.IsAffineOpen U)
    (f : X ⟶ Y) [AlgebraicGeometry.IsImmersion f] (hU' : U ≤ f.coborderRange) :
    AlgebraicGeometry.IsAffineOpen (f ⁻¹ᵁ U) := by
  have hA := hU.preimage_of_isOpenImmersion f.coborderRange.ι
    (by simpa only [AlgebraicGeometry.Scheme.Opens.opensRange_ι] using hU')
  rw [← f.liftCoborder_ι, AlgebraicGeometry.Scheme.Hom.comp_preimage]
  exact hA.preimage f.liftCoborder

/-- An immersion transfers a finite affine neighbourhood contained in its coborder from the
 target. The source neighbourhood can be chosen inside a prescribed open. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.IsImmersion f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W)
    (hY : ∃ V : Y.Opens, AlgebraicGeometry.IsAffineOpen V ∧
      f '' s ⊆ V ∧ V ≤ f.coborderRange) :
    ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨V, hV, hsV, hVc⟩ := hY
  have hpre := hV.preimage_of_isImmersion f hVc
  have hsPre : s ⊆ f ⁻¹ᵁ V := fun x hx ↦ f.mem_preimage.mpr
    (hsV (Set.mem_image_of_mem f hx))
  obtain ⟨r, hsr, hrW⟩ := hpre.exists_basicOpen_superset_le hs hsPre hsW
  exact ⟨X.basicOpen r, hpre.basicOpen r, hsr, hrW⟩
