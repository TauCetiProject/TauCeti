/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.RingTheory.Spectrum.Prime.GenericPoint

/-!
# Factoring through immersions after a schematic cover

A morphism factors through an immersion if it does so after precomposition with a
surjective, scheme-theoretically dominant morphism. Surjectivity detects containment in
the open part of the immersion; schematic dominance detects the equations of its closed
part. No flatness or reducedness is required.
When the source is reduced, containment of images already suffices
(`Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset`).

This allows equivariant morphisms to restrict to locally closed scheme-theoretic images,
including images with nonreduced scheme structure.

The file also records that immersions are stable under composition with open immersions
on either side (`AlgebraicGeometry.IsImmersion.respectsLeft_isOpenImmersion`,
`AlgebraicGeometry.IsImmersion.respectsRight_isOpenImmersion`). The second one is the
hypothesis of Mathlib's `AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup`, which
checks that a morphism is an immersion over opens covering its range. With it, a morphism is an
immersion if the target has opens with affine preimages covering the source, on which the maps
of functions are surjective (`AlgebraicGeometry.IsImmersion.of_surjective_appLE`).

Over an affine open in which the source of an immersion is closed, all functions on the source lift
(`Scheme.Hom.app_surjective_of_le_coborderRange`).

The construction uses Mathlib's `Scheme.Hom.liftCoborder`, `IsOpenImmersion.lift`,
`IsClosedImmersion.lift`, and the ideal-sheaf formula `Scheme.Hom.ker_comp`, through
`Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant`.

For a quasi-compact immersion `i`, the ideal sheaf of the closed immersion `i.liftCoborder` into
the open `i.coborderRange` is the restriction of the ideal sheaf `ker i`
(`Scheme.Hom.ker_liftCoborder`). For every immersion `i`, the closed subscheme of `i.coborderRange`
defined by this ideal sheaf is isomorphic to the source of `i`, so the two have the same properties
over any base (`Scheme.Hom.property_ker_liftCoborder_subschemeι_comp_iff`). The underlying set of
`i.coborderRange` is `coborder (Set.range i)` (`Scheme.Hom.coe_coborderRange`). For a closed
immersion, this open is all of `Y` (`Scheme.Hom.coborderRange_eq_top`). For a closed immersion
followed by an open immersion, the open contains the image of the open immersion
(`Scheme.Hom.opensRange_le_coborderRange_comp`). For a pullback square of an immersion `i` along
`f`, with base change `i'`, the preimage under `f` of `i.coborderRange` lies in `i'.coborderRange`
(`Scheme.Hom.preimage_coborderRange_le`), and `i'` factors through the closed immersion
`Scheme.Hom.liftPreimageCoborder` into that preimage, the base change of `i.liftCoborder`
(`Scheme.Hom.isPullback_liftPreimageCoborder`).

For a Jacobson ring `R` which is not a field and a field `K` containing `R`, the morphism
`Spec K ⟶ Spec R` onto the generic point is not an immersion
(`TauCeti.AlgebraicGeometry.not_isImmersion_SpecMap_algebraMap`): the range of an immersion is
locally closed, and a locally closed point of a Jacobson space is closed. An example is the generic
point of `Spec R` for `R` a polynomial ring over a field.

The residue-field points determine maps out of a reduced scheme even when the target is not
separated (`AlgebraicGeometry.ext_of_forall_fromSpecResidueField_eq`).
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

open Limits in
/-- A morphism from a reduced scheme whose image lies in the image of an immersion factors through
the immersion. -/
theorem exists_comp_eq_of_isImmersion_of_range_subset [IsReduced Y] (g : Y ⟶ X) (i : Z ⟶ X)
    [IsImmersion i] (h : Set.range g ⊆ Set.range i) : ∃ k : Y ⟶ Z, k ≫ i = g := by
  have hrange : Set.range (pullback.fst g i) = Set.univ := by
    rw [Pullback.range_fst, Set.eq_univ_iff_forall]
    exact fun y ↦ h ⟨y, rfl⟩
  have : IsClosedImmersion (pullback.fst g i) :=
    .of_isPreimmersion _ (hrange ▸ isClosed_univ)
  have : Surjective (pullback.fst g i) := ⟨Set.range_eq_univ.1 hrange⟩
  have : IsIso (pullback.fst g i) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.fst g i) ≫ pullback.snd g i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- For a quasi-compact immersion `i : Z ⟶ Y`, the ideal sheaf of the closed immersion
`i.liftCoborder` of `Z` into the open `i.coborderRange` is the restriction of `ker i` to that open.
For a closed immersion, `i.coborderRange` is all of `Y`. -/
theorem ker_liftCoborder (i : Z ⟶ Y) [IsImmersion i] [QuasiCompact i] :
    i.liftCoborder.ker = i.ker.comap i.coborderRange.ι := by
  -- `i.liftCoborder` is the base change of the closed immersion `i.imageι` along the open.
  rw [← (IsImmersion.isPullback_toImage_liftCoborder i).flip.isoPullback_hom_fst,
    ker_comp_of_isIso, IdealSheafData.ker_fst_of_isClosedImmersion, imageι,
    IdealSheafData.ker_subschemeι]

/-- Let `i : Z ⟶ Y` be an immersion and `p : Y ⟶ X`. The closed subscheme of `i.coborderRange`
defined by the ideal sheaf of `i.liftCoborder` is isomorphic to `Z`, so its structure morphism to
`X` has a property that respects isomorphisms, such as flatness, exactly when `i ≫ p` has it. -/
theorem property_ker_liftCoborder_subschemeι_comp_iff (Q : MorphismProperty Scheme.{u})
    [Q.RespectsIso] (i : Z ⟶ Y) [IsImmersion i] (p : Y ⟶ X) :
    Q (i.liftCoborder.ker.subschemeι ≫ i.coborderRange.ι ≫ p) ↔ Q (i ≫ p) := by
  have h : i.liftCoborder.toImage ≫ i.liftCoborder.ker.subschemeι = i.liftCoborder :=
    i.liftCoborder.toImage_imageι
  rw [← Q.cancel_left_of_respectsIso i.liftCoborder.toImage, reassoc_of% h, liftCoborder_ι_assoc]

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
    ← o.isOpenEmbedding.coborder_preimage]
  simp [Set.range_comp, o.isOpenEmbedding.injective.preimage_image,
    coborder_eq_univ_iff.mpr j.isClosedEmbedding.isClosed_range]

section Pullback

variable {X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i]

/-- For a pullback square `h` of an immersion `i` along `f`, the preimage under `f` of the open
`i.coborderRange`, in which `X` is closed, lies in the open `i'.coborderRange`, in which `X'` is
closed: the range of `i'` is the preimage of that of `i`, and preimages under continuous maps
shrink coborders. -/
theorem preimage_coborderRange_le [IsImmersion i'] (h : IsPullback i' g f i) :
    f ⁻¹ᵁ i.coborderRange ≤ i'.coborderRange := by
  rw [← SetLike.coe_subset_coe, Scheme.Hom.coe_preimage, coe_coborderRange, coe_coborderRange,
    Scheme.Pullback.range_fst_of_isPullback h]
  exact f.continuous.preimage_coborder_subset _

/-- For a pullback square `h` of an immersion `i` along `f`, the morphism `X' ⟶ f⁻¹(U)` through
which `i'` factors, for `U = i.coborderRange`: the base change of the closed immersion
`i.liftCoborder : X ⟶ U` along the restriction `f ∣_ U` (`isPullback_liftPreimageCoborder`). -/
noncomputable def liftPreimageCoborder (h : IsPullback i' g f i) : X' ⟶ f ⁻¹ᵁ i.coborderRange :=
  (isPullback_morphismRestrict f i.coborderRange).flip.lift i' (g ≫ i.liftCoborder)
    (by rw [Category.assoc, liftCoborder_ι, h.w])

/-- The morphism `liftPreimageCoborder h` followed by the inclusion of `f⁻¹(U)` is `i'`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_ι (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ (f ⁻¹ᵁ i.coborderRange).ι = i' :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism `liftPreimageCoborder h` followed by `f ∣_ U` is `g ≫ i.liftCoborder`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_morphismRestrict (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ f ∣_ i.coborderRange = g ≫ i.liftCoborder :=
  IsPullback.lift_snd _ _ _ _

/-- The square `X' ⟶ f⁻¹(U)`, `X ⟶ U` of `liftPreimageCoborder h` and `i.liftCoborder` over
`f ∣_ U` is a pullback square: pasted with the pullback square of `f ∣_ U` it is `h`. -/
theorem isPullback_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) g (f ∣_ i.coborderRange) i.liftCoborder :=
  IsPullback.of_right (by rwa [liftPreimageCoborder_ι, liftCoborder_ι])
    (liftPreimageCoborder_morphismRestrict h) (isPullback_morphismRestrict f _).flip

/-- `liftPreimageCoborder h` is a closed immersion, as a base change of `i.liftCoborder`. -/
instance isClosedImmersion_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsClosedImmersion (liftPreimageCoborder h) :=
  MorphismProperty.of_isPullback (isPullback_liftPreimageCoborder h).flip inferInstance

variable [IsImmersion i']

/-- The morphism `liftPreimageCoborder h` followed by the inclusion `f⁻¹(U) ⟶ i'.coborderRange`
of opens of `Y'` is `i'.liftCoborder`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ Y'.homOfLE (preimage_coborderRange_le h) = i'.liftCoborder := by
  rw [← cancel_mono i'.coborderRange.ι, Category.assoc, Scheme.homOfLE_ι, liftPreimageCoborder_ι,
    liftCoborder_ι]

/-- The closed immersion `i'.liftCoborder` restricts over the open `f⁻¹(U)` of `i'.coborderRange`
to `liftPreimageCoborder h`: the square with the identity of `X'` is a pullback square, since
the inclusion of opens is a monomorphism. -/
theorem isPullback_liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) (𝟙 X') (Y'.homOfLE (preimage_coborderRange_le h))
      i'.liftCoborder :=
  liftPreimageCoborder_homOfLE h ▸ .of_id_snd_comp_mono _ _

end Pullback

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

universe u

/-- Morphisms out of a reduced scheme agree if they agree at every residue-field point.
The target need not be separated. -/
theorem ext_of_forall_fromSpecResidueField_eq {X Y : Scheme.{u}} [IsReduced X] {f g : X ⟶ Y}
    (h : ∀ x : X, X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g) : f = g := by
  have hrange : Set.range (𝟙 X : X ⟶ X) ⊆ Set.range (Limits.equalizer.ι f g) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Limits.equalizer.lift (X.fromSpecResidueField x) (h x) default, ?_⟩
    -- The point on the right is the image of `x` under the identity.
    change _ = x
    rw [← Scheme.Hom.comp_apply, Limits.equalizer.lift_ι, Scheme.fromSpecResidueField_apply]
  obtain ⟨k, hk⟩ :=
    Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset (𝟙 X) (Limits.equalizer.ι f g) hrange
  calc
    f = k ≫ Limits.equalizer.ι f g ≫ f := by rw [← Category.assoc, hk, Category.id_comp]
    _ = k ≫ Limits.equalizer.ι f g ≫ g := by rw [Limits.equalizer.condition]
    _ = g := by rw [← Category.assoc, hk, Category.id_comp]

/-- Immersions are stable under precomposition with open immersions. -/
instance IsImmersion.respectsLeft_isOpenImmersion :
    MorphismProperty.RespectsLeft @IsImmersion @IsOpenImmersion where
  precomp _ hi _ hf := by have := hi; have := hf; infer_instance

/-- Immersions are stable under postcomposition with open immersions. -/
instance IsImmersion.respectsRight_isOpenImmersion :
    MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion where
  postcomp _ hi _ hf := by have := hi; have := hf; infer_instance

/-- **An immersion from affine preimages with surjective maps on functions.** Let `f : X ⟶ Y`
and let `V i` be opens of `Y` whose preimages are affine and cover `X`. If every map
`Γ(Y, V i) ⟶ Γ(X, f⁻¹ V i)` is surjective, then `f` is an immersion: over each `V i`, composing
with `V i ⟶ Spec Γ(Y, V i)` gives the closed immersion
`f⁻¹ V i ≅ Spec Γ(X, f⁻¹ V i) ⟶ Spec Γ(Y, V i)`. The opens `V i` need not be affine. -/
theorem IsImmersion.of_surjective_appLE {X Y : Scheme} {f : X ⟶ Y} {ι : Type*}
    (V : ι → Y.Opens) (hfV : ∀ i, IsAffineOpen (f ⁻¹ᵁ V i)) (hcover : ⨆ i, f ⁻¹ᵁ V i = ⊤)
    (hsurj : ∀ i, Function.Surjective (f.appLE (V i) (f ⁻¹ᵁ V i) le_rfl)) : IsImmersion f := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup V ?_ fun i ↦ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcover.ge (TopologicalSpace.Opens.mem_top x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    let g := f.resLE (V i) (f ⁻¹ᵁ V i) le_rfl
    have : IsAffine (f ⁻¹ᵁ V i).toScheme := hfV i
    -- the map on global functions of the restriction is `f.appLE (V i) (f⁻¹ V i)`
    have hg : Function.Surjective g.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
      exact (Scheme.Hom.appLE_congr f _ (Scheme.Opens.ι_image_top _)
        (Scheme.Opens.ι_image_top _) (fun φ ↦ Function.Surjective φ)).mpr (hsurj i)
    have : IsClosedImmersion (Spec.map g.appTop) := IsClosedImmersion.spec_of_surjective _ hg
    have : IsImmersion (g ≫ (V i).toScheme.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]
      infer_instance
    exact IsImmersion.of_comp g (V i).toScheme.toSpecΓ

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

/-- Let `i : X ⟶ Y` be an immersion and let `W` be an affine open of `Y` in which `X` is closed.
Every function on `i⁻¹ W` is the pullback of a function on `W`. -/
theorem AlgebraicGeometry.Scheme.Hom.app_surjective_of_le_coborderRange
    {X Y : AlgebraicGeometry.Scheme} (i : X ⟶ Y) [AlgebraicGeometry.IsImmersion i] {W : Y.Opens}
    (hWa : AlgebraicGeometry.IsAffineOpen W) (hW : W ≤ i.coborderRange) :
    Function.Surjective (i.app W) := by
  have hW' : W ≤ i.coborderRange.ι.opensRange := by
    rwa [AlgebraicGeometry.Scheme.Opens.opensRange_ι]
  have := i.coborderRange.ι.isIso_app W hW'
  -- `i.app W` followed by restriction along an equality of opens is the pullback along the
  -- inclusion and then along the closed immersion `i.liftCoborder`.
  have h := AlgebraicGeometry.Scheme.Hom.congr_app i.liftCoborder_ι W
  rw [AlgebraicGeometry.Scheme.Hom.comp_app] at h
  intro b
  obtain ⟨a, ha⟩ := i.liftCoborder.app_surjective _ (hWa.preimage_of_isOpenImmersion _ hW')
    (X.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ W) i.liftCoborder_ι)).op b)
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.coborderRange.ι.app W)).2 a
  exact ⟨c, (ConcreteCategory.bijective_of_isIso (X.presheaf.map _)).1
    ((ConcreteCategory.congr_hom h c).symm.trans ha)⟩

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

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- If a Jacobson ring `R` which is not a field embeds in a field `K`, the morphism
`Spec K ⟶ Spec R`, whose range is the generic point, is not an immersion. This applies to the
fraction field `K` of a Jacobson domain `R`. -/
theorem not_isImmersion_SpecMap_algebraMap (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [IsJacobsonRing R] (hR : ¬ IsField R) :
    ¬ IsImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  intro h
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain
  let η : PrimeSpectrum R := ⊥
  -- The range of the morphism is the generic point.
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) = ({η} : Set _) := by
    have hη (p : PrimeSpectrum K) : PrimeSpectrum.comap (algebraMap R K) p = η := by
      refine PrimeSpectrum.ext ?_
      rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, PrimeSpectrum.asIdeal_bot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R K)
    ext q
    exact ⟨fun ⟨p, hp⟩ ↦ hp.symm.trans (hη p), fun hq ↦
      ⟨(⊥ : PrimeSpectrum K), (hη ⊥).trans hq.symm⟩⟩
  have hloc : IsLocallyClosed ({η} : Set (PrimeSpectrum R)) :=
    hrange ▸ Scheme.Hom.isLocallyClosed_range (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  exact PrimeSpectrum.not_isClosed_singleton_bot hR
    (isClosed_singleton_of_isLocallyClosed_singleton hloc)

end TauCeti.AlgebraicGeometry
