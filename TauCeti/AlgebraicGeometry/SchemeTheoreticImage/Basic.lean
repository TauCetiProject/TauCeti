/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretic images

This file contains general results about Mathlib's scheme-theoretic image construction.
The map onto the scheme-theoretic image is scheme-theoretically dominant. For a reduced source
the image is the reduced induced closed subscheme on the closure of the topological image, so a
reduced source gives a reduced image, and an integral source an integral image. For a reduced
source or a quasi-compact morphism, the underlying set of the image is the closure of the
topological image and the map onto the image is dominant. The image lies in every closed
subscheme through which the morphism factors. For a quasi-compact morphism, an
irreducible source gives an irreducible image, and when the topological image is closed the
factorization is surjective on points.

## Main declarations

* `TauCeti.specTargetImageIdeal_specMap`: the ideal defining the image of a spectrum map is the
  kernel of the corresponding ring homomorphism.
* `AlgebraicGeometry.Scheme.Hom.ker_imageι_comp`: following the inclusion of the scheme-theoretic
  image of `f` by `g` has the same kernel as `f ≫ g`.
* `AlgebraicGeometry.Scheme.Hom.exists_isClosedImmersion_comp_eq_imageι`: the scheme-theoretic
  image of `f` lies in every closed subscheme through which `f` factors.
* `AlgebraicGeometry.Scheme.Hom.imageIsoOfIsClosedImmersion`: a closed immersion `i` identifies
  the scheme-theoretic images of `f` and `g` when `f ≫ i` and `g` have the same kernel.
* `AlgebraicGeometry.Scheme.Hom.imageCompIso`: a closed immersion `i` carries the
  scheme-theoretic image of `f` isomorphically onto the scheme-theoretic image of `f ≫ i`.
* `AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_image`: the scheme-theoretic image of a
  morphism to a locally Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.Scheme.Hom.isProper_toImage` and
  `AlgebraicGeometry.Scheme.Hom.isFinite_toImage`: the factorization of a proper or finite morphism
  through its scheme-theoretic image is again proper or finite.
* `AlgebraicGeometry.Scheme.Hom.isIso_of_isPullback_toImage`: a quasi-compact morphism which becomes
  a closed immersion after a flat base change becomes an isomorphism onto the base change of its
  scheme-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.isIso_toImage_morphismRestrict`: a quasi-compact morphism which is a
  closed immersion over an open `U` of its target is an isomorphism onto its scheme-theoretic image
  over `U`.
* `AlgebraicGeometry.Scheme.Hom.isIntegral_of_isSchemeTheoreticallyDominant`: the target of a
  scheme-theoretically dominant morphism from an integral scheme is integral.
* `AlgebraicGeometry.IsSchemeTheoreticallyDominant.isDominant_of_isReduced`: a scheme-theoretically
  dominant morphism from a reduced scheme is dominant.
* `AlgebraicGeometry.Scheme.Hom.imageι_genericPoint`: for an integral source, the generic point of
  the image is the image of the generic point.
* `AlgebraicGeometry.Scheme.Hom.isDominant_imageι_comp`: if `f ≫ p` is dominant, so is the
  restriction of `p` to the scheme-theoretic image of `f`.
* `AlgebraicGeometry.Scheme.Hom.stalkMap_toImage_surjective`: at a point where the map of local
  rings of a morphism is surjective, so is that of the morphism from the source to the
  scheme-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_toImage_of_surjective`: if moreover the source is
  integral, the latter is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_toImage`: a morphism surjective on stalks, for
  instance a preimmersion, from an integral scheme induces isomorphisms of local rings onto its
  scheme-theoretic image.

## References

* The Stacks Project, Tag 01R5, especially Lemmas 29.6.3 and 29.6.7.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

variable {R S : CommRingCat.{u}}

/-- The ideal defining the scheme-theoretic image of a spectrum map is the kernel of the
corresponding ring homomorphism. -/
@[simp]
theorem specTargetImageIdeal_specMap (f : R ⟶ S) :
    specTargetImageIdeal (Spec.map f) = RingHom.ker f.hom := by
  rw [specTargetImageIdeal, Adjunction.homEquiv_symm_apply]
  -- The image ideal is phrased through the `Γ ⊣ Spec` adjunction. Normalize its recovered
  -- coordinate map to the explicit global-sections map before using naturality of `ΓSpecIso`.
  change RingHom.ker (((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom) = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv.map_eq_zero_iff

end TauCeti

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Pulling an ideal sheaf back through the schematic image agrees with pulling it back
along the original morphism. -/
@[simp]
theorem comap_imageι_comap_toImage {X Y : Scheme} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    (I.comap f.imageι).comap f.toImage = I.comap f := by
  rw [← comap_comp, Scheme.Hom.toImage_imageι]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Following the inclusion of the scheme-theoretic image of `f` by `g` has the same kernel as
`f ≫ g`. -/
theorem ker_imageι_comp {Z : Scheme.{u}} (g : Y ⟶ Z) : (f.imageι ≫ g).ker = (f ≫ g).ker :=
  -- `f.ker.map g` is by definition the kernel of `f.ker.subschemeι ≫ g`, which is `f.imageι ≫ g`.
  Scheme.IdealSheafData.map_ker f g

/-- **The scheme-theoretic image is the smallest closed subscheme through which `f` factors**: if
`f` factors through a closed immersion `i : C ⟶ Y`, then the inclusion of the scheme-theoretic
image of `f` factors through `i` by a closed immersion. -/
theorem exists_isClosedImmersion_comp_eq_imageι {C : Scheme.{u}} (i : C ⟶ Y)
    [IsClosedImmersion i] (k : X ⟶ C) (hk : k ≫ i = f) :
    ∃ j : f.image ⟶ C, IsClosedImmersion j ∧ j ≫ i = f.imageι := by
  have hle : i.ker ≤ f.imageι.ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι, ← hk]
    exact Scheme.Hom.le_ker_comp k i
  have hj := IsClosedImmersion.lift_fac i f.imageι hle
  have : IsClosedImmersion (IsClosedImmersion.lift i f.imageι hle ≫ i) := by
    rw [hj]
    infer_instance
  exact ⟨_, .of_comp_isClosedImmersion _ i, hj⟩

section ClosedImmersion

variable {Z : Scheme.{u}} (i : Y ⟶ Z) [IsClosedImmersion i]

section

variable {X' : Scheme.{u}} {g : X' ⟶ Z} (h : (f ≫ i).ker = g.ker)

/-- A closed immersion `i` identifies the scheme-theoretic images of `f` and `g` when
`f ≫ i` and `g` have the same kernel, even if their sources differ. -/
noncomputable def imageIsoOfIsClosedImmersion : f.image ≅ g.image :=
  have hker : g.imageι.ker = (f.imageι ≫ i).ker := by
    rw [ker_imageι_comp, h, Scheme.IdealSheafData.ker_subschemeι]
  have := IsClosedImmersion.isIso_lift _ _ hker
  asIso (IsClosedImmersion.lift _ _ hker.le)

/-- The image comparison is induced by the ambient closed immersion. -/
@[reassoc (attr := simp)]
theorem imageIsoOfIsClosedImmersion_hom_imageι :
    (f.imageIsoOfIsClosedImmersion i h).hom ≫ g.imageι = f.imageι ≫ i :=
  IsClosedImmersion.lift_fac _ _ _

/-- The inverse comparison recovers the inclusion of the image in the larger scheme. -/
@[reassoc (attr := simp)]
theorem imageIsoOfIsClosedImmersion_inv_imageι_comp :
    (f.imageIsoOfIsClosedImmersion i h).inv ≫ f.imageι ≫ i = g.imageι := by
  rw [Iso.inv_comp_eq, imageIsoOfIsClosedImmersion_hom_imageι]

end

variable (g : X ⟶ Z) (h : f ≫ i = g)

/-- A closed immersion `i` carries the scheme-theoretic image of `f` isomorphically onto the
scheme-theoretic image of `g = f ≫ i`. The composite is an explicit argument `g`, so that the
isomorphism can be stated for any morphism known to equal `f ≫ i`. This is the case of
`imageIsoOfIsClosedImmersion` in which the sources agree, so that the isomorphism is also compatible
with the factorizations through the images. -/
noncomputable def imageCompIso : f.image ≅ g.image :=
  f.imageIsoOfIsClosedImmersion i (congrArg Hom.ker h)

/-- The isomorphism `f.image ≅ g.image` is the restriction of the closed immersion `i`. -/
@[reassoc (attr := simp)]
theorem imageCompIso_hom_imageι : (f.imageCompIso i g h).hom ≫ g.imageι = f.imageι ≫ i :=
  f.imageIsoOfIsClosedImmersion_hom_imageι i _

/-- The inverse of `f.image ≅ g.image` followed by the inclusion of `f.image` and by `i` is the
inclusion of `g.image`. -/
@[reassoc (attr := simp)]
theorem imageCompIso_inv_imageι_comp : (f.imageCompIso i g h).inv ≫ f.imageι ≫ i = g.imageι :=
  f.imageIsoOfIsClosedImmersion_inv_imageι_comp i _

/-- The isomorphism `f.image ≅ g.image` is compatible with the factorizations through the
images. -/
@[reassoc (attr := simp)]
theorem toImage_imageCompIso_hom : f.toImage ≫ (f.imageCompIso i g h).hom = g.toImage := by
  rw [← cancel_mono g.imageι, Category.assoc, imageCompIso_hom_imageι, toImage_imageι_assoc,
    toImage_imageι, h]

/-- The inverse of `f.image ≅ g.image` is compatible with the factorizations through the
images. -/
@[reassoc (attr := simp)]
theorem toImage_imageCompIso_inv : g.toImage ≫ (f.imageCompIso i g h).inv = f.toImage := by
  rw [Iso.comp_inv_eq, toImage_imageCompIso_hom]

end ClosedImmersion

/-- The factorization through the scheme-theoretic image is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_toImage : IsSchemeTheoreticallyDominant f.toImage := by
  -- The scheme-theoretic image of `f.toImage` maps to `Y` by a closed immersion with the same
  -- kernel as `f.imageι`, so its inclusion into `f.image` is an isomorphism.
  have hker : (f.toImage.imageι ≫ f.imageι).ker = f.imageι.ker :=
    calc (f.toImage.imageι ≫ f.imageι).ker
        = (f.toImage ≫ f.imageι).ker := f.toImage.ker_imageι_comp f.imageι
      _ = f.ker := congrArg Scheme.Hom.ker f.toImage_imageι
      _ = f.imageι.ker := f.ker.ker_subschemeι.symm
  rw [isSchemeTheoreticallyDominant_iff, ← Scheme.isIso_subschemeι_iff_eq_bot]
  exact IsClosedImmersion.isIso_of_ker_eq (f.toImage.imageι ≫ f.imageι) f.imageι _ rfl hker

/-- The scheme-theoretic image of a morphism from a reduced scheme is reduced. -/
instance isReduced_image [IsReduced X] : IsReduced f.image := by
  rw [Scheme.Hom.image, f.ker_eq_vanishingIdeal_closure_range]
  infer_instance

/-- The scheme-theoretic image of a morphism from an integral scheme is integral. -/
instance isIntegral_image [IsIntegral X] : IsIntegral f.image := by
  rw [Scheme.Hom.image, f.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal ?_
  rw [TopologicalSpace.Closeds.coe_closure, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn).closure

/-- The scheme-theoretic image of a morphism to a locally Noetherian scheme is locally Noetherian,
being a closed subscheme. -/
instance isLocallyNoetherian_image [IsLocallyNoetherian Y] : IsLocallyNoetherian f.image :=
  LocallyOfFiniteType.isLocallyNoetherian f.imageι

/-- The factorization of a proper morphism through its scheme-theoretic image is proper. -/
instance isProper_toImage [IsProper f] : IsProper f.toImage :=
  have : IsProper (f.toImage ≫ f.imageι) := by rwa [f.toImage_imageι]
  .of_comp f.toImage f.imageι

/-- The factorization of a finite morphism through its scheme-theoretic image is finite. -/
instance isFinite_toImage [IsFinite f] : IsFinite f.toImage :=
  have : IsFinite (f.toImage ≫ f.imageι) := by rwa [f.toImage_imageι]
  .of_comp f.toImage f.imageι

/-- Let `f : X ⟶ Y` be quasi-compact and let `g ≫ i` be the base change of the factorization
`X ⟶ f.image ⟶ Y` of `f` along a flat morphism `u : Y' ⟶ Y`. If `g ≫ i` is a closed immersion, then
`g` is an isomorphism: over `Y'`, the source of `f` is its scheme-theoretic image. -/
theorem isIso_of_isPullback_toImage [QuasiCompact f] {X' Z Y' : Scheme.{u}} {u : Y' ⟶ Y} [Flat u]
    {a : X' ⟶ X} {g : X' ⟶ Z} {b : Z ⟶ f.image} {i : Z ⟶ Y'} (hg : IsPullback a g f.toImage b)
    (hi : IsPullback b i f.imageι u) (h : IsClosedImmersion (g ≫ i)) : IsIso g := by
  have : Flat b := MorphismProperty.of_isPullback hi.flip ‹_›
  have : IsClosedImmersion i := MorphismProperty.of_isPullback hi inferInstance
  have : IsSchemeTheoreticallyDominant g := .of_isPullback hg
  have := IsClosedImmersion.of_comp_isClosedImmersion g i
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr g.ker_eq_bot

/-- If a quasi-compact morphism `f : X ⟶ Y` is a closed immersion over an open `U` of `Y`, then the
morphism from `X` to the scheme-theoretic image of `f` is an isomorphism over `U`. -/
theorem isIso_toImage_morphismRestrict [QuasiCompact f] (U : Y.Opens)
    [IsClosedImmersion (f ∣_ U)] : IsIso (f.toImage ∣_ f.imageι ⁻¹ᵁ U) := by
  have h : f.toImage ∣_ f.imageι ⁻¹ᵁ U ≫ f.imageι ∣_ U =
      (X.isoOfEq (by rw [← Scheme.Hom.comp_preimage, f.toImage_imageι])).hom ≫ f ∣_ U := by
    rw [← cancel_mono U.ι]
    simp
  exact f.isIso_of_isPullback_toImage (isPullback_morphismRestrict f.toImage _).flip
    (isPullback_morphismRestrict f.imageι U).flip (h ▸ inferInstance)

/-- The target of a scheme-theoretically dominant morphism from an integral scheme is integral. -/
theorem isIntegral_of_isSchemeTheoreticallyDominant [IsIntegral X]
    [IsSchemeTheoreticallyDominant f] : IsIntegral Y :=
  .of_isIso f.imageι

/-- The scheme-theoretic image of a morphism from a reduced scheme is supported on the closure of
the topological image. -/
theorem range_imageι_of_isReduced [IsReduced X] : Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι,
    f.ker_eq_vanishingIdeal_closure_range, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    TopologicalSpace.Closeds.coe_closure]

/-- The factorization of a morphism from a reduced scheme through its scheme-theoretic image is
dominant.

The proof is adapted from Mathlib's instance that `f.toImage` is dominant for quasi-compact `f`,
in `Mathlib/AlgebraicGeometry/IdealSheaf/Subscheme.lean`, with the support of the kernel replaced
by `range_imageι_of_isReduced`. -/
instance isDominant_toImage_of_isReduced [IsReduced X] : IsDominant f.toImage where
  denseRange := by
    rw [denseRange_iff_closure_range, f.imageι.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.univ_subset_iff, ← Set.image_subset_iff, Set.image_univ,
      f.range_imageι_of_isReduced, ← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
      f.toImage_imageι]

/-- The generic point of the scheme-theoretic image is the image of the generic point. -/
@[simp]
lemma imageι_genericPoint [IsIntegral X] :
    f.imageι (genericPoint f.image) = f (genericPoint X) := by
  rw [← f.toImage.genericPoint_eq_of_isDominant, ← Scheme.Hom.comp_apply, f.toImage_imageι]

/-- If the composite `X ⟶ Y ⟶ S` is dominant, so is its restriction to the scheme-theoretic image of
`X ⟶ Y`. -/
theorem isDominant_imageι_comp {S : Scheme.{u}} (p : Y ⟶ S) [IsDominant (f ≫ p)] :
    IsDominant (f.imageι ≫ p) := by
  have : IsDominant (f.toImage ≫ f.imageι ≫ p) := by rwa [f.toImage_imageι_assoc]
  exact .of_comp f.toImage _

/-- A scheme-theoretically dominant morphism with reduced source is dominant. Mathlib has the
statement for a quasi-compact morphism with arbitrary source, as an instance. -/
theorem _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.isDominant_of_isReduced
    [IsReduced X] [IsSchemeTheoreticallyDominant f] : IsDominant f := by
  rw [← f.toImage_imageι]
  infer_instance

/-- If the map of local rings of a morphism `f` at a point `x` is surjective, then so is the map of
local rings at `x` of the morphism from the source to the scheme-theoretic image of `f`. -/
theorem stalkMap_toImage_surjective {x : X} (h : Function.Surjective (f.stalkMap x)) :
    Function.Surjective (f.toImage.stalkMap x) := by
  have h₁ : Function.Surjective ((f.toImage ≫ f.imageι).stalkMap x) := by rwa [toImage_imageι]
  have h₂ : Function.Surjective (f.imageι.stalkMap (f.toImage x) ≫ f.toImage.stalkMap x) := by
    rwa [← Scheme.Hom.stalkMap_comp]
  rw [ConcreteCategory.coe_comp] at h₂
  exact h₂.of_comp

/-- If the map of local rings of a morphism `f` from an integral scheme at a point `x` is
surjective, then the morphism from the source to the scheme-theoretic image of `f` induces an
isomorphism of local rings at `x`. -/
theorem isIso_stalkMap_toImage_of_surjective [IsIntegral X] {x : X}
    (h : Function.Surjective (f.stalkMap x)) : IsIso (f.toImage.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨f.toImage.stalkMap_injective_of_isDominant x, f.stalkMap_toImage_surjective h⟩

/-- A morphism surjective on stalks (for instance a preimmersion) from an integral scheme induces
isomorphisms of local rings onto its scheme-theoretic image. -/
instance isIso_stalkMap_toImage [SurjectiveOnStalks f] [IsIntegral X] (x : X) :
    IsIso (f.toImage.stalkMap x) :=
  f.isIso_stalkMap_toImage_of_surjective (f.stalkMap_surjective x)

variable [QuasiCompact f]

/-- The scheme-theoretic image of a quasi-compact morphism is supported on the closure of the
topological image. -/
theorem range_imageι : Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]

/-- The scheme-theoretic image of a quasi-compact morphism from an irreducible scheme is
irreducible. -/
instance irreducibleSpace_image [IrreducibleSpace X] : IrreducibleSpace f.image :=
  f.toImage.irreducibleSpace_of_isDominant

/-- If a quasi-compact morphism has closed topological image, its map to the
scheme-theoretic image is surjective. -/
theorem toImage_surjective_of_isClosed_range (h : IsClosed (Set.range f)) :
    Function.Surjective f.toImage := by
  apply (surjective_of_isDominant_of_isClosed_range f.toImage ?_).surj
  have h' := h.preimage f.imageι.continuous
  simpa only [← f.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    f.imageι.isEmbedding.injective.preimage_image] using h'

/-- A quasi-compact morphism covers its scheme-theoretic image exactly when its
topological image is closed. -/
theorem toImage_surjective_iff : Function.Surjective f.toImage ↔ IsClosed (Set.range f) := by
  refine ⟨fun h ↦ ?_, f.toImage_surjective_of_isClosed_range⟩
  rw [← f.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, h.range_comp]
  exact f.imageι.isClosedEmbedding.isClosed_range

end AlgebraicGeometry.Scheme.Hom
