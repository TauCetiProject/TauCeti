/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Diagonal
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal

import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.RingTheory.Huber.TensorProduct.Map.Pair
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel

/-!
# Separated morphisms of adic spaces

Fibre products of adic spaces need not exist, so Huber's definition of separatedness (Huber 1996,
Definition 1.3.1) is made inside the class of morphisms for which the self-product `X ×_Y X` is
known to exist. A morphism `f : X ⟶ Y` of adic spaces is *separated*
(`TauCeti.AdicSpace.IsSeparated`) if it is locally of weakly finite type, `X` is locally stably
sheafy, and the image of the diagonal `X ⟶ X ×_Y X` is closed in the underlying space of the fibre
product of adic spaces. The first two conditions make `X ×_Y X` exist
(`TauCeti.AdicSpace.hasPullback_self_of_locallyOfWeaklyFiniteType`, in
`TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType`): a morphism locally of weakly
finite type is adic, so this is the case of `hasPullback_of_locallyOfWeaklyFiniteType_left` with
both factors equal to `f`. Huber works under his standing hypothesis (1.1.1), which supplies
these fibre products; here the hypotheses that do so are part of the definition, which is
therefore false outside that class.

The closedness is tested in the fibre product of adic spaces, never in the topological fibre
product `|X| ×_{|Y|} |X|`: the comparison map between the two is surjective but in general not
injective, and the topological diagonal of the closed unit disc over a field is not closed,
although the disc is separated. The condition does not depend on the chosen fibre product: for
any pullback square `IsPullback p q f f`, the diagonal is the morphism `X ⟶ P` with both
components `𝟙 X`, and its image is closed exactly when that of `pullback.diagonal f` is
(`TauCeti.AdicSpace.isSeparated_iff_of_isPullback`).

## Main definitions

* `TauCeti.AdicSpace.IsSeparated`: separated morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.isSeparated_iff`, `TauCeti.AdicSpace.isSeparated_iff_of_isPullback`: the
  defining condition, read in `pullback f f` or in any fibre product square.
* `TauCeti.AdicSpace.IsSeparated.isClosed_range_diagonal`,
  `TauCeti.AdicSpace.IsSeparated.isClosed_range_lift`: the diagonal of a separated morphism has
  closed image.
* `TauCeti.AdicSpace.IsSeparated.respectsIso`: separatedness is invariant under isomorphisms of
  the source and of the target.
* `TauCeti.AdicSpace.IsSeparated.of_mono`, `TauCeti.AdicSpace.IsSeparated.of_isOpenImmersion`,
  `TauCeti.AdicSpace.isSeparated_id_iff`: a monomorphism locally of weakly finite type out of a
  locally stably sheafy space is separated, since its diagonal is an isomorphism; in particular so
  are open immersions and identities of such spaces.
* `TauCeti.AdicSpace.IsSeparated.of_isEmpty`: morphisms out of the empty adic space are
  separated.
* `CategoryTheory.IsPullback.range_snd_hom_base_of_diagonal`: for a map `U ×_{Y'} V ⟶ X ×_Y X`
  induced by commuting squares, pulling back the diagonal pulls back its image if both maps
  from `U` to `X` and `Y'` are adic, `V ⟶ Y'` is locally of weakly finite type and `U` is locally
  stably sheafy.
* `TauCeti.AdicSpace.isEmbedding_mapDesc`: for maps `U ⟶ Y`, `V ⟶ Y` and `Y ⟶ Z`, suppose the
  first composite to `Z` is adic, the second is locally of weakly finite type and `U` is locally
  stably sheafy. Then `U ×_Y V ⟶ U ×_Z V` is a topological embedding when both products exist.
* `TauCeti.AdicSpace.IsSeparated.isClosed_range_mapDesc` and
  `TauCeti.AdicSpace.IsSeparated.isClosedEmbedding_mapDesc`: for `U ⟶ Y` adic with `U` locally
  stably sheafy, `V ⟶ Y` locally of weakly finite type and `Y ⟶ Z` separated, the comparison
  has closed range and is a closed embedding when both products exist.
* `TauCeti.AdicSpace.IsSeparated.comp`: separated morphisms compose.
* `CategoryTheory.IsPullback.range_diagonal_snd_hom_base`: for a base change `q : X' ⟶ Y'` of a
  morphism `f` locally of weakly finite type along an adic morphism from a locally stably sheafy
  space, the image of the diagonal of `q` is the preimage of the image of the diagonal of `f`
  under `X' ×_{Y'} X' ⟶ X ×_Y X`.
* `TauCeti.AdicSpace.IsSeparated.of_isPullback`: separatedness is stable under base change along
  adic morphisms from locally stably sheafy spaces.
* `TauCeti.AdicSpace.isSeparated_comapOfPair`: for a morphism of complete Hausdorff Huber pairs
  `(A, A⁺) → (B, B⁺)` topologically of finite type with `B` stably sheafy, the morphism
  `Spa(B, B⁺) ⟶ Spa(A, A⁺)` is separated, because its diagonal is the closed immersion cut out by
  the kernel of the multiplication `B ⊗̂_A B → B`.

## References

* `TauCeti.AdicSpace.isLocallyClosedImmersion_lift_id_id` for the use of complete affinoid charts.

* `TauCeti.AdicSpace.exists_openImmersion_over_rationalLocalization_of_chartLocally_comp`
  for compatible charts of a composite.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.1.
* B. Zavyalov, *Quotients of admissible formal schemes and adic spaces by finite groups*,
  arXiv:2102.02762v2, Appendix B.7, Definition B.7.1 and Remark B.7.2.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

open Huber

universe u

variable {X Y : AdicSpace.{u}}

/-- **Separated morphisms of adic spaces** (Huber 1996, Definition 1.3.1): `f : X ⟶ Y` is
*separated* if it is locally of weakly finite type, `X` is locally stably sheafy, so that the
fibre product `X ×_Y X` exists in `AdicSpace`, and the image of the diagonal `X ⟶ X ×_Y X` is a
closed subset of the underlying space of that fibre product of adic spaces.

The type is `MorphismProperty AdicSpace` written out, so that `IsSeparated` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def IsSeparated : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop := fun X _ f ↦
  LocallyOfWeaklyFiniteType f ∧ X.IsLocallyStablySheafy ∧
    ∃ h : HasPullback f f, IsClosed (Set.range (@pullback.diagonal _ _ _ _ f h).hom.base)

/-- A separated morphism is locally of weakly finite type. -/
theorem IsSeparated.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : IsSeparated f) :
    LocallyOfWeaklyFiniteType f :=
  hf.1

/-- The source of a separated morphism is locally stably sheafy. -/
theorem IsSeparated.isLocallyStablySheafy {f : X ⟶ Y} (hf : IsSeparated f) :
    X.IsLocallyStablySheafy :=
  hf.2.1

/-- A separated morphism is adic. -/
theorem IsSeparated.isAdic {f : X ⟶ Y} (hf : IsSeparated f) : IsAdic f :=
  hf.1.isAdic

/-- The self-product of a separated morphism exists. -/
theorem IsSeparated.hasPullback {f : X ⟶ Y} (hf : IsSeparated f) : HasPullback f f :=
  hf.2.2.1

/-- The defining condition of separatedness, read in the chosen fibre product `pullback f f`. -/
theorem isSeparated_iff (f : X ⟶ Y) [HasPullback f f] :
    IsSeparated f ↔ LocallyOfWeaklyFiniteType f ∧ X.IsLocallyStablySheafy ∧
      IsClosed (Set.range (pullback.diagonal f).hom.base) :=
  ⟨fun ⟨h₁, h₂, _, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, inferInstance, h₃⟩⟩

/-- **The diagonal of a separated morphism has closed image** in `pullback f f`. -/
theorem IsSeparated.isClosed_range_diagonal {f : X ⟶ Y} [HasPullback f f] (hf : IsSeparated f) :
    IsClosed (Set.range (pullback.diagonal f).hom.base) :=
  ((isSeparated_iff f).mp hf).2.2

/-- In a pullback square `IsPullback p q f f`, the morphism `X ⟶ P` with both components `𝟙 X`
has closed image exactly when the diagonal `X ⟶ pullback f f` does. -/
theorem isClosed_range_lift_id_id_iff {P : AdicSpace.{u}} {p q : P ⟶ X} {f : X ⟶ Y}
    (hs : IsPullback p q f f) :
    IsClosed (Set.range (hs.lift (𝟙 X) (𝟙 X) rfl).hom.base) ↔
      IsClosed (Set.range (@pullback.diagonal _ _ _ _ f hs.hasPullback).hom.base) := by
  have := hs.hasPullback
  -- the diagonal is the lift followed by the comparison isomorphism with `pullback f f`
  have hdiag : pullback.diagonal f = hs.lift (𝟙 X) (𝟙 X) rfl ≫ hs.isoPullback.hom := by
    apply pullback.hom_ext <;> simp
  rw [hdiag, comp_hom_base, Set.range_comp]
  exact (isHomeomorph_hom_base_of_isIso hs.isoPullback.hom).isClosedEmbedding
    |>.isClosed_iff_image_isClosed

/-- **Separatedness in any fibre product square.** For a pullback square `IsPullback p q f f`,
`f` is separated exactly when it is locally of weakly finite type, `X` is locally stably sheafy,
and the morphism `X ⟶ P` with both components `𝟙 X` has closed image. -/
theorem isSeparated_iff_of_isPullback {P : AdicSpace.{u}} {p q : P ⟶ X} {f : X ⟶ Y}
    (hs : IsPullback p q f f) :
    IsSeparated f ↔ LocallyOfWeaklyFiniteType f ∧ X.IsLocallyStablySheafy ∧
      IsClosed (Set.range (hs.lift (𝟙 X) (𝟙 X) rfl).hom.base) := by
  have := hs.hasPullback
  rw [isSeparated_iff, isClosed_range_lift_id_id_iff hs]

/-- **The diagonal of a separated morphism has closed image** in every fibre product square
`IsPullback p q f f`. -/
theorem IsSeparated.isClosed_range_lift {P : AdicSpace.{u}} {p q : P ⟶ X} {f : X ⟶ Y}
    (hf : IsSeparated f) (hs : IsPullback p q f f) :
    IsClosed (Set.range (hs.lift (𝟙 X) (𝟙 X) rfl).hom.base) :=
  ((isSeparated_iff_of_isPullback hs).mp hf).2.2

/-- Separatedness is invariant under isomorphisms of the source and of the target. -/
instance IsSeparated.respectsIso : MorphismProperty.RespectsIso IsSeparated.{u} := by
  refine MorphismProperty.RespectsIso.mk _ (fun {Z X Y} e f hf ↦ ?_) (fun {X Y W} e f hf ↦ ?_)
  · -- precomposition with `e : Z ≅ X`: transport a fibre product square of `f` along `e`
    have := hf.hasPullback
    have hs := (IsPullback.of_hasPullback f f).of_iso (Iso.refl _) e.symm e.symm (Iso.refl _)
      (fst' := pullback.fst f f ≫ e.inv) (snd' := pullback.snd f f ≫ e.inv)
      (f' := e.hom ≫ f) (g' := e.hom ≫ f) (by simp) (by simp) (by simp) (by simp)
    have hlift : hs.lift (𝟙 Z) (𝟙 Z) rfl = e.hom ≫ pullback.diagonal f := by
      apply hs.hom_ext <;> simp
    rw [isSeparated_iff_of_isPullback hs, hlift, comp_hom_base,
      (isHomeomorph_hom_base_of_isIso e.hom).surjective.range_comp]
    exact ⟨MorphismProperty.RespectsIso.precomp _ e.hom f hf.locallyOfWeaklyFiniteType,
      hf.isLocallyStablySheafy.of_iso e, hf.isClosed_range_diagonal⟩
  · -- postcomposition with `e : Y ≅ W` leaves the fibre product square of `f` unchanged
    have := hf.hasPullback
    have hs := (IsPullback.of_hasPullback f f).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (fst' := pullback.fst f f) (snd' := pullback.snd f f) (f' := f ≫ e.hom) (g' := f ≫ e.hom)
      (by simp) (by simp) (by simp) (by simp)
    have hlift : hs.lift (𝟙 X) (𝟙 X) rfl = pullback.diagonal f := by
      apply hs.hom_ext <;> simp
    rw [isSeparated_iff_of_isPullback hs, hlift]
    exact ⟨MorphismProperty.RespectsIso.postcomp _ e.hom f hf.locallyOfWeaklyFiniteType,
      hf.isLocallyStablySheafy, hf.isClosed_range_diagonal⟩

/-- **Monomorphisms are separated.** A monomorphism locally of weakly finite type out of a locally
stably sheafy adic space is separated: its diagonal is an isomorphism, hence surjective. -/
theorem IsSeparated.of_mono (f : X ⟶ Y) [Mono f] (hf : LocallyOfWeaklyFiniteType f)
    (hX : X.IsLocallyStablySheafy) : IsSeparated f := by
  have := hasPullback_self_of_locallyOfWeaklyFiniteType hf hX
  refine (isSeparated_iff f).mpr ⟨hf, hX, ?_⟩
  rw [(isHomeomorph_hom_base_of_isIso (pullback.diagonal f)).surjective.range_eq]
  exact isClosed_univ

/-- **Open immersions are separated.** An open immersion out of a locally stably sheafy adic space
is separated: it is a monomorphism locally of weakly finite type. -/
theorem IsSeparated.of_isOpenImmersion (f : X ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom]
    (hX : X.IsLocallyStablySheafy) : IsSeparated f :=
  .of_mono f (.of_isOpenImmersion f) hX

/-- The identity of an adic space is separated exactly when the space is locally stably sheafy. -/
theorem isSeparated_id_iff : IsSeparated (𝟙 X) ↔ X.IsLocallyStablySheafy :=
  ⟨IsSeparated.isLocallyStablySheafy,
    IsSeparated.of_mono _ (MorphismProperty.id_mem _ X)⟩

/-- **Morphisms out of the empty adic space are separated**: if the underlying space of `X` is
empty, every morphism `f : X ⟶ Y` of adic spaces is separated, since it is an open immersion out
of a locally stably sheafy space. -/
theorem IsSeparated.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : IsSeparated f :=
  .of_isOpenImmersion f (isLocallyStablySheafy_of_isEmpty X)

/-! ### Base change -/

section BaseChange

variable {X' Y' : AdicSpace.{u}}

/-- Let `p₁ : U ⟶ X` and `p₂ : V ⟶ X` lie over the map `g : Y' ⟶ Y` with respect to
`q₁ : U ⟶ Y'`, `q₂ : V ⟶ Y'` and `f : X ⟶ Y`. Suppose that `U ×_{Y'} V` and `X ×_Y X` exist,
`q₁` and `p₁` are adic, `q₂` is locally of weakly finite type and `U` is locally stably sheafy.
Pulling back the diagonal along the induced map of products pulls back its image on points. -/
theorem _root_.CategoryTheory.IsPullback.range_snd_hom_base_of_diagonal
    {P U V : AdicSpace.{u}} {p₁ : U ⟶ X} {p₂ : V ⟶ X} {q₁ : U ⟶ Y'} {q₂ : V ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f f] [HasPullback q₁ q₂]
    {w₁ : q₁ ≫ g = p₁ ≫ f} {w₂ : q₂ ≫ g = p₂ ≫ f} {a : P ⟶ X} {b : P ⟶ pullback q₁ q₂}
    (hs : IsPullback a b (pullback.diagonal f) (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂))
    (hq₁ : IsAdic q₁) (hq₂ : LocallyOfWeaklyFiniteType q₂) (hp₁ : IsAdic p₁)
    (hU : U.IsLocallyStablySheafy) :
    Set.range b.hom.base = (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂).hom.base ⁻¹'
      Set.range (pullback.diagonal f).hom.base := by
  -- The diagonal of `f` is a section of the first projection.
  have hΔ : LocallyOfWeaklyFiniteType (pullback.diagonal f) :=
    LocallyOfWeaklyFiniteType.of_comp (g := pullback.fst f f)
      (by rw [pullback.diagonal_fst]; exact MorphismProperty.id_mem _ X)
  have hr : IsAdic (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂) := by
    apply IsAdic.of_comp (g := pullback.fst f f)
    rw [pullback.map, pullback.lift_fst]
    have hfst := LocallyOfWeaklyFiniteType.pullback_fst hq₁ hq₂ hU
    exact IsAdic.isMultiplicative.comp_mem _ _ hfst.isAdic hp₁
  exact hs.range_snd_hom_base hΔ hr
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_right hq₁ hq₂ hU)

/-- **The diagonal of a base change**: let `IsPullback p q f g` be a pullback square in
`AdicSpace` with `f : X ⟶ Y` locally of weakly finite type, `g : Y' ⟶ Y` adic and `Y'` locally
stably sheafy. Then a point of `X' ×_{Y'} X'` lies in the image of the diagonal of `q : X' ⟶ Y'`
exactly when its image in `X ×_Y X` lies in the image of the diagonal of `f`. -/
theorem _root_.CategoryTheory.IsPullback.range_diagonal_snd_hom_base {p : X' ⟶ X} {q : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f f] [HasPullback q q] (hs : IsPullback p q f g)
    (hf : LocallyOfWeaklyFiniteType f) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    Set.range (pullback.diagonal q).hom.base =
      (pullback.map q q f f p p g hs.w.symm hs.w.symm).hom.base ⁻¹'
        Set.range (pullback.diagonal f).hom.base := by
  have hq := hf.of_isPullback hs hg hY'
  have hX' := hY'.of_isPullback_of_locallyOfWeaklyFiniteType hs hf hg
  have hp := IsAdic.of_isPullback_of_locallyOfWeaklyFiniteType hs hf hg hY'
  exact hs.diagonal.range_snd_hom_base_of_diagonal hq.isAdic hq hp hX'

/-- **Base-change stability of separatedness**, for separatedness in the sense of Huber 1996,
Definition 1.3.1: in a pullback square `IsPullback p q f g` with `f : X ⟶ Y` separated,
`g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change `q : X' ⟶ Y'` is separated. -/
theorem IsSeparated.of_isPullback {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hf : IsSeparated f) (hs : IsPullback p q f g) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : IsSeparated q := by
  have := hf.hasPullback
  have hq := hf.locallyOfWeaklyFiniteType.of_isPullback hs hg hY'
  have hX' := hY'.of_isPullback_of_locallyOfWeaklyFiniteType hs hf.locallyOfWeaklyFiniteType hg
  have := hasPullback_self_of_locallyOfWeaklyFiniteType hq hX'
  refine (isSeparated_iff q).mpr ⟨hq, hX', ?_⟩
  rw [hs.range_diagonal_snd_hom_base hf.locallyOfWeaklyFiniteType hg hY']
  exact hf.isClosed_range_diagonal.preimage
    (pullback.map q q f f p p g hs.w.symm hs.w.symm).hom.base.hom.continuous

end BaseChange

section Composition

open Topology

variable {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

variable {U V : AdicSpace.{u}}

section ComparisonCharts

open PreAdicSpace.CompleteAffinoidOpen

/-- On a complete affinoid chart, express the commuting square over `f` in `AdicSpace`. -/
private theorem comparison_chart_square {f : X ⟶ Y}
    (CX : PreAdicSpace.CompleteAffinoidOpen X.obj) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (φ : Pair.Hom CY.pair CX.pair) (h : CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom) :
    (exists_restrict_iso_ofPair CX).choose.inv ≫ X.ofRestrict _ ≫ f =
      comapOfPair CY.isSheafyForEveryPresentation CX.isSheafyForEveryPresentation φ ≫
        (exists_restrict_iso_ofPair CY).choose.inv ≫ Y.ofRestrict _ := by
  have hx := (exists_restrict_iso_ofPair CX).choose_spec
  have hy := (exists_restrict_iso_ofPair CY).choose_spec
  rw [reassoc_of% hx, hy, ← ofPairIsoOfPresentation_hom_comapOfPresentation_assoc
    CY.isSheafyForEveryPresentation CX.isSheafyForEveryPresentation
    CY.pairOfDefinition CY.le_plus CX.pairOfDefinition CX.le_plus φ]
  congr 1
  ext1
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    comapOfPresentation_hom] using h.symm

/-- Find a stably sheafy chart of the first leg over a prescribed chart of the base. -/
private theorem exists_comparison_chart_left {a : U ⟶ Y}
    (hU : U.IsLocallyStablySheafy) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (x : U.obj) (hx : a.hom.base x ∈ Set.range CY.hom.base) :
    ∃ (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (φ : Pair.Hom CY.pair CU.pair),
      x ∈ Set.range CU.hom.base ∧ IsStablySheafyRing.{u, u} CU.Ring ∧
        CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨C, c, hc⟩ := exists_mem_range_hom_base U.property.isLocallyAffinoid U.property.isSheafy x
  obtain ⟨T, s, hT, -, c', ψ, hc', hs⟩ := exists_ofRationalLocalization_lift
    C.pairOfDefinition C.le_plus C.isSheaf C.hom CY a.hom (a₀ := c) (d₀ := y)
    (by rw [PreAdicSpace.comp_base_apply, hc, hy])
  let D := C.rationalLocalization T s hT
  obtain ⟨S, t, hS, hx', hB⟩ := hU.exists_rationalLocalization_isStablySheafyRing D
    (x := x) ⟨c', hc'.trans hc⟩
  let CU := D.rationalLocalization S t hS
  let φ := (D.rationalLocalizationHom S t hS).comp ψ
  have h : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom := by
    rw [CY.pairComap_comp D _ ψ _, Category.assoc, hs, pairComap_rationalLocalizationHom,
      ← ofRationalLocalization_hom_assoc]
  exact ⟨CU, φ, hx', hB, h⟩

/-- At a point of the second source, choose compatible charts for both maps so that the
composite still has topologically finite type on rings. -/
private theorem exists_comparison_chart_right {b : V ⟶ Y}
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) (v : V.obj) :
    ∃ (CZ : PreAdicSpace.CompleteAffinoidOpen Z.obj) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
      (CV : PreAdicSpace.CompleteAffinoidOpen V.obj) (α : Pair.Hom CZ.pair CY.pair)
      (ψ : Pair.Hom CY.pair CV.pair),
      b.hom.base v ∈ Set.range CY.hom.base ∧ v ∈ Set.range CV.hom.base ∧
      CZ.pairComap CY α ≫ CZ.hom = CY.hom ≫ g.hom ∧
      CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom ∧
      IsTopologicallyFiniteType (ψ.comp α).toRingHom := by
  obtain ⟨CZ, C, χ, hχ, c, hc, hbg'⟩ :=
    exists_complete_openImmersion_chart_of_chartLocally
      (fun φ ↦ IsTopologicallyFiniteType φ.toRingHom)
      (fun _ h ↦ Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp h)
      ((locallyOfWeaklyFiniteType_iff_chartLocally (b ≫ g)).mp hbg) v
  obtain ⟨D, y, hy⟩ := exists_mem_range_hom_base Y.property.isLocallyAffinoid
    Y.property.isSheafy (b.hom.base v)
  obtain ⟨T, s, hT, -, y', α, hy', hg⟩ := exists_ofRationalLocalization_lift
    D.pairOfDefinition D.le_plus D.isSheaf D.hom CZ g.hom
    (a₀ := y) (d₀ := (CZ.pairComap C χ).base c)
    (by rw [PreAdicSpace.comp_base_apply, hy,
      CZ.pairComap_comp_hom_base_comp C χ (f := b.hom) (g := g.hom) hbg' hc])
  let CY := D.rationalLocalization T s hT
  obtain ⟨S, t, hS, ψ, v', hv', hb, hψ⟩ := exists_rationalLocalization_lift_sq
    (f := b.hom) (g := g.hom) CZ CY C α χ (hy'.trans hy) hc hg hbg'
  refine ⟨CZ, CY, C.rationalLocalization S t hS, α, ψ, ⟨y', hy'.trans hy⟩, ⟨v', hv'⟩, hg, hb, ?_⟩
  rw [hψ, Pair.Hom.toRingHom_comp]
  exact (isTopologicallyFiniteType_toRationalLocalizationHom
    C.pairOfDefinition C.le_plus C.isSheaf C.hom S t hS).isTopologicallyFiniteType_toRingHom.comp hχ

/-- The comparison on complete affinoid charts is an embedding. The two identity maps
on the factors send the algebraic tensors onto the algebraic tensors over the larger base. -/
private theorem isEmbedding_comparison_tensor
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [TopologicalSpace R] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalRing R] [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
    [IsHuberRing B] [IsHuberRing C] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C]
    [IsAdicHom (algebraMap R B)] [IsAdicHom (algebraMap R C)]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    (S : Pair B) (T : Pair C) (α : R →+* A)
    (hB : (Pair.Hom.id S).toRingHom.comp (algebraMap R B) = (algebraMap A B).comp α)
    (hC : (Pair.Hom.id T).toRingHom.comp (algebraMap R C) = (algebraMap A C).comp α)
    (hR : IsSheafyForEveryPresentation (S.completedTensor R T).plus)
    (hA : IsSheafyForEveryPresentation (S.completedTensor A T).plus) :
    IsEmbedding (comapOfPair hR hA
      (Pair.completedTensor.map α (Pair.Hom.id S) (Pair.Hom.id T) hB hC)).hom.base := by
  let F := Pair.completedTensor.map α (Pair.Hom.id S) (Pair.Hom.id T) hB hC
  have hd : DenseRange F.toRingHom := by
    refine Dense.mono ?_ (CompletedTensor.denseRange_toCompletion A B C)
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      exact ⟨CompletedTensor.inl R B C b * CompletedTensor.inr R B C c, by simp [F]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy', map_add]⟩
  have he := (F.isInducing_spaComap_of_denseRange hd).isEmbedding
  have h : ⇑(comapOfPair hR hA F).hom.base =
      (ofPairHomeomorph _ hR).symm ∘ F.spaComap ∘ ofPairHomeomorph _ hA := by
    funext x
    exact (Homeomorph.eq_symm_apply _).mpr (ofPairHomeomorph_comapOfPair_apply hR hA F x)
  rw [h]
  exact (ofPairHomeomorph _ hR).symm.isEmbedding.comp (he.comp (ofPairHomeomorph _ hA).isEmbedding)

/-- A completed tensor chart maps into the fibre product as the open rectangle over the two
factor charts. Record both projections to compare the same rectangle over two different bases. -/
private theorem exists_comparison_rectangle {a : U ⟶ Y} {b : V ⟶ Y} [HasPullback a b]
    (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (CV : PreAdicSpace.CompleteAffinoidOpen V.obj)
    [Algebra CY.Ring CU.Ring] [Algebra CY.Ring CV.Ring]
    [IsAdicHom (algebraMap CY.Ring CU.Ring)] [IsAdicHom (algebraMap CY.Ring CV.Ring)]
    (φ : Pair.Hom CY.pair CU.pair) (ψ : Pair.Hom CY.pair CV.pair)
    (hφ : φ.toRingHom = algebraMap CY.Ring CU.Ring)
    (hψ : ψ.toRingHom = algebraMap CY.Ring CV.Ring)
    (ha : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom)
    (hb : CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom)
    (hs : IsSheafyForEveryPresentation (CU.pair.completedTensor CY.Ring CV.pair).plus) :
    ∃ i : ofPair (CU.pair.completedTensor CY.Ring CV.pair) hs ⟶ pullback a b,
      IsEmbedding i.hom.base ∧
      Set.range i.hom.base = (pullback.fst a b).hom.base ⁻¹' Set.range CU.hom.base ∩
        (pullback.snd a b).hom.base ⁻¹' Set.range CV.hom.base ∧
      i ≫ pullback.fst a b = comapOfPair CU.isSheafyForEveryPresentation hs
        (Pair.completedTensor.inl CY.Ring CU.pair CV.pair) ≫
          (exists_restrict_iso_ofPair CU).choose.inv ≫ U.ofRestrict _ ∧
      i ≫ pullback.snd a b = comapOfPair CV.isSheafyForEveryPresentation hs
        (Pair.completedTensor.inr CY.Ring CU.pair CV.pair) ≫
          (exists_restrict_iso_ofPair CV).choose.inv ≫ V.ofRestrict _ := by
  let I : Opens U.obj := ⟨Set.range CU.hom.base, CU.hom.isOpenEmbedding.isOpen_range⟩
  let J : Opens V.obj := ⟨Set.range CV.hom.base, CV.hom.isOpenEmbedding.isOpen_range⟩
  let O := (Opens.map (pullback.fst a b).hom.base).obj I ⊓
    (Opens.map (pullback.snd a b).hom.base).obj J
  let e := restrictInfIsoCompletedTensor (IsPullback.of_hasPullback a b) hs hφ hψ
    (comparison_chart_square CU CY φ ha) (comparison_chart_square CV CY ψ hb)
  refine ⟨e.inv ≫ (pullback a b).ofRestrict O, ?_, ?_, ?_, ?_⟩
  · rw [comp_hom_base]
    exact ((pullback a b).ofRestrict O).hom.isOpenEmbedding.isEmbedding.comp
      (isHomeomorph_hom_base_of_isIso e.inv).isEmbedding
  · exact range_comp_ofRestrict_of_isIso e.inv
  · rw [Category.assoc, ← liftRestrict_ofRestrict (pullback.fst a b) (U := I) inf_le_left]
    exact restrictInfIsoCompletedTensor_inv_inl_assoc _ hs hφ hψ
      (comparison_chart_square CU CY φ ha) (comparison_chart_square CV CY ψ hb) _
  · rw [Category.assoc, ← liftRestrict_ofRestrict (pullback.snd a b) (U := J) inf_le_right]
    exact restrictInfIsoCompletedTensor_inv_inr_assoc _ hs hφ hψ
      (comparison_chart_square CU CY φ ha) (comparison_chart_square CV CY ψ hb) _

/-- Compare the two completed tensor charts on the same pair of source opens. -/
private theorem exists_embedding_comparison_rectangle {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (CZ : PreAdicSpace.CompleteAffinoidOpen Z.obj) (CY : PreAdicSpace.CompleteAffinoidOpen Y.obj)
    (CU : PreAdicSpace.CompleteAffinoidOpen U.obj) (CV : PreAdicSpace.CompleteAffinoidOpen V.obj)
    (α : Pair.Hom CZ.pair CY.pair) (φ : Pair.Hom CY.pair CU.pair) (ψ : Pair.Hom CY.pair CV.pair)
    (hφ : IsAdicHom (φ.comp α).toRingHom) (hψ : IsTopologicallyFiniteType (ψ.comp α).toRingHom)
    (hU : IsStablySheafyRing.{u, u} CU.Ring)
    (ha : CY.pairComap CU φ ≫ CY.hom = CU.hom ≫ a.hom)
    (hb : CY.pairComap CV ψ ≫ CY.hom = CV.hom ≫ b.hom)
    (hag : CZ.pairComap CU (φ.comp α) ≫ CZ.hom = CU.hom ≫ (a ≫ g).hom)
    (hbg : CZ.pairComap CV (ψ.comp α) ≫ CZ.hom = CV.hom ≫ (b ≫ g).hom) :
    ∃ (P : AdicSpace.{u}) (i : P ⟶ pullback a b),
      Set.range i.hom.base = (pullback.fst a b).hom.base ⁻¹' Set.range CU.hom.base ∩
        (pullback.snd a b).hom.base ⁻¹' Set.range CV.hom.base ∧
      IsEmbedding (i ≫ pullback.mapDesc a b g).hom.base := by
  -- Keep the four algebra structures local to this comparison of the two rectangles.
  let : Algebra CY.Ring CU.Ring := φ.toRingHom.toAlgebra
  let : Algebra CY.Ring CV.Ring := ψ.toRingHom.toAlgebra
  let : Algebra CZ.Ring CU.Ring := (φ.comp α).toRingHom.toAlgebra
  let : Algebra CZ.Ring CV.Ring := (ψ.comp α).toRingHom.toAlgebra
  have h₁ : IsAdicHom (algebraMap CY.Ring CU.Ring) := by
    rw [RingHom.algebraMap_toAlgebra]
    rw [Pair.Hom.toRingHom_comp] at hφ
    exact IsAdicHom.of_comp hφ α.continuous_toRingHom φ.continuous_toRingHom
  have h₂ : IsTopologicallyFiniteType (algebraMap CY.Ring CV.Ring) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Pair.Hom.isTopologicallyFiniteType_toRingHom_of_comp hψ
  have h₃ : IsAdicHom (algebraMap CZ.Ring CU.Ring) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have h₄ : IsTopologicallyFiniteType (algebraMap CZ.Ring CV.Ring) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have h₂' := h₂.isAdicHom
  have h₄' := h₄.isAdicHom
  have hA := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    CU.pair CV.pair hU h₂
  have hR := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    CU.pair CV.pair hU h₄
  obtain ⟨i, -, hi, hi₁, hi₂⟩ := exists_comparison_rectangle CY CU CV φ ψ
    (RingHom.algebraMap_toAlgebra _).symm (RingHom.algebraMap_toAlgebra _).symm ha hb hA
  obtain ⟨j, hj, -, hj₁, hj₂⟩ := exists_comparison_rectangle (a := a ≫ g) (b := b ≫ g)
    CZ CU CV (φ.comp α) (ψ.comp α) (RingHom.algebraMap_toAlgebra _).symm
    (RingHom.algebraMap_toAlgebra _).symm hag hbg hR
  let F := Pair.completedTensor.map α.toRingHom (Pair.Hom.id CU.pair) (Pair.Hom.id CV.pair)
    (by simp [RingHom.algebraMap_toAlgebra]) (by simp [RingHom.algebraMap_toAlgebra])
  have he : i ≫ pullback.mapDesc a b g = comapOfPair hR hA F ≫ j := by
    apply pullback.hom_ext
    · simp [pullback.mapDesc, pullback.map, hi₁, hj₁, ← comapOfPair_comp_assoc, F]
    · simp [pullback.mapDesc, pullback.map, hi₂, hj₂, ← comapOfPair_comp_assoc, F]
  refine ⟨_, i, hi, ?_⟩
  rw [he, comp_hom_base]
  exact hj.comp (isEmbedding_comparison_tensor CU.pair CV.pair α.toRingHom
    (by simp [RingHom.algebraMap_toAlgebra]) (by simp [RingHom.algebraMap_toAlgebra]) hR hA)

end ComparisonCharts

/-- Each source point has a target neighbourhood whose preimage is covered by one
completed tensor chart on which the comparison is an embedding. -/
private theorem exists_mapDesc_neighbourhood {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (hag : IsAdic (a ≫ g)) (hU : U.IsLocallyStablySheafy)
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) (x : (pullback a b).obj) :
    ∃ (O : Opens (pullback (a ≫ g) (b ≫ g)).obj) (P : AdicSpace.{u}) (i : P ⟶ pullback a b),
      (pullback.mapDesc a b g).hom.base x ∈ O ∧
      (pullback.mapDesc a b g).hom.base ⁻¹' (O : Set _) ⊆ Set.range i.hom.base ∧
      IsEmbedding (i ≫ pullback.mapDesc a b g).hom.base := by
  -- Use the same charts for the two rectangles so that their projections agree.
  obtain ⟨CZ, CY, CV, α, ψ, hy, hv, hg, hb, hψ⟩ := exists_comparison_chart_right hbg
    ((pullback.snd a b).hom.base x)
  obtain ⟨CU, φ, hu, hB, ha⟩ := exists_comparison_chart_left (a := a) hU CY
    ((pullback.fst a b).hom.base x) (by
      rw [← comp_hom_base_apply, pullback.condition, comp_hom_base_apply]
      exact hy)
  have ha' : CZ.pairComap CU (φ.comp α) ≫ CZ.hom = CU.hom ≫ (a ≫ g).hom := by
    rw [CZ.pairComap_comp CY, Category.assoc, hg, reassoc_of% ha,
      ObjectProperty.FullSubcategory.comp_hom]
  have hb' : CZ.pairComap CV (ψ.comp α) ≫ CZ.hom = CV.hom ≫ (b ≫ g).hom := by
    rw [CZ.pairComap_comp CY, Category.assoc, hg, reassoc_of% hb,
      ObjectProperty.FullSubcategory.comp_hom]
  have hφ : IsAdicHom (φ.comp α).toRingHom := by
    apply (isAdic_comapOfPair_iff CZ.isSheafyForEveryPresentation
      CU.isSheafyForEveryPresentation (φ.comp α)).mp
    apply IsAdic.of_comp (g := (exists_restrict_iso_ofPair CZ).choose.inv ≫ Z.ofRestrict _)
    rw [← comparison_chart_square CU CZ (φ.comp α) ha']
    exact IsAdic.isMultiplicative.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (IsAdic.isMultiplicative.comp_mem _ _ (IsAdic.of_isOpenImmersion _) hag)
  obtain ⟨P, i, hi, he⟩ :=
    exists_embedding_comparison_rectangle CZ CY CU CV α φ ψ hφ hψ hB ha hb ha' hb'
  let I : Opens U.obj := ⟨Set.range CU.hom.base, CU.hom.isOpenEmbedding.isOpen_range⟩
  let J : Opens V.obj := ⟨Set.range CV.hom.base, CV.hom.isOpenEmbedding.isOpen_range⟩
  let O := (Opens.map (pullback.fst (a ≫ g) (b ≫ g)).hom.base).obj I ⊓
    (Opens.map (pullback.snd (a ≫ g) (b ≫ g)).hom.base).obj J
  have hO : (pullback.mapDesc a b g).hom.base ⁻¹' (O : Set _) = Set.range i.hom.base := by
    rw [hi]
    ext z
    simp only [O, Opens.coe_inf, Opens.map_coe, Set.mem_preimage, Set.mem_inter_iff,
      ← comp_hom_base_apply, pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd,
      Category.comp_id, I, J, Opens.coe_mk]
  refine ⟨O, P, i, ?_, hO.le, he⟩
  apply Set.mem_preimage.mp
  rw [hO, hi]
  exact ⟨hu, hv⟩

/-- Let `a : U ⟶ Y`, `b : V ⟶ Y` and `g : Y ⟶ Z` be maps of adic spaces. Suppose `a ≫ g`
is adic, `U` is locally stably sheafy and `b ≫ g` is locally of weakly finite type. If both
fibre products exist, the comparison `U ×_Y V ⟶ U ×_Z V` is a topological embedding on points. -/
theorem isEmbedding_mapDesc {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)]
    (hag : IsAdic (a ≫ g)) (hU : U.IsLocallyStablySheafy)
    (hbg : LocallyOfWeaklyFiniteType (b ≫ g)) : IsEmbedding (pullback.mapDesc a b g).hom.base := by
  choose O P i hO hi he using exists_mapDesc_neighbourhood hag hU hbg
  refine isEmbedding_of_iSup_eq_top_of_preimage_subset_range _
    (pullback.mapDesc a b g).hom.base.hom.continuous O ?_ (fun x ↦ ↥(P x).obj)
    (fun x ↦ (i x).hom.base) (fun x ↦ (i x).hom.base.hom.continuous) hi ?_
  · rintro _ ⟨x, rfl⟩
    exact Opens.mem_iSup.mpr ⟨x, hO x⟩
  · intro x
    rw [← comp_hom_base]
    exact he x

/-- Let `a : U ⟶ Y` be adic with `U` locally stably sheafy, `b : V ⟶ Y` locally of weakly
finite type and `g : Y ⟶ Z` separated. If both products exist, the comparison
`U ×_Y V ⟶ U ×_Z V` has closed range. Taking `b = 𝟙 Y` gives the graph case. -/
theorem IsSeparated.isClosed_range_mapDesc {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)] (hg : IsSeparated g)
    (ha : IsAdic a) (hU : U.IsLocallyStablySheafy) (hb : LocallyOfWeaklyFiniteType b) :
    IsClosed (Set.range (pullback.mapDesc a b g).hom.base) := by
  have := hg.hasPullback
  have hs := isPullback_mapDesc_diagonal a b g
  rw [hs.range_snd_hom_base_of_diagonal (IsAdic.isMultiplicative.comp_mem _ _ ha hg.isAdic)
    (hb.comp hg.locallyOfWeaklyFiniteType) ha hU]
  exact hg.isClosed_range_diagonal.preimage
    (pullback.map (a ≫ g) (b ≫ g) g g a b (𝟙 Z)
      (Category.comp_id _) (Category.comp_id _)).hom.base.hom.continuous

/-- For an adic map `a : U ⟶ Y` with `U` locally stably sheafy, a map `b : V ⟶ Y` locally
of weakly finite type and a separated map `g : Y ⟶ Z`, the comparison of the two fibre
products, when they exist, is a closed embedding on points. -/
theorem IsSeparated.isClosedEmbedding_mapDesc {a : U ⟶ Y} {b : V ⟶ Y}
    [HasPullback a b] [HasPullback (a ≫ g) (b ≫ g)] (hg : IsSeparated g)
    (ha : IsAdic a) (hU : U.IsLocallyStablySheafy) (hb : LocallyOfWeaklyFiniteType b) :
    IsClosedEmbedding (pullback.mapDesc a b g).hom.base :=
  ⟨isEmbedding_mapDesc (IsAdic.isMultiplicative.comp_mem _ _ ha hg.isAdic) hU
    (hb.comp hg.locallyOfWeaklyFiniteType), hg.isClosed_range_mapDesc ha hU hb⟩

/-- The composite of two separated morphisms of adic spaces is separated. -/
theorem IsSeparated.comp (hf : IsSeparated f) (hg : IsSeparated g) : IsSeparated (f ≫ g) := by
  have hfg := hf.locallyOfWeaklyFiniteType.comp hg.locallyOfWeaklyFiniteType
  have := hf.hasPullback
  have := hasPullback_self_of_locallyOfWeaklyFiniteType hfg hf.isLocallyStablySheafy
  refine (isSeparated_iff _).mpr ⟨hfg, hf.isLocallyStablySheafy, ?_⟩
  rw [pullback.diagonal_comp_eq_diagonal_mapDesc, comp_hom_base, Set.range_comp]
  exact (hg.isClosedEmbedding_mapDesc hf.isAdic hf.isLocallyStablySheafy
    hf.locallyOfWeaklyFiniteType).isClosedMap _ hf.isClosed_range_diagonal

end Composition

section Affinoid

variable {A B : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  {S : Pair A} {T : Pair B}

/-- **Affinoid morphisms of topologically finite type are separated.** Let
`φ : (A, A⁺) → (B, B⁺)` be a morphism of complete Hausdorff Huber pairs whose ring homomorphism is
topologically of finite type, with `B` stably sheafy. Then `Spa(B, B⁺) ⟶ Spa(A, A⁺)` is
separated: its diagonal is `Spa` of the multiplication `(B, B⁺) ⊗̂_A (B, B⁺) → (B, B⁺)`, a closed
immersion. -/
theorem isSeparated_comapOfPair (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hB : IsStablySheafyRing.{u, u} B)
    (φ : Pair.Hom S T) (hφ : IsTopologicallyFiniteType φ.toRingHom) :
    IsSeparated (comapOfPair hS hT φ) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have hφ' : IsTopologicallyFiniteType (algebraMap A B) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have : IsAdicHom (algebraMap A B) := hφ'.isAdicHom
  have hf := locallyOfWeaklyFiniteType_comapOfPair hS hT φ hφ
  have hX := isLocallyStablySheafy_ofPair hT hB
  have := hasPullback_self_of_locallyOfWeaklyFiniteType hf hX
  refine (isSeparated_iff _).mpr ⟨hf, hX, ?_⟩
  exact (isClosedImmersion_diagonal_comapOfPair hS hT
    (isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_right T T hB hφ') φ
    (RingHom.algebraMap_toAlgebra _).symm).isClosedEmbedding.isClosed_range

end Affinoid

end TauCeti.AdicSpace
