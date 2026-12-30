/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Diagonal
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal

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
  over an adic map, pulling back the diagonal pulls back its image if `U ⟶ Y'` is adic,
  `V ⟶ Y'` is locally of weakly finite type and `U` is locally stably sheafy.
* `TauCeti.AdicSpace.isEmbedding_mapDesc_of_mono`: if `U ×_Y V` exists and `g : Y ⟶ Z` is mono,
  the comparison `U ×_Y V ⟶ U ×_Z V` is an embedding on points.
* `TauCeti.AdicSpace.IsSeparated.isClosed_range_mapDesc`: for `U ⟶ Y` adic with `U` locally stably
  sheafy, `V ⟶ Y` locally of weakly finite type and `g` separated, the comparison has closed
  range if both products exist. For two copies of `f : X ⟶ Y` locally of weakly finite type,
  `IsSeparated.isClosedMap_mapDesc_or_surjective_diagonal` turns a comparison embedding or
  mono first factor into a closed map or a surjective diagonal.
* `TauCeti.AdicSpace.IsSeparated.comp_of_isClosedMap_or_surjective`: separated `f` and `g` with
  both self-products as above compose if the comparison is closed on points or the first
  diagonal is surjective on points. `IsSeparated.comp_of_isEmbedding_or_mono` covers the case
  of an embedding or a mono first factor.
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

/-- Let `p₁ : U ⟶ X` and `p₂ : V ⟶ X` lie over the adic map `g : Y' ⟶ Y` with respect to
`q₁ : U ⟶ Y'`, `q₂ : V ⟶ Y'` and `f : X ⟶ Y`. Suppose that `U ×_{Y'} V` and `X ×_Y X` exist,
`q₁` is adic, `q₂` is locally of weakly finite type and `U` is locally stably sheafy. Pulling
back the diagonal of `f` along the induced map of fibre products pulls back its image on points. -/
theorem _root_.CategoryTheory.IsPullback.range_snd_hom_base_of_diagonal
    {P U V : AdicSpace.{u}} {p₁ : U ⟶ X} {p₂ : V ⟶ X} {q₁ : U ⟶ Y'} {q₂ : V ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f f] [HasPullback q₁ q₂]
    {w₁ : q₁ ≫ g = p₁ ≫ f} {w₂ : q₂ ≫ g = p₂ ≫ f} {a : P ⟶ X} {b : P ⟶ pullback q₁ q₂}
    (hs : IsPullback a b (pullback.diagonal f) (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂))
    (hq₁ : IsAdic q₁) (hq₂ : LocallyOfWeaklyFiniteType q₂) (hg : IsAdic g)
    (hU : U.IsLocallyStablySheafy) :
    Set.range b.hom.base = (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂).hom.base ⁻¹'
      Set.range (pullback.diagonal f).hom.base := by
  -- The diagonal of `f` is a section of the first projection.
  have hΔ : LocallyOfWeaklyFiniteType (pullback.diagonal f) :=
    LocallyOfWeaklyFiniteType.of_comp (g := pullback.fst f f)
      (by rw [pullback.diagonal_fst]; exact MorphismProperty.id_mem _ X)
  have hr : IsAdic (pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂) := by
    apply IsAdic.of_comp (g := pullback.fst f f ≫ f)
    have hcomp : pullback.map q₁ q₂ f f p₁ p₂ g w₁ w₂ ≫ pullback.fst f f ≫ f =
        (pullback.fst q₁ q₂ ≫ q₁) ≫ g := by
      simp [← w₁]
    rw [hcomp]
    have hfst := LocallyOfWeaklyFiniteType.pullback_fst hq₁ hq₂ hU
    exact IsAdic.isMultiplicative.comp_mem _ _
      (IsAdic.isMultiplicative.comp_mem _ _ hfst.isAdic hq₁) hg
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
  exact hs.diagonal.range_snd_hom_base_of_diagonal hq.isAdic hq hg hX'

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

/-- If `U ×_Y V` exists and `g : Y ⟶ Z` is mono, the comparison `U ×_Y V ⟶ U ×_Z V` is a
topological embedding on points. -/
theorem isEmbedding_mapDesc_of_mono (a : U ⟶ Y) (b : V ⟶ Y) (g : Y ⟶ Z)
    [Mono g] [HasPullback a b] : IsEmbedding (pullback.mapDesc a b g).hom.base :=
  (isHomeomorph_hom_base_of_isIso (pullback.mapDesc a b g)).isEmbedding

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
    (hb.comp hg.locallyOfWeaklyFiniteType) (MorphismProperty.id_mem _ Z) hU]
  exact hg.isClosed_range_diagonal.preimage
    (pullback.map (a ≫ g) (b ≫ g) g g a b (𝟙 Z)
      (Category.comp_id _) (Category.comp_id _)).hom.base.hom.continuous

variable [HasPullback f f] [HasPullback (f ≫ g) (f ≫ g)]

/-- Suppose `f` and `g` are separated and the self-products of `f` and `f ≫ g` exist. If the
comparison is closed on points or the first diagonal is surjective on points, the composite
is separated. -/
theorem IsSeparated.comp_of_isClosedMap_or_surjective (hf : IsSeparated f) (hg : IsSeparated g)
    (h : IsClosedMap (pullback.mapDesc f f g).hom.base ∨
      Function.Surjective (pullback.diagonal f).hom.base) : IsSeparated (f ≫ g) := by
  refine (isSeparated_iff _).mpr ⟨hf.locallyOfWeaklyFiniteType.comp hg.locallyOfWeaklyFiniteType,
    hf.isLocallyStablySheafy, ?_⟩
  rw [pullback.diagonal_comp_eq_diagonal_mapDesc, comp_hom_base, Set.range_comp]
  rcases h with hc | hs
  · exact hc _ hf.isClosed_range_diagonal
  · rw [hs.range_eq, Set.image_univ]
    exact hg.isClosed_range_mapDesc hf.isAdic hf.isLocallyStablySheafy hf.locallyOfWeaklyFiniteType

/-- Let `f` be locally of weakly finite type and `g` separated, with self-products of `f` and
`f ≫ g`. A comparison embedding or a mono first factor gives a closed comparison map or a
surjective first diagonal on points. -/
theorem IsSeparated.isClosedMap_mapDesc_or_surjective_diagonal (hg : IsSeparated g)
    (hf : LocallyOfWeaklyFiniteType f)
    (h : IsEmbedding (pullback.mapDesc f f g).hom.base ∨ Mono f) :
    IsClosedMap (pullback.mapDesc f f g).hom.base ∨
      Function.Surjective (pullback.diagonal f).hom.base := by
  rcases h with he | hm
  · have hX := hg.isLocallyStablySheafy.of_locallyOfWeaklyFiniteType hf
    have hc : IsClosedEmbedding (pullback.mapDesc f f g).hom.base :=
      ⟨he, hg.isClosed_range_mapDesc hf.isAdic hX hf⟩
    exact .inl hc.isClosedMap
  · exact .inr (isHomeomorph_hom_base_of_isIso (pullback.diagonal f)).surjective

/-- For separated `f` and `g` with self-products of `f` and `f ≫ g`, the composite is separated
if the comparison is a topological embedding or `f` is mono. -/
theorem IsSeparated.comp_of_isEmbedding_or_mono (hf : IsSeparated f) (hg : IsSeparated g)
    (h : IsEmbedding (pullback.mapDesc f f g).hom.base ∨ Mono f) :
    IsSeparated (f ≫ g) :=
  hf.comp_of_isClosedMap_or_surjective hg
    (hg.isClosedMap_mapDesc_or_surjective_diagonal hf.locallyOfWeaklyFiniteType h)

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
