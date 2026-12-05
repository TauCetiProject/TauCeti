/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relatively ample line bundles

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively ample*
for `f`, or `f`-ample, if for every affine open `V` of `S` its restriction to the open subscheme
`f⁻¹ V` of `X` is ample. This is the positivity notion for families: a prestable family of
marked nodal curves, with its sections disjoint and in the smooth locus, is stable exactly when its
log-dualizing sheaf `ω(Σsᵢ)` is relatively ample; and a relatively ample line bundle gives an open
immersion of `X` into the relative `Proj` over `S` of its section algebra.

Ampleness of the restrictions forces the preimages of affine opens to be quasi-compact and
quasi-separated, so a morphism with a relatively ample line bundle is quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`) and quasi-separated
(`LineBundleClass.IsRelativelyAmple.quasiSeparated`). For this reason the quasi-compactness of
`f`, which is part of the usual statement of the definition, is not imposed separately.

The preimage of an affine open under an affine morphism is affine, and every line bundle on an
affine scheme is ample, so every line-bundle class is relatively ample for an affine morphism
(`LineBundleClass.isRelativelyAmple_of_isAffineHom`). The trivial class is relatively ample
exactly when the preimages of affine opens are quasi-affine, that is, when `f` is quasi-affine
(`LineBundleClass.isRelativelyAmple_one_iff`). More generally, relative ampleness is preserved by
pullback along an affine morphism `X' ⟶ X`, for instance a closed immersion
(`LineBundleClass.IsRelativelyAmple.pullback`): over an affine open `V` of the base, the preimage
of `V` in `X'` maps to the preimage of `V` in `X` by an affine morphism, and ampleness is preserved
by affine pullback. Over a base with affine diagonal, such as a separated
one, the inclusions of preimages of affine opens are affine morphisms, so an ample class is
relatively ample; over an affine base the two notions agree
(`LineBundleClass.isRelativelyAmple_iff_isAmple`).

Although the definition quantifies over all affine opens of the base, relative ampleness may be
tested on a single affine open cover
(`LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen`): an affine open `W` of `S`
is covered by finitely many of its basic opens that are also basic opens of members of the cover,
so `f⁻¹ W` is covered by the basic opens of finitely many pulled-back functions on each of which the
class is ample, and ampleness glues along such covers
(`LineBundleClass.IsAmple.of_iSup_basicOpen_eq_top`). Hence relative ampleness is local on the base
(`LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top`), and it is stable under arbitrary base
change (`LineBundleClass.IsRelativelyAmple.of_isPullback`): over affine opens `W ⊆ g⁻¹ V` the
preimage of `W` is the base change of `f⁻¹ V ⟶ V` along a morphism of affine schemes, which maps to
`f⁻¹ V` by an affine morphism.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple f a`: the line-bundle class `a` on
  `X` is relatively ample for `f : X ⟶ S`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiCompact` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiSeparated`: a morphism with a
  relatively ample line bundle is quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow`: if a positive power `aⁿ`
  is relatively ample, then so is `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.pullback`: the pullback of a
  `g`-ample class along an affine morphism `f` is `f ≫ g`-ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_of_isAffineHom`: every line-bundle
  class is relatively ample for an affine morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isRelativelyAmple`: an ample class is
  relatively ample for every morphism to a scheme with affine diagonal.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_isAmple`: over an affine base,
  relative ampleness is ampleness.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_one_iff`: the trivial class is
  relatively ample exactly when the preimage of every affine open is quasi-affine.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen`:
  relative ampleness is ampleness over the members of any one affine open cover of the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.morphismRestrict` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top`: relative
  ampleness restricts to open subschemes of the base, and is local on the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback`: relative ampleness
  is stable under base change.

## References

* The Stacks Project, *Morphisms of Schemes*, Section *Relatively ample sheaves*: the definition
  of a relatively ample invertible sheaf and its first properties.
* A. Grothendieck, *EGA II*, Section 4.6.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X S : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **relatively ample** for a morphism `f : X ⟶ S`, or
`f`-ample, if for every affine open `V` of `S` the restriction of `a` to the open subscheme `f⁻¹ V`
of `X` is ample. Such an `f` is automatically quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`). -/
structure IsRelativelyAmple (f : X ⟶ S) (a : LineBundleClass X) : Prop where
  /-- The restriction of `a` to the preimage of every affine open of the base is ample. -/
  isAmple_pullback (V : S.Opens) (hV : IsAffineOpen V) : (pullback (f ⁻¹ᵁ V).ι a).IsAmple

/-- Relative ampleness is ampleness over every affine open of the base. -/
theorem isRelativelyAmple_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (pullback (f ⁻¹ᵁ V).ι a).IsAmple :=
  ⟨fun h ↦ h.isAmple_pullback, fun h ↦ ⟨h⟩⟩

/-- A morphism with a relatively ample line-bundle class is quasi-compact: the preimage of every
affine open carries an ample line bundle, so it is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun V hV ↦
    isCompact_iff_compactSpace.mpr (h.isAmple_pullback V hV).compactSpace

/-- A morphism with a relatively ample line-bundle class is quasi-separated: the preimage of every
affine open carries an ample line bundle, so it is quasi-separated. -/
theorem IsRelativelyAmple.quasiSeparated {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiSeparated f :=
  HasAffineProperty.of_iSup_eq_top (fun V : S.affineOpens ↦ V) (iSup_affineOpens_eq_top S)
    fun V ↦ (h.isAmple_pullback V V.property).quasiSeparatedSpace

/-- If a positive power `aⁿ` of a line-bundle class is relatively ample, then so is `a`. -/
theorem IsRelativelyAmple.of_pow {f : X ⟶ S} {a : LineBundleClass X} {n : ℕ} (hn : 0 < n)
    (h : (a ^ n).IsRelativelyAmple f) : a.IsRelativelyAmple f where
  isAmple_pullback V hV := IsAmple.of_pow hn (pullback_pow _ a n ▸ h.isAmple_pullback V hV)

/-- **Relative ampleness is preserved by affine pullback.** If `a` is relatively ample for
`g : Y ⟶ S` and `f : X ⟶ Y` is an affine morphism, for instance a closed immersion, then the
pullback of `a` to `X` is relatively ample for `f ≫ g`. -/
theorem IsRelativelyAmple.pullback {Y : Scheme.{u}} {g : Y ⟶ S} {a : LineBundleClass Y}
    (h : a.IsRelativelyAmple g) (f : X ⟶ Y) [IsAffineHom f] :
    (pullback f a).IsRelativelyAmple (f ≫ g) where
  isAmple_pullback V hV := by
    have : IsAffineHom (f ∣_ (g ⁻¹ᵁ V)) := IsZariskiLocalAtTarget.restrict ‹_› _
    have h' := (h.isAmple_pullback V hV).pullback (f ∣_ (g ⁻¹ᵁ V))
    rw [pullback_comp, morphismRestrict_ι, ← pullback_comp] at h'
    -- `(f ≫ g) ⁻¹ᵁ V` is `f ⁻¹ᵁ g ⁻¹ᵁ V` by definition (`Scheme.Hom.comp_preimage`)
    exact h'

/-- **Every line bundle is relatively ample for an affine morphism.** The preimage of an affine
open under an affine morphism is affine, and every line bundle on an affine scheme is ample. -/
theorem isRelativelyAmple_of_isAffineHom (f : X ⟶ S) [IsAffineHom f] (a : LineBundleClass X) :
    a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
    isAmple_of_isAffine _

/-- An ample line-bundle class is relatively ample for every morphism to a base with affine
diagonal, for instance a separated base. -/
theorem IsAmple.isRelativelyAmple
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))] {a : LineBundleClass X}
    (h : a.IsAmple) (f : X ⟶ S) : a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffineHom V.ι := hV.isAffineHom_ι
    have : IsAffineHom (f ⁻¹ᵁ V).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict f V) inferInstance
    h.pullback _

/-- **Over an affine base, relative ampleness is ampleness.** -/
theorem isRelativelyAmple_iff_isAmple [IsAffine S] (f : X ⟶ S) (a : LineBundleClass X) :
    a.IsRelativelyAmple f ↔ a.IsAmple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isRelativelyAmple f⟩
  have : IsIso (f ⁻¹ᵁ ⊤).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact (isAmple_pullback_iff_of_isIso _ a).mp (h.isAmple_pullback ⊤ (isAffineOpen_top S))

/-- **The structure sheaf is relatively ample exactly for quasi-affine morphisms**: the trivial
class is relatively ample for `f` if and only if the preimage of every affine open of the base is
quasi-affine. -/
@[simp]
theorem isRelativelyAmple_one_iff {f : X ⟶ S} :
    (1 : LineBundleClass X).IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (f ⁻¹ᵁ V).toScheme.IsQuasiAffine := by
  simp only [isRelativelyAmple_iff, pullback_one, isAmple_one_iff]

/-- Over an open `U` of the base, the preimage under `f ∣_ U` of an open `V` of `U` is the preimage
under `f` of the image of `V`; so the restriction of `a` to `f⁻¹ U`, further restricted to
`(f ∣_ U)⁻¹ V`, is ample exactly when `a` is ample on `f⁻¹ (U.ι V)`. -/
private theorem isAmple_pullback_morphismRestrict_preimage_ι_iff {f : X ⟶ S}
    {a : LineBundleClass X} (U : S.Opens) (V : U.toScheme.Opens) :
    (LineBundleClass.pullback ((f ∣_ U) ⁻¹ᵁ V).ι
        (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a)).IsAmple ↔
      (LineBundleClass.pullback (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι a).IsAmple := by
  rw [pullback_comp, isAmple_pullback_iff_of_isOpenImmersion, Scheme.Hom.opensRange_comp,
    Scheme.Opens.opensRange_ι, image_morphismRestrict_preimage]

/-- **Relative ampleness can be checked on one affine open cover of the base.** If the affine opens
`V i` cover `S`, then `a` is relatively ample for `f` exactly when its restriction to every
`f⁻¹ (V i)` is ample. -/
theorem isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen {f : X ⟶ S} {a : LineBundleClass X}
    {ι : Type*} (V : ι → S.Opens) (hV : ⨆ i, V i = ⊤) (hVa : ∀ i, IsAffineOpen (V i)) :
    a.IsRelativelyAmple f ↔ ∀ i, (pullback (f ⁻¹ᵁ V i).ι a).IsAmple := by
  refine ⟨fun h i ↦ h.isAmple_pullback (V i) (hVa i), fun h ↦ ⟨fun W hW ↦ ?_⟩⟩
  -- Cover `f⁻¹ W` by finitely many basic opens of pulled-back functions on each of which `a` is
  -- ample, and glue by `IsAmple.of_iSup_basicOpen_eq_top`.
  -- Every point of `W` lies in a basic open of `W` that is also a basic open of some `V i`.
  have hpt (s : W) : ∃ (r : Γ(S, W)) (i : ι) (r' : Γ(S, V i)),
      S.basicOpen r = S.basicOpen r' ∧ (s : S) ∈ S.basicOpen r := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.symm ▸ Opens.mem_top (s : S) : (s : S) ∈ ⨆ i, V i)
    obtain ⟨r, r', e, hs⟩ := exists_basicOpen_le_affine_inter hW (hVa i) s ⟨s.property, hi⟩
    exact ⟨r, i, r', e, hs⟩
  choose r i r' hrr' hr using hpt
  -- Finitely many of these basic opens cover `W`.
  obtain ⟨t, ht⟩ := hW.isCompact.elim_finite_subcover (fun s : W ↦ (S.basicOpen (r s) : Set S))
    (fun s ↦ (S.basicOpen (r s)).isOpen) fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hr ⟨s, hs⟩⟩
  -- Their preimages in `f⁻¹ W` are the basic opens of the pulled-back functions.
  let G : t → Γ(f ⁻¹ᵁ W, ⊤) := fun s ↦ (f ⁻¹ᵁ W).topIso.inv (f.app W (r s))
  have himage (s : t) : (f ⁻¹ᵁ W).ι ''ᵁ (f ⁻¹ᵁ W).toScheme.basicOpen (G s) =
      f ⁻¹ᵁ S.basicOpen (r s) := by
    rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, Scheme.preimage_basicOpen]
  refine IsAmple.of_iSup_basicOpen_eq_top G (top_unique fun y _ ↦ ?_) fun s ↦ ?_
  · obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.mp (ht (show f y.val ∈ (W : Set S) from y.property))
    refine Opens.mem_iSup.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [← (f ⁻¹ᵁ W).ι.preimage_image_eq ((f ⁻¹ᵁ W).toScheme.basicOpen _), himage]
    exact hy
  · rw [pullback_comp, isAmple_pullback_iff_of_isOpenImmersion, Scheme.Hom.opensRange_comp,
      Scheme.Opens.opensRange_ι, himage, hrr', Scheme.preimage_basicOpen]
    exact (h (i s)).pullback_basicOpen_ι (f.app (V (i s)) (r' s))

/-- **Relative ampleness restricts to open subschemes of the base.** If `a` is relatively ample
for `f`, then for every open `U` of `S` the restriction of `a` to `f⁻¹ U` is relatively ample for
the restriction `f ∣_ U : f⁻¹ U ⟶ U`. -/
theorem IsRelativelyAmple.morphismRestrict {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelyAmple (f ∣_ U) where
  isAmple_pullback V hV := isAmple_pullback_morphismRestrict_preimage_ι_iff U V |>.mpr
    (h.isAmple_pullback _ (hV.image_of_isOpenImmersion U.ι))

/-- **Relative ampleness is local on the base.** If the opens `U i` cover `S`, then `a` is
relatively ample for `f` exactly when, for every `i`, its restriction to `f⁻¹ (U i)` is relatively
ample for the restriction `f ∣_ U i : f⁻¹ (U i) ⟶ U i`. -/
theorem isRelativelyAmple_iff_of_iSup_eq_top {f : X ⟶ S} {a : LineBundleClass X} {ι : Type*}
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) :
    a.IsRelativelyAmple f ↔ ∀ i, (pullback (f ⁻¹ᵁ U i).ι a).IsRelativelyAmple (f ∣_ U i) := by
  refine ⟨fun h i ↦ h.morphismRestrict (U i), fun h ↦ ?_⟩
  -- The images in `S` of the affine opens of the `U i` form an affine open cover of `S`.
  let V : (Σ i, (U i).toScheme.affineOpens) → S.Opens := fun p ↦ (U p.1).ι ''ᵁ p.2
  refine (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen V (top_unique fun s _ ↦ ?_)
    fun p ↦ p.2.property.image_of_isOpenImmersion _).mpr fun p ↦
      isAmple_pullback_morphismRestrict_preimage_ι_iff _ _ |>.mp
        ((h p.1).isAmple_pullback p.2 p.2.property)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top s : s ∈ ⨆ i, U i)
  obtain ⟨W, hW, hsW, -⟩ := Opens.isBasis_iff_nbhd.mp
    (U i).toScheme.isBasis_affineOpens (Opens.mem_top (⟨s, hi⟩ : U i))
  exact Opens.mem_iSup.mpr ⟨⟨i, ⟨W, hW⟩⟩, ⟨s, hi⟩, hsW, rfl⟩

/-- **Relative ampleness is stable under base change.** Given a pullback square of schemes with
`f' : X' ⟶ S'` the base change of `f : X ⟶ S` along `g : S' ⟶ S` and `g' : X' ⟶ X` the projection,
if `a` is relatively ample for `f`, then its pullback along `g'` is relatively ample for `f'`. -/
theorem IsRelativelyAmple.of_isPullback {X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g) {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : (LineBundleClass.pullback g' a).IsRelativelyAmple f' := by
  -- The affine opens `W` of `S'` mapping into an affine open `V` of `S` cover `S'`.
  let I := Σ V : S.affineOpens, {W : S'.affineOpens // (W : S'.Opens) ≤ g ⁻¹ᵁ V}
  refine (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen (fun p : I ↦ (p.2.val : S'.Opens))
    (top_unique fun s _ ↦ ?_) fun p ↦ (p.2.val.property : IsAffineOpen (p.2.val : S'.Opens))).mpr
      fun ⟨V, W, hWV⟩ ↦ ?_
  · obtain ⟨V, hV, hsV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (Opens.mem_top (g s))
    obtain ⟨W, hW, hsW, hWV⟩ := Opens.isBasis_iff_nbhd.mp S'.isBasis_affineOpens
      (show s ∈ g ⁻¹ᵁ V from hsV)
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨W, hW⟩, hWV⟩, hsW⟩
  -- The preimage of `W` in `X'` maps to the preimage of `V` in `X` by the base change of the
  -- morphism `W ⟶ V` of affine schemes, an affine morphism, along which ampleness pulls back.
  have hle : f' ⁻¹ᵁ (W : S'.Opens) ≤ g' ⁻¹ᵁ f ⁻¹ᵁ (V : S.Opens) := fun x hx ↦ by
    simpa only [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, H.w] using hWV hx
  let φ := g'.resLE (f ⁻¹ᵁ (V : S.Opens)) (f' ⁻¹ᵁ (W : S'.Opens)) hle
  let gW := g.resLE (V : S.Opens) (W : S'.Opens) hWV
  -- It is the base change of `W ⟶ V`, by pasting with the pullback squares of the restrictions.
  have hsq : IsPullback φ (f' ∣_ (W : S'.Opens)) (f ∣_ (V : S.Opens)) gW := by
    have outer := (isPullback_morphismRestrict f' (W : S'.Opens)).flip.paste_horiz H
    rw [← Scheme.Hom.resLE_comp_ι g' hle, ← Scheme.Hom.resLE_comp_ι g hWV] at outer
    refine outer.of_right ?_ (isPullback_morphismRestrict f (V : S.Opens)).flip
    rw [← cancel_mono (V : S.Opens).ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc,
      Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc, H.w]
  have : IsAffine (V : S.Opens) := V.property
  have : IsAffine (W : S'.Opens) := W.property
  have : IsAffineHom φ := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hφ := (h.isAmple_pullback V V.property).pullback φ
  rwa [pullback_comp, Scheme.Hom.resLE_comp_ι, ← pullback_comp] at hφ

end TauCeti.AlgebraicGeometry.LineBundleClass
