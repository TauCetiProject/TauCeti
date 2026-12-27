/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.Limits.Affine.OpensDiagram
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.SpreadingOut
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.RelativeSpec.Approximation

/-!
# Line bundles over a limit of schemes

Let `F : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `i` be a stage with `F i` quasi-compact. Two morphisms `a b : M ⟶ N` of line bundles on
`F i` whose pullbacks to the limit agree already have equal pullbacks to some later stage
`j ⟶ i`. The same holds simultaneously for any finite family of such equalities, at one common
stage. Equality need not hold at the stage `i` itself: on `Spec k[ε]/(ε²)`, multiplication by
`1 + ε` and by `1` on the trivial bundle differ, yet both pull back to the identity along
`Spec k ⟶ Spec k[ε]/(ε²)`.

This is the uniqueness half of the finite-stage description of line bundles on a limit
(Stacks, Lemma 32.10.2, 01ZR): it lets a construction on the limit that is descended to a
stage be compared with any other descended construction after passing to a common refinement.
Conversely, every morphism between the pullbacks to the limit of two line bundles on a
quasi-compact quasi-separated stage descends to a refinement; this is the existence half (Stacks,
Lemma 32.10.2, 01ZR, part (2)), and it applies to arbitrary module maps, not only isomorphisms.

When some member is quasi-compact and quasi-separated, every line bundle on the limit is
isomorphic to the pullback of a line bundle on some member (Stacks, Lemma 32.10.2, 01ZR,
part (1)). So line bundles, their morphisms and finitely many equalities between them can all be
read at a finite stage. For instance, a line bundle on `X ×_A B` for an `A`-algebra
`B = colim Bᵢ` of finite type `A`-algebras `Bᵢ` and a qcqs `A`-scheme `X` is the pullback of a line
bundle on some `X ×_A Bᵢ`, whose base is noetherian when `A` is.

The descent of line bundles and of their morphisms is the case of rank one of the descent of finite
locally free sheaves (`TauCeti.AlgebraicGeometry.VectorBundle.Limit`) and of morphisms of finitely
presented modules (`TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent`).

Ampleness also descends to a finite stage when all members are quasi-compact and
quasi-separated (Stacks, Lemma 32.4.15, 09MT). If the pullback of a class `a` on `F i` to the limit
is ample, the limit is covered by finitely many affine nonvanishing loci of sections of line
bundles of classes `(a|_lim)ⁿ`. Each such line bundle is the pullback of a representative of `aⁿ`
on `F i`, and each section comes from a section at some stage (Stacks, Lemma 32.4.7, 01Z0),
by the result for quasi-coherent modules
(`AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_π_eq_of_isLimit`), applied to the
stages over `F i`.
Its nonvanishing locus at that stage is quasi-compact and has affine preimage in the limit, so it
is affine at a later stage (Mathlib's `AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit`), and
the finitely many loci cover a still later stage
(`CategoryTheory.Limits.IsLimit.exists_forall_mem_map_preimage`). The same argument, without the
affineness, shows that global generation of a class on a quasi-compact quasi-separated stage
descends from the limit to a finite stage.

Equality of line-bundle classes on a quasi-compact quasi-separated stage descends because two
finitely presented modules which are isomorphic on the limit are isomorphic at some stage
(`CategoryTheory.Limits.IsLimit.exists_nonempty_pullback_iso_of_isFinitePresentation`). Triviality
of a class is the case in which the other class is `1`.

Presenting the local scheme `Spec 𝒪_{S,s}` as the limit of the principal open neighbourhoods of
`s` in an affine open (`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`, also used for the
spreading out of properness in
`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_isProper_morphismRestrict`) shows that for a
quasi-compact quasi-separated `f : X ⟶ S`, two line-bundle classes on `X` which agree on
`X ×_S Spec 𝒪_{S,s}` agree on `f⁻¹ U` for an affine open neighbourhood `U` of `s`
(`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_of_pullback_fst_fromSpecStalk`; Stacks,
Lemma 32.10.2, 01ZR, and Lemma 32.20.3, 0BQ5, for the limit presentation). So the points at which
two classes agree over the local scheme form an open subset of `S`. In the proof of the theorem of
the cube (Stacks, 0BF4), this is the final step in showing that the locus where a line bundle on a
family is trivial on the fibres is open. It applies only once a separate argument has shown that
the line bundle is trivial over the local scheme `Spec 𝒪_{S,s}` itself: triviality over the
Artinian quotients of `𝒪_{S,s}` or over its completion does not by itself give this.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_pullback_map_eq_of_isLimit`: morphisms of
  line bundles with equal pullbacks to the limit have equal pullbacks to some stage;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_forall_pullback_map_eq_of_isLimit`: the same
  for a finite family of pairs of morphisms, at one common stage.
* `CategoryTheory.Limits.IsLimit.exists_pullback_map_eq_of_invertibleSheaf`: every morphism
  between pullbacks to the limit of line bundles on a stage comes from some later stage.
* `CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_invertibleSheaf`: given one
  quasi-compact quasi-separated stage `i`, every line bundle on the limit is the pullback of a line
  bundle on some stage over `i`.
* `CategoryTheory.Limits.IsLimit.exists_pullbackSections_eq_of_invertibleSheaf`: every global
  section of the pullback to the limit of a line bundle on a stage comes from some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isAmple_pullback`: a line-bundle class on a stage whose
  pullback to the limit is ample is ample at some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isGloballyGenerated_pullback`: the same for global
  generation.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_one` and
  `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_pullback`: a line-bundle
  class on a stage that is trivial on the limit is trivial at some later stage, and two classes
  that agree on the limit agree at some later stage.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq`: given one quasi-compact
  quasi-separated stage `i₀`, every line-bundle class on the limit comes from a stage.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`: given
  one quasi-compact quasi-separated stage `i₀`, classes on two stages that agree on the limit
  agree at a common refinement.
* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_lineBundleClass_pullback_ι_eq`: classes on
  `X` that agree over `Spec 𝒪_{S,s}` agree over an affine open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_isAmple_pullback_ι`: a class on `X` that is
  ample over `Spec 𝒪_{S,s}` is ample over an affine open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq`: the
  points of `S` over whose local scheme two classes on `X` agree form an open set.

## References

* The Stacks Project, Lemma 32.4.7 (01Z0).
* The Stacks Project, Lemma 32.10.2 (01ZR).
* The Stacks Project, Lemma 32.4.15 (09MT).
* The Stacks Project, Lemma 32.20.3 (0BQ5).
* The Stacks Project, Tag 0BF4 (theorem of the cube), for the application to fibrewise triviality.
* A. Grothendieck, *EGA IV₃*, §8.5.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- Forgetting the structure maps of a slice diagram preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_forget_map {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) {i j : I} (g : i ⟶ j) [IsAffineHom (D.map g).left] :
    IsAffineHom ((D ⋙ Over.forget S).map g) :=
  inferInstanceAs (IsAffineHom (D.map g).left)

/-- Base change followed by forgetting the structure maps preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_pullback_forget_map {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) (D : I ⥤ Over S) {i j : I} (g : i ⟶ j)
    [IsAffineHom (D.map g).left] : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
  inferInstanceAs (IsAffineHom ((Over.pullback f).map (D.map g)).left)

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules hiding pullback pullbackComp pullbackId
open MonoidalCategory

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F} (hc : IsLimit c)

include hc in
/-- **Equalities of line-bundle morphisms descend to a finite stage.** For a cofiltered diagram
`F` of schemes with affine transition morphisms and a limit cone `c`, two morphisms of line bundles
on a quasi-compact stage `F i` whose pullbacks to the limit agree already have equal pullbacks to
`F j` along `F.map f` for some `f : j ⟶ i`. -/
@[stacks 01ZR "injectivity on morphisms, for invertible modules"]
theorem exists_pullback_map_eq_of_isLimit {i : I} [CompactSpace (F.obj i)]
    {M N : InvertibleSheaf (F.obj i)} {a b : M ⟶ N}
    (hab : (pullback (c.π.app i)).map a = (pullback (c.π.app i)).map b) :
    ∃ (j : I) (f : j ⟶ i), (pullback (F.map f)).map a = (pullback (F.map f)).map b := by
  -- The module underlying `InvertibleSheaf.pullback` is the pullback of the underlying module by
  -- definition (`InvertibleSheaf.pullback_obj_obj`), and likewise for morphisms.
  obtain ⟨j, f, hf⟩ := hc.exists_pullback_map_eq_pullback_map_of_isFiniteType (a := a.hom)
    (b := b.hom) (congrArg (·.hom) hab)
  exact ⟨j, f, ObjectProperty.hom_ext _ hf⟩

include hc in
/-- **Finitely many equalities of line-bundle morphisms descend to one common stage.** For a
cofiltered diagram `F` of schemes with affine transition morphisms and a limit cone `c`, a finite
family of pairs of morphisms of line bundles on a quasi-compact stage `F i`, each pair with equal
pullbacks to the limit, has equal pullbacks to `F j` along `F.map f` for one `f : j ⟶ i`. For the
empty family any stage over `i` works. -/
theorem exists_forall_pullback_map_eq_of_isLimit {i : I} [CompactSpace (F.obj i)] {ι : Type*}
    [Finite ι] {M N : ι → InvertibleSheaf (F.obj i)} {a b : ∀ k, M k ⟶ N k}
    (hab : ∀ k, (pullback (c.π.app i)).map (a k) = (pullback (c.π.app i)).map (b k)) :
    ∃ (j : I) (f : j ⟶ i),
      ∀ k, (pullback (F.map f)).map (a k) = (pullback (F.map f)).map (b k) := by
  choose j f hf using fun k ↦ exists_pullback_map_eq_of_isLimit hc (hab k)
  obtain ⟨l, fl, g, hg⟩ := IsCofiltered.wideCospan f
  refine ⟨l, fl, fun k ↦ ?_⟩
  rw [← hg k, F.map_comp,
    ← NatIso.naturality_1 (pullbackComp _ _) (a k),
    ← NatIso.naturality_1 (pullbackComp _ _) (b k),
    Functor.comp_map, Functor.comp_map, hf k]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry

local notation "PB" => InvertibleSheaf.pullback

/-- Every morphism between line bundles pulled back from a quasi-compact quasi-separated stage `i`
of a cofiltered limit with affine transitions comes from a refinement `j ⟶ i`. The equality at the
limit uses the canonical comparison of the two pullbacks on the underlying modules. -/
theorem exists_pullback_map_eq_of_invertibleSheaf {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    {c : Cone D} (hc : IsLimit c) {i : I} [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    {L M : InvertibleSheaf (D.obj i)}
    (a : (PB (c.π.app i)).obj L ⟶ (PB (c.π.app i)).obj M) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj L ⟶ (PB (D.map f)).obj M),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      e.inv.app L.obj ≫ ((PB (c.π.app j)).map b).hom ≫ e.hom.app M.obj = a.hom := by
  -- The module underlying `InvertibleSheaf.pullback` is the pullback of the underlying module by
  -- definition (`InvertibleSheaf.pullback_obj_obj`), and likewise for morphisms.
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_isFinitePresentation L.obj M.obj a.hom
  exact ⟨j, f, ObjectProperty.homMk b, hb⟩

end CategoryTheory.Limits.IsLimit

/-! ### Line bundles on the limit come from a finite stage -/

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F}

/-- **Line bundles on a limit come from a finite stage.** For a cofiltered diagram `F` of schemes
with affine transition morphisms, a limit cone `c` and a quasi-compact quasi-separated stage
`F.obj i`, every invertible sheaf on the limit is isomorphic to the pullback of an invertible sheaf
on a stage `F.obj j` over `F.obj i`. -/
@[stacks 01ZR "(1), for invertible modules"]
theorem exists_pullback_obj_iso_of_invertibleSheaf (hc : IsLimit c) (i : I)
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] (L : InvertibleSheaf c.pt) :
    ∃ (j : I) (_ : j ⟶ i) (M : InvertibleSheaf (F.obj j)),
      Nonempty ((InvertibleSheaf.pullback (c.π.app j)).obj M ≅ L) := by
  obtain ⟨j, f, M, hM, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_forall_rank_eq i
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L)
    (InvertibleSheaf.rank_toFiniteLocallyFree_apply L)
  -- The module underlying a pullback of `M` is the pullback of `M.obj`, by definition
  -- (`InvertibleSheaf.pullback_obj_obj`).
  exact ⟨j, f, ⟨M.obj, M.isInvertible_iff_forall_rank_eq_one.mpr hM⟩, ⟨ObjectProperty.isoMk _
    (((FiniteLocallyFreeSheaf.pullbackCompιIso _).app M).symm ≪≫ (ObjectProperty.ι _).mapIso e)⟩⟩

end CategoryTheory.Limits.IsLimit

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

local notation "PB" => InvertibleSheaf.pullback

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F}

/-- **Global sections of line bundles on a limit come from a finite stage.** For a cofiltered
diagram `F` of schemes with affine transition morphisms, a limit cone `c` and a quasi-compact
quasi-separated stage `F i`, every global section `s` of the pullback to the limit of a line bundle
`K` on `F i` is the pullback of a global section `t` of the pullback of `K` to some stage `F j`,
along `F.map f` for some `f : j ⟶ i`. The equality at the limit uses the canonical comparison of the
two pullbacks of `K`. For quasi-coherent sheaves this is
`AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_π_eq_of_isLimit`. -/
@[stacks 01Z0 "surjectivity, for invertible modules"]
theorem exists_pullbackSections_eq_of_invertibleSheaf (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)]
    (K : InvertibleSheaf (F.obj i)) (s : Γ(((PB (c.π.app i)).obj K).obj, ⊤)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(((PB (F.map f)).obj K).obj, ⊤)),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (F.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      (e.hom.app K.obj).app ⊤ ((c.π.app j).pullbackSections _ ⊤ t) = s := by
  -- The stages over `F i` form a diagram of schemes affine over `F i`, with the same limit.
  let D : (Over i)ᵒᵖᵒᵖ ⥤ Over (F.obj i) := (opOpEquivalence (Over i)).functor ⋙ Over.post F
  have (j : (Over i)ᵒᵖᵒᵖ) : IsAffineHom (D.obj j).hom :=
    inferInstanceAs (IsAffineHom (F.map j.unop.unop.hom))
  let cD : Cone D := ((Over.conePost F i).obj c).whisker (opOpEquivalence (Over i)).functor
  have : IsConnected (Over i) := IsCofiltered.isConnected _
  have hcD : IsLimit ((Over.forget (F.obj i)).mapCone cD) :=
    ((isLimitOfPreserves (Over.forget _) (Over.isLimitConePost i hc)).whiskerEquivalence
      (opOpEquivalence (Over i))).ofIsoLimit (Functor.mapConeWhisker _).symm
  -- The sheaf underlying a pullback of `K` is the pullback of `K.obj`, by definition
  -- (`InvertibleSheaf.pullback_obj_obj`), and `e.hom.app K.obj` is by definition the composite of
  -- the two comparisons in `bigSectionsRestrict_apply`.
  obtain ⟨j, t, ht⟩ := exists_bigSectionsRestrict_π_eq_of_isLimit K.obj hcD s
  exact ⟨j.unop.left, j.unop.hom, t,
    (bigSectionsRestrict_apply K.obj (cD.π.app (.op j)) t).symm.trans ht⟩

/-- A global section `s` of the pullback to the limit of a line bundle `K` on a stage comes from a
section `t` at some later stage, and the nonvanishing locus of `s` is the preimage of that of `t`.
-/
private theorem exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)]
    (K : InvertibleSheaf (F.obj i)) (s : Γ(((PB (c.π.app i)).obj K).obj, ⊤)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(((PB (F.map f)).obj K).obj, ⊤)),
      c.π.app j ⁻¹ᵁ ((PB (F.map f)).obj K).obj.nonvanishingLocus t =
        ((PB (c.π.app i)).obj K).obj.nonvanishingLocus s := by
  obtain ⟨j, f, t, ht⟩ := hc.exists_pullbackSections_eq_of_invertibleSheaf K s
  let e : ((PB (c.π.app j)).obj ((PB (F.map f)).obj K)).obj ≅ ((PB (c.π.app i)).obj K).obj :=
    (Scheme.Modules.pullbackComp (c.π.app j) (F.map f) ≪≫
      Scheme.Modules.pullbackCongr (c.w f)).app K.obj
  refine ⟨j, f, t, ?_⟩
  rw [← Scheme.Hom.nonvanishingLocus_pullbackSections]
  exact (nonvanishingLocus_hom_app e _).symm.trans (congrArg _ ht)

/-- Every point of the limit has, at some stage, an affine nonvanishing locus of a global section
of a line bundle in a positive power of the class, whose preimage in the limit contains the
point, provided the pullback of the class to the limit is ample. -/
private theorem exists_isAffineOpen_nonvanishingLocus_of_isAmple (hc : IsLimit c)
    [∀ i, CompactSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I}
    {a : LineBundleClass (F.obj i)} (ha : (LineBundleClass.pullback (c.π.app i) a).IsAmple)
    (x : c.pt) :
    ∃ (k : I) (h : k ⟶ i) (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf (F.obj k))
      (_ : LineBundleClass.mk L = LineBundleClass.pullback (F.map h) a ^ n) (t : Γ(L.obj, ⊤)),
      IsAffineOpen (L.obj.nonvanishingLocus t) ∧ x ∈ c.π.app k ⁻¹ᵁ L.obj.nonvanishingLocus t := by
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  -- Represent `aⁿ` at the stage `i`; its pullback to the limit is isomorphic to `L`.
  obtain ⟨K, hK⟩ := LineBundleClass.mk_surjective (a ^ n)
  obtain ⟨φ⟩ : Nonempty (L.obj ≅ ((PB (c.π.app i)).obj K).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk, hK,
      LineBundleClass.pullback_pow, hL]
  -- Descend the section `s`, transported to the pullback of `K`, to a stage `j`.
  obtain ⟨j, f, t, ht⟩ :=
    hc.exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf K (φ.hom.app ⊤ s)
  replace ht := ht.trans (nonvanishingLocus_hom_app φ s)
  obtain ⟨k, g, hk⟩ := hc.exists_isAffineOpen_map_preimage
    (AlgebraicGeometry.Scheme.Modules.isCompact_nonvanishingLocus (by simpa using isCompact_univ) t)
    (ht ▸ hs)
  -- Use module sections directly: `InvertibleSheaf.pullback_obj_obj` identifies the
  -- underlying sheaves definitionally, and `Scheme.Hom.preimage_top` identifies the opens.
  let t' : Γ(((PB (F.map g)).obj ((PB (F.map f)).obj K)).obj, ⊤) :=
    (F.map g).pullbackSections _ ⊤ t
  have ht' : ((PB (F.map g)).obj ((PB (F.map f)).obj K)).obj.nonvanishingLocus t' =
      F.map g ⁻¹ᵁ ((PB (F.map f)).obj K).obj.nonvanishingLocus t :=
    (F.map g).nonvanishingLocus_pullbackSections t
  refine ⟨k, g ≫ f, n, hn, (PB (F.map g)).obj ((PB (F.map f)).obj K), ?_, t', ?_, ?_⟩
  · rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hK]
    simp
  · exact ht' ▸ hk
  · rw [ht', ← Scheme.Hom.comp_preimage, c.w g, ht]
    exact hx

/-- **Ampleness descends to a finite stage of a limit.** Let `F` be a cofiltered diagram of
quasi-compact quasi-separated schemes with affine transition morphisms and limit cone `c`, and let
`a` be a line-bundle class on a stage `F i`. If the pullback of `a` to the limit is ample, then its
pullback to `F j` along `F.map f` is ample for some `f : j ⟶ i`. -/
@[stacks 09MT]
theorem exists_isAmple_pullback (hc : IsLimit c) [∀ i, CompactSpace (F.obj i)]
    [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I} {a : LineBundleClass (F.obj i)}
    (ha : (LineBundleClass.pullback (c.π.app i) a).IsAmple) :
    ∃ (j : I) (f : j ⟶ i), (LineBundleClass.pullback (F.map f) a).IsAmple := by
  choose k h n hn L hL t ht hx using exists_isAffineOpen_nonvanishingLocus_of_isAmple hc ha
  -- The preimages of these loci cover some stage `m`.
  obtain ⟨m, f, hm⟩ := hc.exists_forall_mem_map_preimage h
    (fun x ↦ (L x).obj.nonvanishingLocus (t x))
    (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  refine ⟨m, f, ⟨inferInstance, fun z ↦ ?_⟩⟩
  obtain ⟨y, g, rfl, hz⟩ := hm z
  -- As above, the module pullback is the underlying bundled pullback by
  -- `InvertibleSheaf.pullback_obj_obj`, with global domain given by `Scheme.Hom.preimage_top`.
  let t' : Γ(((PB (F.map g)).obj (L y)).obj, ⊤) := (F.map g).pullbackSections (L y).obj ⊤ (t y)
  have ht' : ((PB (F.map g)).obj (L y)).obj.nonvanishingLocus t' =
      F.map g ⁻¹ᵁ (L y).obj.nonvanishingLocus (t y) :=
    (F.map g).nonvanishingLocus_pullbackSections (t y)
  refine ⟨n y, hn y, (PB (F.map g)).obj (L y), ?_, t', ht' ▸ hz, ht' ▸ (ht y).preimage (F.map g)⟩
  rw [← LineBundleClass.pullback_mk, hL, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_comp, ← Functor.map_comp]

/-- **Global generation descends to a finite stage of a limit.** Let `F` be a cofiltered diagram of
schemes with affine transition morphisms and limit cone `c`, and let `a` be a line-bundle class on a
quasi-compact quasi-separated stage `F i`. If the pullback of `a` to the limit is globally
generated, then its pullback to `F j` along `F.map f` is globally generated for some `f : j ⟶ i`. -/
theorem exists_isGloballyGenerated_pullback (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a : LineBundleClass (F.obj i)}
    (ha : (LineBundleClass.pullback (c.π.app i) a).IsGloballyGenerated) :
    ∃ (j : I) (f : j ⟶ i), (LineBundleClass.pullback (F.map f) a).IsGloballyGenerated := by
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff,
    InvertibleSheaf.isGloballyGenerated_iff] at ha
  choose s hs using ha
  choose k h t ht using fun x ↦
    hc.exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf K (s x)
  -- The preimages of the nonvanishing loci of the `t x` cover some stage `m`.
  obtain ⟨m, f, hm⟩ := hc.exists_forall_mem_map_preimage h
    (fun x ↦ ((PB (F.map (h x))).obj K).obj.nonvanishingLocus (t x))
    (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (ht x).ge (hs x)⟩)
  refine ⟨m, f, ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff,
    InvertibleSheaf.isGloballyGenerated_iff]
  intro z
  obtain ⟨y, g, rfl, hz⟩ := hm z
  obtain ⟨φ⟩ : Nonempty (((PB (F.map g)).obj ((PB (F.map (h y))).obj K)).obj ≅
      ((PB (F.map (g ≫ h y))).obj K).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      ← Functor.map_comp]
  -- As above, the module pullback is the underlying bundled pullback by
  -- `InvertibleSheaf.pullback_obj_obj`, with global domain given by `Scheme.Hom.preimage_top`.
  let t' : Γ(((PB (F.map g)).obj ((PB (F.map (h y))).obj K)).obj, ⊤) :=
    (F.map g).pullbackSections _ ⊤ (t y)
  exact ⟨φ.hom.app ⊤ t', (nonvanishingLocus_hom_app φ t').ge
    (((F.map g).nonvanishingLocus_pullbackSections (t y)).ge hz)⟩

/-- **Equality of line-bundle classes descends to a finite stage of a limit.** Let `F` be a
cofiltered diagram of schemes with affine transition morphisms and limit cone `c`. Two line-bundle
classes on a quasi-compact quasi-separated stage `F i` whose pullbacks to the limit agree already
have equal pullbacks to `F j` along `F.map f` for some `f : j ⟶ i`. -/
@[stacks 01ZR "for isomorphisms of invertible modules"]
theorem exists_lineBundleClass_pullback_eq_pullback (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a b : LineBundleClass (F.obj i)}
    (hab : LineBundleClass.pullback (c.π.app i) a = LineBundleClass.pullback (c.π.app i) b) :
    ∃ (j : I) (f : j ⟶ i), LineBundleClass.pullback (F.map f) a =
      LineBundleClass.pullback (F.map f) b := by
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective b
  simp only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at hab ⊢
  -- The modules underlying the pullbacks of `K` and `L` are the pullbacks of `K.obj` and `L.obj`,
  -- by definition (`InvertibleSheaf.pullback_obj_obj`).
  exact hc.exists_nonempty_pullback_iso_of_isFinitePresentation (M := K.obj) (N := L.obj) hab.some

/-- **Triviality of a line bundle descends to a finite stage of a limit.** Let `F` be a cofiltered
diagram of schemes with affine transition morphisms and limit cone `c`, and let `a` be a
line-bundle class on a quasi-compact quasi-separated stage `F i`. If the pullback of `a` to the
limit is trivial, then its pullback to `F j` along `F.map f` is trivial for some `f : j ⟶ i`. -/
@[stacks 01ZR "for the triviality of invertible modules"]
theorem exists_lineBundleClass_pullback_eq_one (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a : LineBundleClass (F.obj i)}
    (ha : LineBundleClass.pullback (c.π.app i) a = 1) :
    ∃ (j : I) (f : j ⟶ i), LineBundleClass.pullback (F.map f) a = 1 := by
  obtain ⟨j, f, hf⟩ := hc.exists_lineBundleClass_pullback_eq_pullback (a := a) (b := 1)
    (ha.trans (LineBundleClass.pullback_one _).symm)
  exact ⟨j, f, hf.trans (LineBundleClass.pullback_one _)⟩

/-- On a cofiltered limit with affine transitions and a quasi-compact quasi-separated stage,
every line-bundle class is pulled back from a stage. -/
theorem exists_lineBundleClass_pullback_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)] (a : LineBundleClass c.pt) :
    ∃ (i : I) (b : LineBundleClass (F.obj i)), LineBundleClass.pullback (c.π.app i) b = a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨i, -, M, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_invertibleSheaf i₀ L
  refine ⟨i, LineBundleClass.mk M, ?_⟩
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible c.pt).ι.mapIso e⟩

/-- Two classes with the same pullback to a cofiltered limit with affine transitions and a
quasi-compact quasi-separated stage agree at a common refinement. -/
theorem exists_lineBundleClass_pullback_eq_pullback_of_limit_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)]
    {i j : I} {a : LineBundleClass (F.obj i)} {b : LineBundleClass (F.obj j)}
    (hab : LineBundleClass.pullback (c.π.app i) a = LineBundleClass.pullback (c.π.app j) b) :
    ∃ (k : I) (f : k ⟶ i) (g : k ⟶ j),
      LineBundleClass.pullback (F.map f) a = LineBundleClass.pullback (F.map g) b := by
  obtain ⟨l, fi, fj, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨m, gl, g₀, _⟩ := IsCofilteredOrEmpty.cone_objs l i₀
  have : CompactSpace (F.obj m) := QuasiCompact.compactSpace_of_compactSpace (F.map g₀)
  have : QuasiSeparatedSpace (F.obj m) := quasiSeparatedSpace_of_quasiSeparated (F.map g₀)
  have he : LineBundleClass.pullback (c.π.app m) (LineBundleClass.pullback (F.map (gl ≫ fi)) a) =
      LineBundleClass.pullback (c.π.app m) (LineBundleClass.pullback (F.map (gl ≫ fj)) b) := by
    simpa only [LineBundleClass.pullback_comp, c.w] using hab
  obtain ⟨k, t, ht⟩ := hc.exists_lineBundleClass_pullback_eq_pullback he
  exact ⟨k, t ≫ gl ≫ fi, t ≫ gl ≫ fj,
    by simpa only [LineBundleClass.pullback_comp, F.map_comp] using ht⟩

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- **Spreading out equality of line-bundle classes from a local scheme.** Let `f : X ⟶ S` be
quasi-compact and quasi-separated, and let `s` be a point of `S`. If two line-bundle classes on
`X` have equal pullbacks to `X ×_S Spec 𝒪_{S,s}`, then they have equal restrictions to `f⁻¹ U` for
some affine open neighbourhood `U` of `s`. -/
theorem exists_isAffineOpen_lineBundleClass_pullback_ι_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (s : S) {a b : LineBundleClass X}
    (hab : LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a =
      LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) b) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧
      LineBundleClass.pullback (f ⁻¹ᵁ U).ι a = LineBundleClass.pullback (f ⁻¹ᵁ U).ι b :=
  exists_isAffineOpen_of_pullback_fst_fromSpecStalk f s
    (fun g ↦ LineBundleClass.pullback g a = LineBundleClass.pullback g b)
    (fun e _ g hg ↦ by rw [← LineBundleClass.pullback_comp, hg, LineBundleClass.pullback_comp])
    (fun hc _ g hg ↦ by
      simp only [← LineBundleClass.pullback_comp] at hg ⊢
      exact hc.exists_lineBundleClass_pullback_eq_pullback hg) hab

/-- **Spreading out ampleness from a local scheme.** Let `f : X ⟶ S` be quasi-compact and
quasi-separated, and let `s` be a point of `S`. If the pullback of a line-bundle class on `X` to
`X ×_S Spec 𝒪_{S,s}` is ample, then its restriction to `f⁻¹ U` is ample for some affine open
neighbourhood `U` of `s`. -/
theorem exists_isAffineOpen_isAmple_pullback_ι {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (s : S) {a : LineBundleClass X}
    (ha : (LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a).IsAmple) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsAmple :=
  exists_isAffineOpen_of_pullback_fst_fromSpecStalk f s
    (fun g ↦ (LineBundleClass.pullback g a).IsAmple)
    (fun e _ g hg ↦ by simpa only [← LineBundleClass.pullback_comp] using hg.pullback e)
    (fun hc _ g hg ↦ by
      simp only [← LineBundleClass.pullback_comp] at hg ⊢
      exact hc.exists_isAmple_pullback hg) ha

/-- **The locus of equality over local schemes is open.** For a quasi-compact quasi-separated
`f : X ⟶ S` and two line-bundle classes on `X`, the set of points `s` of `S` at which the classes
have equal pullbacks to `X ×_S Spec 𝒪_{S,s}` is open. -/
theorem isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (a b : LineBundleClass X) :
    IsOpen {s : S | LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a =
      LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) b} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨U, -, hsU, hU⟩ := f.exists_isAffineOpen_lineBundleClass_pullback_ι_eq s hs
  refine ⟨U, fun s' hs' ↦ ?_, U.isOpen, hsU⟩
  -- `X ×_S Spec 𝒪_{S,s'}` lies over the generizations of `s'`, which lie in `U`.
  have hrange : Set.range (pullback.fst f (S.fromSpecStalk s')) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk, Scheme.Opens.range_ι]
    exact fun x hy ↦ Specializes.mem_open (x := f x) hy U.isOpen hs'
  rw [Set.mem_ofPred_eq, ← IsOpenImmersion.lift_fac (f ⁻¹ᵁ U).ι _ hrange,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hU]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A line-bundle class on the base change along an affine morphism to a quasi-compact,
quasi-separated scheme is pulled back from a stage affine and of finite type over the base. -/
theorem exists_lineBundleClass_pullback_finiteType {X S G : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] [QuasiSeparatedSpace S]
    (g : G ⟶ S) [IsAffineHom g] (a : LineBundleClass (pullback g f)) :
    ∃ (U : Over S) (_ : IsAffineHom U.hom) (_ : LocallyOfFiniteType U.hom) (ι : Over.mk g ⟶ U)
      (b : LineBundleClass (pullback U.hom f)),
        LineBundleClass.pullback ((Over.pullback f).map ι).left b = a := by
  have : IsAffineHom (Over.mk g).hom := inferInstanceAs (IsAffineHom g)
  obtain ⟨I, hI, hcof, D, π, ⟨hc⟩, htrans, hstage⟩ :=
    (Over.mk g).exists_isLimit_finiteType_of_isAffineHom
  have : IsConnected I := IsCofiltered.isConnected I
  let F := Over.pullback f ⋙ Over.forget X
  let E := F.mapCone (Cone.mk (Over.mk g) π)
  have hE : IsLimit E := isLimitOfPreserves F hc
  let i₀ : I := Classical.choice IsCofiltered.nonempty
  have : IsAffineHom (D.obj i₀).hom := (hstage i₀).1
  have : CompactSpace (D.obj i₀).left :=
    QuasiCompact.compactSpace_of_compactSpace (Y := S) (D.obj i₀).hom
  have : QuasiSeparatedSpace (D.obj i₀).left :=
    quasiSeparatedSpace_of_quasiSeparated (Y := S) (D.obj i₀).hom
  have {i j : I} (r : i ⟶ j) : IsAffineHom (D.map r).left := htrans r
  obtain ⟨i, b, hb⟩ := hE.exists_lineBundleClass_pullback_eq i₀ a
  exact ⟨D.obj i, (hstage i).1, (hstage i).2, π.app i, b, hb⟩

/-- **Spreading out a line-bundle class on a base change.** Let `Y` be the base change of a
quasi-compact, quasi-separated morphism `x : X ⟶ S` along an affine morphism `β : G ⟶ S` to a
quasi-compact, quasi-separated scheme, such as `Spec K ⟶ Spec k`. For every line-bundle class `c` on
`Y`, the morphism `β` factors as `u : G ⟶ U` followed by an affine morphism `U ⟶ S` of finite type,
such that `c` is the restriction along `Y ⟶ X ×_S U` of a class on `X ×_S U`. The square of `Y` over
`u` is cartesian. -/
theorem exists_isPullback_lineBundleClass_pullback_finiteType {X Y S G : Scheme.{u}}
    {x : X ⟶ S} [QuasiCompact x] [QuasiSeparated x] [CompactSpace S] [QuasiSeparatedSpace S]
    {β : G ⟶ S} [IsAffineHom β] {g : Y ⟶ X} {y : Y ⟶ G} (H : IsPullback g y x β)
    (c : LineBundleClass Y) :
    ∃ (U : Over S) (_ : IsAffineHom U.hom) (_ : LocallyOfFiniteType U.hom) (u : G ⟶ U.left)
      (h : Y ⟶ pullback U.hom x) (b : LineBundleClass (pullback U.hom x)),
      IsPullback h y (pullback.fst U.hom x) u ∧ h ≫ pullback.snd U.hom x = g ∧
        u ≫ U.hom = β ∧ LineBundleClass.pullback h b = c := by
  obtain ⟨U, hU, hU', ι, b, hb⟩ := exists_lineBundleClass_pullback_finiteType x β
    (LineBundleClass.pullback H.flip.isoPullback.inv c)
  have hι : ι.left ≫ U.hom = β := Over.w ι
  let h : Y ⟶ pullback U.hom x :=
    pullback.lift (y ≫ ι.left) g (by rw [Category.assoc, hι]; exact H.w.symm)
  have hh : h = H.flip.isoPullback.hom ≫ ((Over.pullback x).map ι).left := by
    apply pullback.hom_ext
    · simp only [h, pullback.lift_fst, Category.assoc, Over.pullback_map_left]
      exact (H.flip.isoPullback_hom_fst_assoc _).symm
    · simp only [h, pullback.lift_snd, Category.assoc, Over.pullback_map_left]
      exact H.flip.isoPullback_hom_snd.symm
  have hg : h ≫ pullback.snd U.hom x = g := pullback.lift_snd _ _ _
  refine ⟨U, hU, hU', ι.left, h, b, ?_, hg, hι, ?_⟩
  · refine .of_right (t := (IsPullback.of_hasPullback U.hom x).flip) ?_ (pullback.lift_fst _ _ _)
    rwa [hg, hι]
  · rw [hh, ← LineBundleClass.pullback_comp, hb, LineBundleClass.pullback_comp, Iso.hom_inv_id,
      LineBundleClass.pullback_id]

end TauCeti.AlgebraicGeometry
