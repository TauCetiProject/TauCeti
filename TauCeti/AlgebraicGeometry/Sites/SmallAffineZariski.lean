/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The small affine Zariski site

This file records that the affine opens of a scheme `X`, indexed by its small affine Zariski site
`X.AffineZariskiSite`, form an open cover of `X`, together with the transition maps of the
pulled-back directed affine cover. For a morphism `g : X ⟶ Y` it also constructs the cover of `X`
by the affine opens lying over affine opens of `Y`.

## Transition maps of the pulled-back directed affine cover

Let `q : T ⟶ X` be a morphism of schemes. Pulling back Mathlib's directed cover of `X` by its
affine opens (`AlgebraicGeometry.Scheme.AffineZariskiSite.directedCover`) along `q` gives a
locally directed cover of `T`, whose member over an affine open `U` is identified with the inverse
image `q⁻¹ U` by `AlgebraicGeometry.pullbackRestrictIsoRestrict`. This file records that, under
these identifications, the transition maps of the pulled-back cover are the inclusions of inverse
images. This is the compatibility needed to glue morphisms out of `T` along this cover with
`AlgebraicGeometry.Scheme.OpenCover.glueMorphismsOfLocallyDirected`.

## Main declarations

* `Scheme.affineAlgebraSheafEquiv`: restriction and extension for sheaves of commutative algebras
  under the structure sheaf, via `Scheme.AffineZariskiSite.sheafEquiv` and `Under.postEquiv`.
* `Scheme.AffineZariskiSite.restrictHom`: restriction of functions between two members of the site.
* `Scheme.AffineZariskiSite.colimitSpecDiagramIso`: `X` is glued from the spectra of the rings of
  functions on its affine opens (`Scheme.AffineZariskiSite.specDiagram`).
* `Scheme.AffineZariskiSite.isOpenCover_toOpens`: the affine opens of `X`, indexed by the small
  affine Zariski site, form an open cover of `X`.
* `Scheme.AffineZariskiSite.hom_ext_of_preimage` and
  `Scheme.AffineZariskiSite.function_ext_of_preimage`: for `q : T ⟶ X`, morphisms from `T` and
  functions on `T` are determined by their restrictions to the inverse images of the affine opens.
* `Scheme.AffineZariskiSite.le_basicOpen_iff`: a basic open of an affine open `U` lies below the
  basic open `D(f)` of `U` in the small affine Zariski site exactly when it is contained in it.
* `Scheme.Hom.affinePairCover`: for a morphism `g : X ⟶ Y`, the affine open cover
  of `X` by the spectra of the affine opens `V` of `X` lying over an affine open `U` of `Y`,
  indexed by the pairs `(V, U)` with `V ≤ g⁻¹ U`. The cover is locally directed for the
  product order, using the basic open refinement of Mathlib's `directedCover`.
* `Scheme.Hom.isOpenCover_affineTriple`: affine opens over affine pairs cover the source of
  two composable morphisms.
* `Scheme.Hom.exists_affinePair_le`: below two such pairs, every point of a common
  affine open lies in a smaller pair below both, in the order of the small affine Zariski sites.
* `Scheme.AffineZariskiSite.directedCover_pullback₁_trans_pullbackRestrictIsoRestrict_hom`: the
  transition map of `(directedCover X).pullback₁ q` along `U ⟶ V` is the inclusion
  `q⁻¹ U ⟶ q⁻¹ V`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open Scheme.AffineZariskiSite

universe u

/-- Restriction to the small affine Zariski site is an equivalence for sheaves of
commutative algebras under the structure sheaf. The inverse extends the sheaf and its
structure map to all opens. -/
noncomputable abbrev AlgebraicGeometry.Scheme.affineAlgebraSheafEquiv (X : Scheme.{u}) :
    Under X.sheaf ≌ Under ((sheafEquiv (X := X) (A := CommRingCat.{u})).inverse.obj X.sheaf) :=
  Under.postEquiv X.sheaf (sheafEquiv (X := X) (A := CommRingCat.{u})).symm

namespace AlgebraicGeometry.Scheme.AffineZariskiSite

/-- Restriction of functions along `V ≤ U` in the small affine Zariski site. -/
abbrev restrictHom {X : Scheme.{u}} {U V : X.AffineZariskiSite} (h : V ≤ U) :
    Γ(X, U.toOpens) ⟶ Γ(X, V.toOpens) :=
  X.presheaf.map (homOfLE (toOpens_mono h)).op

section SpecDiagram

variable (X : Scheme.{u})

/-- The spectra of the rings of functions on the affine opens of `X`. -/
noncomputable abbrev specDiagram : X.AffineZariskiSite ⥤ Scheme.{u} :=
  toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec

instance isOpenImmersion_specDiagram_map {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    IsOpenImmersion ((specDiagram X).map f) :=
  IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map (U := V.val) (V := U.val) V.property
    U.property _

instance isLocallyDirected_specDiagram : (specDiagram X ⋙ Scheme.forget).IsLocallyDirected :=
  -- By definition `specDiagram X` is the functor of the relative gluing data of the structure
  -- sheaf.
  Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin
    (d := relativeGluingData (X := X) (.of_isIso (𝟙 _)))

variable {X} in
/-- The image of the chart of a basic open `D(f)` of `U` in the chart `Spec Γ(X, U)` of `U` is
`D(f)`. -/
theorem opensRange_specDiagram_map (U : X.AffineZariskiSite) (f : Γ(X, U.toOpens)) :
    ((specDiagram X).map (homOfLE (U.basicOpen_le f))).opensRange = PrimeSpectrum.basicOpen f :=
  -- By definition `specDiagram X` is the functor of the relative gluing data of the structure
  -- sheaf, given by the identity of the presheaf of functions on the affine opens, which sends
  -- `f` to `f`.
  opensRange_relativeGluingData_map _ _ (.of_isIso (𝟙 _)) f

/-- The scheme glued from the spectra of the rings of functions on the affine opens of `X` is `X`.
This is Mathlib's `AlgebraicGeometry.Scheme.AffineZariskiSite.isColimitCocone`. -/
noncomputable def colimitSpecDiagramIso : colimit (specDiagram X) ≅ X :=
  (colimit.isColimit (specDiagram X)).coconePointUniqueUpToIso (isColimitCocone X)

variable {X} in
/-- On the chart of an affine open `U`, the isomorphism `colimitSpecDiagramIso` is the inclusion
`Spec Γ(X, U) ⟶ X`. -/
@[reassoc (attr := simp)]
theorem ι_colimitSpecDiagramIso_hom (U : X.AffineZariskiSite) :
    colimit.ι (specDiagram X) U ≫ (colimitSpecDiagramIso X).hom = U.property.fromSpec :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

end SpecDiagram

/-- The affine opens of `X` cover `X`, indexed by the small affine Zariski site. -/
theorem isOpenCover_toOpens (X : Scheme.{u}) :
    TopologicalSpace.IsOpenCover fun U : X.AffineZariskiSite ↦ U.toOpens := by
  simpa only [Scheme.Opens.opensRange_ι] using
    (directedCover X).isOpenCover_opensRange

/-- For `q : T ⟶ X`, morphisms from `T` are equal if they agree on the inverse images of the affine
opens of `X`. -/
lemma hom_ext_of_preimage {X T : Scheme.{u}} (q : T ⟶ X) {Z : Scheme.{u}} {f g : T ⟶ Z}
    (h : ∀ U : X.AffineZariskiSite, (q ⁻¹ᵁ U.toOpens).ι ≫ f = (q ⁻¹ᵁ U.toOpens).ι ≫ g) : f = g :=
  Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover (fun U : X.AffineZariskiSite ↦ q ⁻¹ᵁ U.toOpens)
    (q.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))) _ _ h

/-- For `q : T ⟶ X`, global functions on `T` are equal if they agree on the inverse images of the
affine opens of `X`. -/
lemma function_ext_of_preimage {X T : Scheme.{u}} (q : T ⟶ X) {s t : Γ(T, ⊤)}
    (h : ∀ U : X.AffineZariskiSite,
      T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U.toOpens ≤ ⊤)).op s =
        T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U.toOpens ≤ ⊤)).op t) : s = t := by
  refine T.IsSheaf.section_ext fun x _ ↦ ?_
  obtain ⟨U : X.AffineZariskiSite, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((q.iSup_preimage_eq_top (iSup_affineOpens_eq_top X)).ge (Set.mem_univ x))
  exact ⟨q ⁻¹ᵁ U.toOpens, le_top, hxU, h U⟩

/-- A basic open `W` of an affine open `U` lies below the basic open `D(f)` of `U` in the small
affine Zariski site exactly when it is contained in `D(f)`: it is then the basic open of `D(f)`
cut out by the restriction of its own equation. -/
theorem le_basicOpen_iff {X : Scheme.{u}} {U W : X.AffineZariskiSite} (hWU : W ≤ U)
    {f : Γ(X, U.toOpens)} : W ≤ U.basicOpen f ↔ W.toOpens ≤ X.basicOpen f := by
  refine ⟨fun h ↦ toOpens_mono h, fun hW ↦ ?_⟩
  obtain ⟨h, hh⟩ := hWU
  refine ⟨X.presheaf.map (homOfLE (toOpens_mono (U.basicOpen_le f))).op h, ?_⟩
  rw [Scheme.basicOpen_res, hh]
  exact inf_eq_right.2 hW

end AlgebraicGeometry.Scheme.AffineZariskiSite

namespace AlgebraicGeometry.Scheme.Hom

section AffinePair

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The affine opens `V` of `X` lying over an affine open `U` of `Y`, in the sense that
`V ≤ g⁻¹ U`, cover `X`; the cover is indexed by such pairs `(V, U)`. -/
theorem isOpenCover_affinePair :
    TopologicalSpace.IsOpenCover fun p : {p : X.AffineZariskiSite × Y.AffineZariskiSite //
      p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens} ↦ p.val.1.toOpens :=
  .mk <| (iSup_range' (fun V ↦ V) _).symm.trans
    g.isBasis_range_affineOpens_le_preimage.isOpenCover

/-- For two composable morphisms, affine opens lying over an affine pair cover the source. -/
theorem isOpenCover_affineTriple {Z : Scheme.{u}} (f : Y ⟶ Z) :
    TopologicalSpace.IsOpenCover fun p : {p : X.affineOpens × Y.affineOpens × Z.affineOpens //
      p.1.val ≤ g ⁻¹ᵁ p.2.1.val ∧ p.2.1.val ≤ f ⁻¹ᵁ p.2.2.val} ↦ p.val.1.val := by
  have cover := X.isBasis_affineOpens.isOpenCover_mem_and_le
    (f.isOpenCover_affinePair.comap g.base.hom)
  refine .mk (top_unique (cover.iSup_eq_top.symm.le.trans (iSup_le ?_)))
  rintro ⟨⟨W, ⟨⟨V, U⟩, h⟩⟩, hW, k⟩
  exact le_iSup_of_le ⟨(⟨W, hW⟩, V, U), k, h⟩ le_rfl

/-- The affine open cover of `X` by the spectra `Spec Γ(X, V)` of the affine opens `V` of `X`
lying over an affine open `U` of `Y`, indexed by the pairs `(V, U)` with `V ≤ g⁻¹ U`. -/
@[expose]
noncomputable def affinePairCover : X.AffineOpenCover :=
  _root_.AlgebraicGeometry.Scheme.AffineOpenCover.ofIsOpenCover _ (isOpenCover_affinePair g)
    fun p ↦ p.val.1.property

/-- The member of `affinePairCover g` over a pair `(V, U)` is the spectrum of `Γ(X, V)`. -/
@[simp]
theorem affinePairCover_X
    (p : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens}) :
    (affinePairCover g).X p = Γ(X, p.val.1.toOpens) :=
  rfl

/-- The member of `affinePairCover g` over a pair `(V, U)` maps to `X` by the canonical open
immersion `Spec Γ(X, V) ⟶ X`. -/
@[simp]
theorem affinePairCover_f
    (p : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens}) :
    (affinePairCover g).f p = p.val.1.property.fromSpec :=
  rfl

/-- The maps of the open cover associated to the affine pairs are the canonical
immersions from the spectra of sections on the source opens. -/
theorem affinePairCover_openCover_f :
    g.affinePairCover.openCover.f = fun i ↦ i.val.1.property.fromSpec :=
  -- Rewriting the whole family also identifies the maps under dependent gluing binders.
  funext fun i ↦ (Scheme.AffineOpenCover.openCover_f g.affinePairCover i).trans
    (g.affinePairCover_f i)

/-- **Refinement of affine pairs.** Let `i = (Vᵢ, Uᵢ)` and `j = (Vⱼ, Uⱼ)` be affine pairs, and `k`
an affine open of `X` below both `Vᵢ` and `Vⱼ` in the small affine Zariski site. Every point of `k`
lies in an affine pair `l` whose affine open of `X` is below `k`, and which is below both `i`
and `j`; here `l` consists of basic opens of `k` and of `Uᵢ`. -/
theorem exists_affinePair_le
    {i j : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens}}
    {k : X.AffineZariskiSite} (hki : k ≤ i.val.1) (hkj : k ≤ j.val.1) {x : X}
    (hx : x ∈ k.toOpens) :
    ∃ l : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens},
      x ∈ l.val.1.toOpens ∧ l.val.1 ≤ k ∧ l ≤ i ∧ l ≤ j := by
  obtain ⟨a, b, e, hxa⟩ := exists_basicOpen_le_affine_inter i.val.2.property j.val.2.property (g x)
    ⟨i.property (toOpens_mono hki hx), j.property (toOpens_mono hkj hx)⟩
  obtain ⟨h, hh, hxh⟩ := k.property.exists_basicOpen_le
    (V := g ⁻¹ᵁ (i.val.2.basicOpen a).toOpens) ⟨x, hxa⟩ hx
  exact ⟨⟨(k.basicOpen h, i.val.2.basicOpen a), hh⟩, hxh, k.basicOpen_le h,
    ⟨(k.basicOpen_le h).trans hki, i.val.2.basicOpen_le a⟩,
    ⟨(k.basicOpen_le h).trans hkj, b, e.symm⟩⟩

/-- A point common to two affine pairs lies in a simultaneous refinement in the
two small affine Zariski sites. -/
theorem exists_affinePair_le_of_mem
    {i j : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens}}
    {x : X} (hi : x ∈ i.val.1.toOpens) (hj : x ∈ j.val.1.toOpens) :
    ∃ l : {p : X.AffineZariskiSite × Y.AffineZariskiSite // p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens},
      x ∈ l.val.1.toOpens ∧ l ≤ i ∧ l ≤ j := by
  obtain ⟨s, t, e, hs⟩ := exists_basicOpen_le_affine_inter
    i.val.1.property j.val.1.property x ⟨hi, hj⟩
  obtain ⟨l, hl, -, hli, hlj⟩ := g.exists_affinePair_le (i := i) (j := j)
    (i.val.1.basicOpen_le s) ⟨t, e.symm⟩ hs
  exact ⟨l, hl, hli, hlj⟩

/-- The order on affine pairs is the product order of the two small affine sites. -/
instance : Preorder g.affinePairCover.openCover.I₀ :=
  inferInstanceAs (Preorder {p : X.AffineZariskiSite × Y.AffineZariskiSite //
    p.1.toOpens ≤ g ⁻¹ᵁ p.2.toOpens})

/-- An affine pair refines another exactly when both opens refine the corresponding
opens in their small affine Zariski sites. -/
theorem affinePairCover_le_iff {i j : g.affinePairCover.openCover.I₀} :
    i ≤ j ↔ i.val.1 ≤ j.val.1 ∧ i.val.2 ≤ j.val.2 :=
  Iff.rfl

/-- Every point in an overlap of affine pairs lies in a simultaneous refinement.

The basic open refinement follows Mathlib's `Scheme.AffineZariskiSite.directedCover`.
The transition maps and the final pullback argument adapt Mathlib's
`Scheme.Cover.LocallyDirected.ofIsBasisOpensRange`. -/
noncomputable instance : g.affinePairCover.openCover.LocallyDirected where
  trans {i j} h := IsOpenImmersion.lift (g.affinePairCover.openCover.f j)
    (g.affinePairCover.openCover.f i) (by
      rw [g.affinePairCover_openCover_f]
      have hij := g.affinePairCover_le_iff.mp (leOfHom h)
      exact i.val.1.property.range_fromSpec.le.trans
        (Set.Subset.trans (toOpens_mono hij.1) j.val.1.property.range_fromSpec.ge))
  trans_id i := by rw [← cancel_mono (g.affinePairCover.openCover.f i)]; simp
  trans_comp _ _ := by rw [← cancel_mono (g.affinePairCover.openCover.f _)]; simp
  w _ := IsOpenImmersion.lift_fac _ _ _
  directed {i j} x := by
    let 𝒰 := g.affinePairCover.openCover
    let a := (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) x
    have ha : a ∈ Set.range (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) := ⟨x, rfl⟩
    rw [IsOpenImmersion.range_pullback_to_base_of_left, g.affinePairCover_openCover_f] at ha
    obtain ⟨l, hl, hli, hlj⟩ := g.exists_affinePair_le_of_mem (i := i) (j := j)
      (i.val.1.property.range_fromSpec.le ha.1) (j.val.1.property.range_fromSpec.le ha.2)
    have hmem : a ∈ Set.range (𝒰.f l) := by
      rw [g.affinePairCover_openCover_f]
      exact l.val.1.property.range_fromSpec.ge hl
    obtain ⟨y, hy⟩ := hmem
    refine ⟨l, homOfLE hli, homOfLE hlj, y, ?_⟩
    apply (pullback.fst (g.affinePairCover.openCover.f i) (g.affinePairCover.openCover.f j) ≫
      g.affinePairCover.openCover.f i).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, IsOpenImmersion.lift_fac]
    exact hy

end AffinePair

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Scheme.AffineZariskiSite

variable {X T : Scheme.{u}} (q : T ⟶ X)

/-- Under the identification of the members of the pulled-back directed affine cover with inverse
images of affine opens, its transition map along `U ⟶ V` is the inclusion `q⁻¹ U ⟶ q⁻¹ V`.

Up to moving the isomorphism `pullbackRestrictIsoRestrict q U.toOpens` to the other side, this is
the transition fact proved inline, in a `have`, in Mathlib's
`AlgebraicGeometry.Scheme.Hom.toNormalization` (`Mathlib/AlgebraicGeometry/Normalization.lean`),
stated here as a named lemma. -/
@[reassoc]
theorem directedCover_pullback₁_trans_pullbackRestrictIsoRestrict_hom
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    Scheme.Cover.trans ((directedCover X).pullback₁ q) i ≫
        (pullbackRestrictIsoRestrict q V.toOpens).hom =
      (pullbackRestrictIsoRestrict q U.toOpens).hom ≫
        T.homOfLE (q.preimage_mono (toOpens_mono i.le)) := by
  -- The transition maps of the pulled-back cover are indexed by its own index type; `change`
  -- presents the transition as the underlying map of pullbacks so that rewriting is type-correct.
  change pullback.map q U.toOpens.ι q V.toOpens.ι (𝟙 _) (X.homOfLE (toOpens_mono i.le)) (𝟙 _)
    (by simp) (by simp) ≫ _ = _
  rw [← cancel_mono (q ⁻¹ᵁ V.toOpens).ι]
  simp

end TauCeti.AlgebraicGeometry.Scheme.AffineZariskiSite
