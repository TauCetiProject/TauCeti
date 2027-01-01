/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Analytic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Descent
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Gluing
import TauCeti.Topology.Category.TopCat.CyclicQuotient

/-!
# The quotient of a pre-adic space by an automorphism

Let `φ` be an automorphism of a pre-adic space `X`, and suppose that every point of `X` lies in a
wandering open, one disjoint from its images under the positive iterates of `φ`. Equivalently, the
non-wandering set of `φ` is empty; then the powers of `φ` act freely. This file makes the quotient
of `X` by `φ` a pre-adic space, when `X` is sheafy.

The quotient `q : X ⟶ Z` is first formed in presheafed spaces of complete separated topological
rings: `Z` is any coequalizer of the identity and `φ` there, and the constructions take that colimit
property as an argument. Wandering opens are charts of `Z`
(`AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`), so `q`
induces isomorphisms on stalks. The powers of `φ` preserve the stalk valuations and act
transitively on the fibres of `q`, so the valuations descend, and `TauCeti.PreAdicSpace.descend`
gives the pre-adic structure on `Z`. The result is again sheafy, and it is the coequalizer of the
identity and `φ` in the category `𝒱^pre` of pre-adic spaces. If `X` is an adic space, so is the
quotient, and it is the coequalizer in the category `(Adic)` of adic spaces too.

The main examples are the adic Fargues–Fontaine curves `𝒴 / φ^ℤ`
(`TauCeti.FarguesFontaine.spaXPreAdicSpace`, `TauCeti.FarguesFontaine.ramifiedSpaXPreAdicSpace`).

## Main definitions

* `TauCeti.PreAdicSpace.cyclicQuotient`: the quotient of `X` by `φ`, as a pre-adic space.
* `TauCeti.PreAdicSpace.toCyclicQuotient`: the projection `X ⟶ cyclicQuotient`.
* `TauCeti.PreAdicSpace.cyclicQuotientDesc`: the morphism out of the quotient given by a
  `φ`-invariant morphism out of `X`.
* `TauCeti.PreAdicSpace.isColimitCyclicQuotientCofork`: the quotient is the coequalizer of the
  identity and `φ` in `𝒱^pre`.
* `TauCeti.PreAdicSpace.toCyclicQuotientAdicHom` and
  `TauCeti.PreAdicSpace.isColimitCyclicQuotientAdicCofork`: the projection as a morphism of adic
  spaces when `X` is an adic space, and the quotient as the coequalizer of the identity and `φ` in
  `(Adic)`.
* `TauCeti.PreAdicSpace.ringSheafedSpaceIso`: `φ` as an automorphism of ringed spaces.
* `TauCeti.PreAdicSpace.toCyclicQuotientRingSheafedSpaceHom` and
  `TauCeti.PreAdicSpace.isColimitToCyclicQuotientRingSheafedSpaceHomCofork`: the projection as a
  morphism of ringed spaces, which is again a coequalizer of the identity and `φ`.

## Main results

* `TauCeti.PreAdicSpace.toCyclicQuotient_base_eq_iff`: the points of the quotient are the orbits of
  the integer powers of `φ`.
* `TauCeti.PreAdicSpace.isSheafy_cyclicQuotient`: the quotient is sheafy.
* `TauCeti.PreAdicSpace.isOpenImmersion_ofRestrict_comp_toCyclicQuotient`: wandering opens are
  charts of the quotient.
* `TauCeti.PreAdicSpace.exists_isWanderingOpen_toCyclicQuotient_base_eq`: these charts cover the
  quotient.
* `TauCeti.PreAdicSpace.isLocallyAffinoid_cyclicQuotient`,
  `TauCeti.PreAdicSpace.isAdic_cyclicQuotient`: the quotient of a locally affinoid space is locally
  affinoid, and that of an adic space is an adic space.
* `TauCeti.PreAdicSpace.preimage_analyticPoints_toCyclicQuotient`: a point is analytic exactly when
  its image in the quotient is. So all points of the quotient are analytic exactly when all points
  of `X` are (`TauCeti.PreAdicSpace.analyticPoints_cyclicQuotient_eq_univ_iff`).

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.1, for the category `𝒱^pre`.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace TauCeti.PreAdicSpace

universe u

variable {X : PreAdicSpace.{u}} {φ : X ⟶ X} [IsIso φ]
  {Z : PresheafedSpace CompleteSeparatedTopCommRingCat.{u}} {q : X.toPresheafedSpace ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q = φ.toHom ≫ q} (hq : IsColimit (Cofork.ofπ q w))

/-- The homeomorphism underlying the automorphism `φ`. Its underlying function is `φ.base` by
definition, so `rfl` proves the hypothesis `he` of the results on presheafed spaces
and on topological spaces. -/
private abbrev homeo (φ : X ⟶ X) [IsIso φ] : X ≃ₜ X :=
  TopCat.homeoOfIso (asIso φ.toHom.base)

/-! ### Automorphisms as automorphisms of ringed spaces -/

/-- An automorphism `φ` of a sheafy pre-adic space as an automorphism of the underlying ringed
space: the topology on sections is forgotten. -/
abbrev ringSheafedSpaceIso (φ : X ⟶ X) [IsIso φ] (hX : isSheafy X) :
    SheafyPreAdicSpace.forgetToRingSheafedSpace.obj ⟨X, hX⟩ ≅
      SheafyPreAdicSpace.forgetToRingSheafedSpace.obj ⟨X, hX⟩ :=
  SheafyPreAdicSpace.forgetToRingSheafedSpace.mapIso (ObjectProperty.isoMk _ (asIso φ))

/-- The morphism of presheafed spaces of rings underlying `ringSheafedSpaceIso φ` is `φ`, with the
topology on sections forgotten. -/
theorem ringSheafedSpaceIso_hom_hom (hX : isSheafy X) :
    (ringSheafedSpaceIso φ hX).hom.hom = toRingPresheafedSpaceHom φ.toHom :=
  -- `forgetToRingSheafedSpace` is `toRingPresheafedSpaceHom` on morphisms, by definition
  (rfl)

/-- On points, `ringSheafedSpaceIso φ` is `φ`. -/
theorem ringSheafedSpaceIso_hom_hom_base (hX : isSheafy X) :
    (ringSheafedSpaceIso φ hX).hom.hom.base = φ.base := by
  rw [ringSheafedSpaceIso_hom_hom, Functor.mapPresheaf_map_f]

/-! ### Charts and stalks of the presheafed quotient -/

include hq

/-- **Wandering opens are charts of the presheafed quotient**: if `X` is sheafy and `V` is a
wandering open, then `V ⟶ X ⟶ Z` is an open immersion of presheafed spaces. -/
theorem isOpenImmersion_ofRestrict_comp_of_isWanderingOpen (hX : isSheafy X) {V : Opens X}
    (hV : IsWanderingOpen φ.base V) :
    PresheafedSpace.IsOpenImmersion ((X.ofRestrict V.isOpenEmbedding).toHom ≫ q) :=
  PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen hq hX (e := homeo φ) rfl hV

/-- **The projection onto the presheafed quotient induces an isomorphism on the stalk at every
wandering point**, if `X` is sheafy. -/
theorem isIso_stalkMap_of_notMem_nonwanderingSet (hX : isSheafy X) {x : X}
    (hx : x ∉ nonwanderingSet φ.base) :
    IsIso ((toRingPresheafedSpaceHom q).stalkMap x) := by
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp hx
  lift V to Opens X using hV.isOpen
  let o := X.ofRestrict V.isOpenEmbedding
  let x' : X.restrict V.isOpenEmbedding := ⟨x, hx⟩
  have := isOpenImmersion_ofRestrict_comp_of_isWanderingOpen hq hX hV
  -- the open immersion `V → Z` stays one after forgetting the topology on sections
  have : PresheafedSpace.IsOpenImmersion
      (toRingPresheafedSpaceHom o.toHom ≫ toRingPresheafedSpaceHom q) :=
    Functor.map_comp (TopCommRingCat.isCompleteSeparated.ι ⋙
      forget₂ TopCommRingCat CommRingCat).mapPresheaf o.toHom q ▸
      PresheafedSpace.IsOpenImmersion.mapPresheaf_map _ (o.toHom ≫ q) (H := this)
  have : IsIso ((toRingPresheafedSpaceHom o.toHom).stalkMap x') :=
    Hom.stalkMap_def o x' ▸ IsOpenImmersion.isIso_stalkMap (X.ofRestrict _) x'
  exact PresheafedSpace.isIso_stalkMap_of_isOpenImmersion_comp
    (toRingPresheafedSpaceHom o.toHom) (toRingPresheafedSpaceHom q) x'

/-- Two points of `X` with the same image in the quotient are related by a morphism of pre-adic
spaces over the quotient, a power of `φ`. -/
private theorem exists_hom_base_eq {x x' : X} (h : q.base x = q.base x') :
    ∃ g : X ⟶ X, g.toHom ≫ q = q ∧ g.base x' = x := by
  obtain ⟨n, hn⟩ :=
    (TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient
      (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) (e := homeo φ) rfl).mp h
  let γ : Aut X := .of (asIso φ)
  -- the underlying morphism of `φ ^ n` is the power of the underlying morphism of `φ`
  have hγ : forgetToPresheafedSpace.mapAut X (γ ^ n) = forgetToPresheafedSpace.mapAut X γ ^ n :=
    map_zpow _ _ _
  refine ⟨(γ ^ n).asIso.hom, ?_, ?_⟩
  · exact (congr(($hγ).asIso.hom ≫ q)).trans
      ((forgetToPresheafedSpace.mapAut X γ).zpow_asIso_hom_comp_eq
        (w.symm.trans (Category.id_comp q)) n)
  · exact ((congr(($hγ).asIso.hom.base x')).trans (congrFun
      ((forgetToPresheafedSpace.mapAut X γ).coe_base_zpow (e := homeo φ) rfl n) x')).trans hn

/-- Two points of `X` with the same image in the quotient induce the same valuation on the stalk of
the quotient: the compatibility hypothesis of `PreAdicSpace.descend`. -/
private theorem comap_stalkMap_eq (x x' : X) (h : q.base x = q.base x') :
    ValuationSpectrum.comap ((toRingPresheafedSpaceHom q).stalkMap x').hom (X.stalkValuation x') =
      ValuationSpectrum.comap (eqToHom (congrArg
        ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj
          Z).presheaf.stalk h.symm)).hom
        (ValuationSpectrum.comap ((toRingPresheafedSpaceHom q).stalkMap x).hom
          (X.stalkValuation x)) := by
  obtain ⟨g, hg, rfl⟩ := exists_hom_base_eq hq h
  exact comap_stalkMap_base_eq_of_comp_eq (X := fun _ : Unit ↦ X) (π := fun _ ↦ q)
    (i := ()) (j := ()) g (𝟙 X) (hg.trans (Category.id_comp q).symm) x' h

variable (hX : isSheafy X) (hφ : nonwanderingSet φ.base = ∅)

/-! ### The quotient -/

-- The pre-adic space is exposed, as `descend` is: its points must be points of `Z` for the
-- projection and the charts on wandering opens to be stated.
@[expose] public section Defs

/-- **The quotient of a pre-adic space by an automorphism.** For a sheafy pre-adic space `X` with an
automorphism `φ` without non-wandering points, and a coequalizer `q : X ⟶ Z` of the identity and
`φ` in presheafed spaces, this is `Z` with the valuation at `q x` descended from that of `X` at
`x`. -/
def cyclicQuotient : PreAdicSpace.{u} :=
  descend (fun _ : Unit ↦ X) (fun _ ↦ q)
    (fun z ↦ ⟨(), (TopCat.isQuotientMap_of_isColimit_cofork _
      (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq)).surjective z⟩)
    fun _ x ↦ isIso_stalkMap_of_notMem_nonwanderingSet hq hX (hφ ▸ Set.notMem_empty x)

end Defs

/-- The presheafed space underlying the quotient is the given coequalizer `Z`. -/
@[simp]
theorem cyclicQuotient_toPresheafedSpace : (cyclicQuotient hq hX hφ).toPresheafedSpace = Z :=
  (rfl)

-- The projection is exposed, as `toDescend` is: its underlying morphism must be definitionally `q`
-- for sections of its direct image sheaf to be compared with sections over preimages under `q`.
/-- **The projection onto the quotient of a pre-adic space by an automorphism.** -/
@[expose] def toCyclicQuotient : X ⟶ cyclicQuotient hq hX hφ :=
  toDescend (X := fun _ : Unit ↦ X) (π := fun _ ↦ q) _ _
    (by exact fun _ _ ↦ comap_stalkMap_eq hq) ()

/-- The morphism of presheafed spaces underlying the projection is `q`. -/
@[simp]
theorem toCyclicQuotient_toHom : (toCyclicQuotient hq hX hφ).toHom = q :=
  toDescend_toHom (X := fun _ : Unit ↦ X) (π := fun _ ↦ q) ..

/-- The projection onto the quotient is an open quotient map. -/
theorem isOpenQuotientMap_toCyclicQuotient_base :
    IsOpenQuotientMap (toCyclicQuotient hq hX hφ).base := by
  rw [congrArg PresheafedSpace.Hom.base (toCyclicQuotient_toHom hq hX hφ)]
  exact TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) (e := homeo φ) rfl

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient exactly when an integer power of `φ` carries one to the other. -/
theorem toCyclicQuotient_base_eq_iff {e : X ≃ₜ X} (he : ⇑φ.base = e) {x y : X} :
    (toCyclicQuotient hq hX hφ).base x = (toCyclicQuotient hq hX hφ).base y ↔
      ∃ n : ℤ, (e ^ n) y = x := by
  rw [congrArg PresheafedSpace.Hom.base (toCyclicQuotient_toHom hq hX hφ)]
  exact TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) w hq) he

/-- **The quotient of a sheafy pre-adic space by an automorphism is sheafy.** -/
theorem isSheafy_cyclicQuotient : isSheafy (cyclicQuotient hq hX hφ) :=
  PresheafedSpace.isSheaf_of_isColimit _ (by rintro ⟨_ | _⟩ <;> exact hX) hq

/-- The projection onto the quotient by `φ` is invariant under `φ`. -/
@[reassoc (attr := simp)]
theorem comp_toCyclicQuotient :
    φ ≫ toCyclicQuotient hq hX hφ = toCyclicQuotient hq hX hφ :=
  Hom.ext' (by
    rw [comp_toHom, toCyclicQuotient_toHom]
    exact w.symm.trans (Category.id_comp q))

/-- **Wandering opens are charts of the quotient**: if `V` is a wandering open of `X`, then `V ⟶ X`
followed by the projection is an open immersion of pre-adic spaces. -/
theorem isOpenImmersion_ofRestrict_comp_toCyclicQuotient {V : Opens X}
    (hV : IsWanderingOpen φ.base V) :
    IsOpenImmersion (X.ofRestrict V.isOpenEmbedding ≫ toCyclicQuotient hq hX hφ) := by
  rw [IsOpenImmersion, comp_toHom, toCyclicQuotient_toHom]
  exact isOpenImmersion_ofRestrict_comp_of_isWanderingOpen hq hX hV

/-- **The charts on wandering opens cover the quotient.** -/
theorem exists_isWanderingOpen_toCyclicQuotient_base_eq (z : cyclicQuotient hq hX hφ) :
    ∃ V : Opens X, IsWanderingOpen φ.base V ∧ ∃ x ∈ V, (toCyclicQuotient hq hX hφ).base x = z := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_toCyclicQuotient_base hq hX hφ).surjective z
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  exact ⟨⟨V, hV.isOpen⟩, hV, x, hx, rfl⟩

/-- **The quotient of a locally affinoid space is locally affinoid.** -/
theorem isLocallyAffinoid_cyclicQuotient (hX' : isLocallyAffinoid X) :
    isLocallyAffinoid (cyclicQuotient hq hX hφ) := by
  -- the quotient is covered by the charts on wandering opens, which by definition send `⟨x, hx⟩` to
  -- the image of `x`
  choose V hV x hx hbase using exists_isWanderingOpen_toCyclicQuotient_base_eq hq hX hφ
  have := fun z ↦ isOpenImmersion_ofRestrict_comp_toCyclicQuotient hq hX hφ (hV z)
  exact isLocallyAffinoid_of_jointly_surjective
    (fun z ↦ X.ofRestrict (V z).isOpenEmbedding ≫ toCyclicQuotient hq hX hφ)
    (fun z ↦ isLocallyAffinoid_restrict (V z).isOpenEmbedding hX')
    fun z ↦ ⟨z, ⟨x z, hx z⟩, hbase z⟩

/-- **The quotient of an adic space is an adic space.** -/
theorem isAdic_cyclicQuotient (hX' : isLocallyAffinoid X) :
    isAdic (cyclicQuotient hq hX hφ) :=
  isAdic_iff.mpr ⟨isSheafy_cyclicQuotient hq hX hφ, isLocallyAffinoid_cyclicQuotient hq hX hφ hX'⟩

/-- **A point of `X` is analytic exactly when its image in the quotient is.** -/
-- Not `simp`: `toCyclicQuotient_toHom` already simplifies the underlying morphism to `q`.
theorem preimage_analyticPoints_toCyclicQuotient :
    (toCyclicQuotient hq hX hφ).base ⁻¹' (cyclicQuotient hq hX hφ).analyticPoints =
      X.analyticPoints := by
  ext x
  -- both spaces agree near `x` with a chart on a wandering open
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  lift V to Opens X using hV.isOpen
  have := isOpenImmersion_ofRestrict_comp_toCyclicQuotient hq hX hφ hV
  -- by definition, `⟨x, hx⟩` is sent to `x` in `X` and to the image of `x` in the quotient
  exact Set.ext_iff.mp ((preimage_analyticPoints_of_isOpenImmersion
    (X.ofRestrict V.isOpenEmbedding ≫ toCyclicQuotient hq hX hφ)).trans
      (preimage_analyticPoints_of_isOpenImmersion (X.ofRestrict V.isOpenEmbedding)).symm) ⟨x, hx⟩

/-- **All points of the quotient are analytic exactly when all points of `X` are.** -/
theorem analyticPoints_cyclicQuotient_eq_univ_iff :
    (cyclicQuotient hq hX hφ).analyticPoints = Set.univ ↔ X.analyticPoints = Set.univ := by
  rw [← preimage_analyticPoints_toCyclicQuotient hq hX hφ, Set.preimage_eq_univ_iff,
    (isOpenQuotientMap_toCyclicQuotient_base hq hX hφ).surjective.range_eq, Set.univ_subset_iff]

/-! ### The quotient as a ringed space -/

/-- The projection onto the quotient, as a morphism of sheafed spaces of rings: the topology on
sections is forgotten. -/
abbrev toCyclicQuotientRingSheafedSpaceHom :
    SheafyPreAdicSpace.forgetToRingSheafedSpace.obj ⟨X, hX⟩ ⟶
      SheafyPreAdicSpace.forgetToRingSheafedSpace.obj
        ⟨cyclicQuotient hq hX hφ, isSheafy_cyclicQuotient hq hX hφ⟩ :=
  SheafyPreAdicSpace.forgetToRingSheafedSpace.map (ObjectProperty.homMk (toCyclicQuotient hq hX hφ))

/-- The morphism of presheafed spaces of rings underlying `toCyclicQuotientRingSheafedSpaceHom` is
`q`, with the topology on sections forgotten. -/
theorem toCyclicQuotientRingSheafedSpaceHom_hom :
    (toCyclicQuotientRingSheafedSpaceHom hq hX hφ).hom = toRingPresheafedSpaceHom q :=
  -- `forgetToRingSheafedSpace` is `toRingPresheafedSpaceHom` on morphisms, by definition
  congrArg (toRingPresheafedSpaceHom (X := X)) (toCyclicQuotient_toHom hq hX hφ)

/-- On points, the projection onto the quotient as a morphism of ringed spaces is `q`. -/
theorem toCyclicQuotientRingSheafedSpaceHom_hom_base :
    (toCyclicQuotientRingSheafedSpaceHom hq hX hφ).hom.base = q.base := by
  rw [toCyclicQuotientRingSheafedSpaceHom_hom, Functor.mapPresheaf_map_f]

/-- **The projection onto the quotient by `φ`, as a morphism of ringed spaces, is `φ`-invariant**,
in the form in which `SheafedSpace.pushforwardSheafEnd` and coforks take it. -/
theorem toCyclicQuotientRingSheafedSpaceHom_condition :
    𝟙 _ ≫ (toCyclicQuotientRingSheafedSpaceHom hq hX hφ).hom =
      (ringSheafedSpaceIso φ hX).hom.hom ≫ (toCyclicQuotientRingSheafedSpaceHom hq hX hφ).hom := by
  rw [ringSheafedSpaceIso_hom_hom]
  -- on underlying presheafed spaces of rings, `forgetToRingSheafedSpace` is by definition the
  -- functor `mapPresheaf` that forgets the topology on sections
  exact (Category.id_comp _).trans <|
    (congrArg (fun f : X ⟶ cyclicQuotient hq hX hφ ↦ toRingPresheafedSpaceHom f.toHom)
      (comp_toCyclicQuotient hq hX hφ).symm).trans <|
      Functor.map_comp (TopCommRingCat.isCompleteSeparated.ι ⋙
        forget₂ TopCommRingCat CommRingCat).mapPresheaf φ.toHom (toCyclicQuotient hq hX hφ).toHom

/-- The projection onto the quotient by `φ`, as a morphism of ringed spaces, is `φ`-invariant. -/
@[reassoc]
theorem ringSheafedSpaceIso_hom_comp_toCyclicQuotientRingSheafedSpaceHom :
    (ringSheafedSpaceIso φ hX).hom ≫ toCyclicQuotientRingSheafedSpaceHom hq hX hφ =
      toCyclicQuotientRingSheafedSpaceHom hq hX hφ :=
  InducedCategory.hom_ext <|
    (toCyclicQuotientRingSheafedSpaceHom_condition hq hX hφ).symm.trans (Category.id_comp _)

/-- **The quotient of a pre-adic space by an automorphism is a quotient of ringed spaces**: after
forgetting the topology on sections it is still the coequalizer of the identity and the
automorphism in presheafed spaces of rings. -/
def isColimitToCyclicQuotientRingSheafedSpaceHomCofork :
    IsColimit (Cofork.ofπ _ (toCyclicQuotientRingSheafedSpaceHom_condition hq hX hφ)) :=
  -- on morphisms `forgetToRingSheafedSpace` is by definition the functor `mapPresheaf` that forgets
  -- the topology on sections (`ringSheafedSpaceIso_hom_hom`), and this functor sends `𝟙 X` to `𝟙 _`
  -- by definition, as the forgetful functor on rings does
  (PresheafedSpace.isColimitCoforkMapPresheaf hq (TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ TopCommRingCat CommRingCat)).ofIsoColimit (Cofork.ext (Iso.refl _)
      ((Category.comp_id _).trans (toCyclicQuotientRingSheafedSpaceHom_hom hq hX hφ).symm))

/-! ### The universal property -/

/-- **The quotient of a pre-adic space by an automorphism is a coequalizer in `𝒱^pre`**, of the
identity and the automorphism. -/
def isColimitCyclicQuotientCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 X) (g := φ) (toCyclicQuotient hq hX hφ)
      ((Category.id_comp _).trans (comp_toCyclicQuotient hq hX hφ).symm)) :=
  isColimitOfIsColimitForgetToPresheafedSpace _
    (fun z ↦ ⟨.one, (isOpenQuotientMap_toCyclicQuotient_base hq hX hφ).surjective z⟩)
    ((isColimitMapCoconeCoforkEquiv forgetToPresheafedSpace _).symm
      (hq.ofIsoColimit (Cofork.ext (Iso.refl _)
        ((Category.comp_id _).trans (toCyclicQuotient_toHom hq hX hφ).symm))))

variable {W : PreAdicSpace.{u}}

/-- **Morphisms out of the quotient.** A morphism `g : X ⟶ W` of pre-adic spaces with `φ ≫ g = g`
factors through the projection onto the quotient of `X` by `φ`
(`toCyclicQuotient_comp_cyclicQuotientDesc`), and uniquely so (`cyclicQuotient_hom_ext`). -/
def cyclicQuotientDesc (g : X ⟶ W) (hg : φ ≫ g = g) : cyclicQuotient hq hX hφ ⟶ W :=
  Cofork.IsColimit.desc (isColimitCyclicQuotientCofork hq hX hφ) g
    ((Category.id_comp _).trans hg.symm)

/-- A `φ`-invariant morphism factors through the projection onto the quotient by `φ`. -/
@[reassoc (attr := simp)]
theorem toCyclicQuotient_comp_cyclicQuotientDesc (g : X ⟶ W) (hg : φ ≫ g = g) :
    toCyclicQuotient hq hX hφ ≫ cyclicQuotientDesc hq hX hφ g hg = g :=
  Cofork.IsColimit.π_desc' (isColimitCyclicQuotientCofork hq hX hφ) g _

/-- The morphism of presheafed spaces underlying `cyclicQuotientDesc` is the one given by the
universal property of the quotient in presheafed spaces. -/
@[simp]
theorem cyclicQuotientDesc_toHom (g : X ⟶ W) (hg : φ ≫ g = g) :
    (cyclicQuotientDesc hq hX hφ g hg).toHom = Cofork.IsColimit.desc hq g.toHom
      ((Category.id_comp _).trans (congrArg Hom.toHom hg).symm) := by
  refine Cofork.IsColimit.hom_ext hq ?_
  have h := congrArg Hom.toHom (toCyclicQuotient_comp_cyclicQuotientDesc hq hX hφ g hg)
  rw [comp_toHom, toCyclicQuotient_toHom] at h
  exact h.trans (Cofork.IsColimit.π_desc' hq _ _).symm

variable {hq hX hφ} in
/-- **Morphisms of pre-adic spaces out of the quotient are determined by their composites with the
projection.** -/
theorem cyclicQuotient_hom_ext {m₁ m₂ : cyclicQuotient hq hX hφ ⟶ W}
    (h : toCyclicQuotient hq hX hφ ≫ m₁ = toCyclicQuotient hq hX hφ ≫ m₂) : m₁ = m₂ :=
  Cofork.IsColimit.hom_ext (isColimitCyclicQuotientCofork hq hX hφ) h

instance : Epi (toCyclicQuotient hq hX hφ) :=
  Cofork.IsColimit.epi (isColimitCyclicQuotientCofork hq hX hφ)

/-! ### The quotient in `(Adic)` -/

variable (hX' : isLocallyAffinoid X)

/-- **The projection onto the quotient of an adic space by an automorphism**, as a morphism of adic
spaces: the morphism `toCyclicQuotient` of pre-adic spaces, read in the full subcategory
`(Adic)`. -/
def toCyclicQuotientAdicHom :
    (⟨X, isAdic_iff.mpr ⟨hX, hX'⟩⟩ : AdicSpace.{u}) ⟶
      ⟨cyclicQuotient hq hX hφ, isAdic_cyclicQuotient hq hX hφ hX'⟩ :=
  ObjectProperty.homMk (toCyclicQuotient hq hX hφ)

/-- The morphism of pre-adic spaces underlying the projection of adic spaces is
`toCyclicQuotient`. -/
@[simp]
theorem toCyclicQuotientAdicHom_hom :
    (toCyclicQuotientAdicHom hq hX hφ hX').hom = toCyclicQuotient hq hX hφ :=
  (rfl)

/-- The projection onto the quotient by `φ`, as a morphism of adic spaces, is invariant under
`φ`. -/
@[reassoc (attr := simp)]
theorem homMk_comp_toCyclicQuotientAdicHom :
    ObjectProperty.homMk φ ≫ toCyclicQuotientAdicHom hq hX hφ hX' =
      toCyclicQuotientAdicHom hq hX hφ hX' :=
  ObjectProperty.hom_ext _ <| by
    rw [ObjectProperty.FullSubcategory.comp_hom, toCyclicQuotientAdicHom_hom]
    exact comp_toCyclicQuotient hq hX hφ

/-- **The quotient of an adic space by an automorphism is a coequalizer in `(Adic)`**, of the
identity and the automorphism. The analogue in `𝒱^pre` is `isColimitCyclicQuotientCofork`. -/
def isColimitCyclicQuotientAdicCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := ObjectProperty.homMk φ)
      (toCyclicQuotientAdicHom hq hX hφ hX')
      ((Category.id_comp _).trans (homMk_comp_toCyclicQuotientAdicHom hq hX hφ hX').symm)) :=
  -- the inclusion of `(Adic)` into `𝒱^pre` is fully faithful, so it reflects colimits; by
  -- definition of `toCyclicQuotientAdicHom`, it maps the projection to `toCyclicQuotient`
  isColimitOfIsColimitCoforkMap isAdic.ι _ (isColimitCyclicQuotientCofork hq hX hφ)

end TauCeti.PreAdicSpace
