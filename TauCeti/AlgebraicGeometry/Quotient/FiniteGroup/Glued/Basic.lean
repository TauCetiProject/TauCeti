/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.GroupAction.InvariantOpen
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Quotients of schemes by finite groups with an invariant affine open cover

Let a finite group `G` act on a scheme `X` by automorphisms, `σ : G →* Aut X`. This file
constructs the quotient `X/G` (`TauCeti.InvariantQuotient.quotient σ`) by gluing the affine
invariant quotients `Spec Γ(X, U)ᴳ` of the invariant affine opens `U` of `X`, and shows that, when
the invariant affine opens cover `X`, the glued projection `X ⟶ X/G` is a categorical quotient in
the category of all schemes, integral and surjective, and over the chart of each invariant affine
open `U` it is the affine invariant quotient `Spec Γ(X, U) ⟶ Spec Γ(X, U)ᴳ`.

For invariant affine opens `V ≤ U`, restriction of invariant sections induces a morphism
`Spec Γ(X, V)ᴳ ⟶ Spec Γ(X, U)ᴳ`; these form the diagram `TauCeti.InvariantQuotient.chartDiagram σ`.
Its transition maps are open immersions. Since the affine projection `Spec Γ(X, U) ⟶ Spec Γ(X, U)ᴳ`
is a topological quotient map whose fibres are the orbits, every point of an invariant open inside
`U` has a neighbourhood `X.basicOpen r` inside it with `r` an invariant section over `U`
(`TauCeti.InvariantQuotient.exists_basicOpen_le`). Invariants commute with localization at such
an `r` (`TauCeti.InvariantQuotient.isLocalization_resFixedPoints`), so near every point the
transition map is the localization `Spec (Γ(X, U)ᴳ)_r ⟶ Spec Γ(X, U)ᴳ`; it is injective because
points of both sides are orbits. The same neighbourhoods make the diagram locally directed, so its
colimit is the gluing of the charts (Mathlib's `AlgebraicGeometry.Scheme.IsLocallyDirected`). No
separatedness is assumed: the intersection of two invariant affine opens need not be affine, and is
only covered by invariant basic opens.

The projection is glued from the affine projections along the locally directed cover of `X` by the
spectra of its invariant affine opens. A `G`-invariant morphism `f : X ⟶ Z` descends on each chart
by the universal property of the affine invariant quotient,
`TauCeti.AffineInvariantQuotient.existsUnique_desc_of_finite`, and these descents form a cocone on
the chart diagram.

The covering hypothesis `TauCeti.InvariantQuotient.HasInvariantAffineCover σ` holds when `X` is
affine and when `G` acts over a base along an affine morphism; in the latter case the quotient is
also constructed relatively in `TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Relative.Basic`.

## Main definitions

* `TauCeti.InvariantQuotient.InvariantAffineOpens σ`: the invariant affine opens of `X`, ordered
  by inclusion.
* `TauCeti.InvariantQuotient.chartDiagram σ`: the diagram of affine invariant quotients.
* `TauCeti.InvariantQuotient.quotient σ`: the quotient `X/G`, the colimit of the chart diagram, with
  the open immersions `TauCeti.InvariantQuotient.chartι σ U : Spec Γ(X, U)ᴳ ⟶ X/G`.
* `TauCeti.InvariantQuotient.HasInvariantAffineCover σ`: the invariant affine opens cover `X`
  (`TauCeti.InvariantQuotient.hasInvariantAffineCover_iff`).
* `TauCeti.InvariantQuotient.projection σ hσ`: the quotient projection `X ⟶ X/G`.
* `TauCeti.InvariantQuotient.desc σ f hf`: the morphism `X/G ⟶ Z` induced by a `G`-invariant
  morphism `f : X ⟶ Z`.
* `TauCeti.InvariantQuotient.map σ hτ f hf`: the morphism `X/G ⟶ Y/G` induced by a `G`-equivariant
  morphism `f : X ⟶ Y`.

## Main results

* `TauCeti.InvariantQuotient.isOpenImmersion_chartDiagram_map`: the transition maps of the chart
  diagram are open immersions.
* `TauCeti.InvariantQuotient.HasInvariantAffineCover.of_isPullback`: covers by invariant affine
  opens pull back along equivariant base changes.
* `TauCeti.InvariantQuotient.isPullback_projection_fromSpec`: over the chart of an invariant affine
  open `U`, the projection is the affine invariant quotient projection of `Γ(X, U)`.
* `TauCeti.InvariantQuotient.projection_iff`: a property local on the target holds for the
  projection exactly when it holds for all affine invariant quotient projections, and
  `TauCeti.InvariantQuotient.projection_of_forall_exists` deduces it from the affine invariant
  quotient projections of a family of invariant affine opens covering `X`.
* The projection is `G`-invariant (`TauCeti.InvariantQuotient.asIso_hom_projection`), surjective,
  integral, and an epimorphism.
* `TauCeti.InvariantQuotient.exists_comp_eq_of_comp_projection_eq`: two points of `X` with values
  in a field and the same image in the quotient differ by an element of `G`.
* `TauCeti.InvariantQuotient.existsUnique_projection_comp_eq`: the universal property of the
  quotient for arbitrary target schemes, also stated as
  `TauCeti.InvariantQuotient.isCategoricalQuotient_projection`.
* `TauCeti.InvariantQuotient.isFinite_projection_of_locallyOfFiniteType`: the projection is finite
  if X admits an invariant morphism locally of finite type.
* `TauCeti.InvariantQuotient.desc_preimage_eq_opensRange_chartι`: the preimage of an open subset of
  `Z` under the morphism `X/G ⟶ Z` induced by `X ⟶ Z` is a chart if its preimage in `X` is affine.
* `TauCeti.InvariantQuotient.isIso_desc_of_forall_exists`: an affine invariant morphism `X ⟶ Y`
  identifies `Y` with `X/G` if, locally on `Y`, the sections of `Y` are the invariant sections of
  `X`.
* `TauCeti.InvariantQuotient.isIso_map`: an equivariant isomorphism induces an isomorphism of
  quotients.
* `TauCeti.InvariantQuotient.isPullback_map_of_isIso_desc`: the quotient commutes with a base change
  if the base change of the projection is again a quotient by `G`.
* `TauCeti.InvariantQuotient.isAffineHom_desc`: if `X` is affine over a base `S` and `G` acts over
  `S`, then `X/G` is affine over `S`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé V, Proposition 1.8.
* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, §1.
* D. Mumford, *Abelian Varieties*, §7, Theorem 1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace TauCeti.InvariantQuotient

universe u v

variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

open AffineInvariantQuotient in
/-- On the chart `Spec Γ(X, U)` of an invariant affine open `U`, the action of `g` on the spectrum
of the sections is the automorphism `σ g`. -/
@[reassoc]
lemma specAction_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (hσ : U.IsInvariant σ) (g : G) :
    letI := Scheme.sectionsMulSemiringAction σ hσ
    (specAction Γ(X, U) G g).asIso.hom ≫ hU.fromSpec = hU.fromSpec ≫ (σ g).asIso.hom := by
  let := Scheme.sectionsMulSemiringAction σ hσ
  rw [specAction_asIso_hom, specComap_def, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hU hU
    (hσ.preimage_eq g).ge]
  congr 2
  ext a
  exact (Scheme.appLE_apply_eq_inv_smul hσ g a).symm

open AffineInvariantQuotient in
/-- On the chart `Spec Γ(X, U)` of an invariant affine open `U`, the contravariant spectrum map of
`g` is the automorphism `σ g⁻¹`. -/
@[reassoc]
lemma specComap_fromSpec {U : X.Opens} (hU : IsAffineOpen U) (hσ : U.IsInvariant σ) (g : G) :
    letI := Scheme.sectionsMulSemiringAction σ hσ
    specComap Γ(X, U) G g ≫ hU.fromSpec = hU.fromSpec ≫ (σ g⁻¹).asIso.hom := by
  let := Scheme.sectionsMulSemiringAction σ hσ
  rw [← specAction_fromSpec hU hσ, specAction_asIso_hom, inv_inv]

variable (σ) in
/-- The invariant affine opens of `X`, ordered by inclusion. The quotient of `X` is glued from the
affine invariant quotients of the sections over them. -/
abbrev InvariantAffineOpens : Type u :=
  {U : X.Opens // IsAffineOpen U ∧ U.IsInvariant σ}

section Charts

open AffineInvariantQuotient

section Points

variable [Finite G]

/-- Two points of the chart `Spec Γ(X, U)` of an invariant affine open have the same image in the
affine invariant quotient exactly when their images in `X` lie in the same `G`-orbit. -/
lemma affineProjection_eq_iff_exists_fromSpec_eq (U : InvariantAffineOpens σ)
    (p q : Spec Γ(X, U.val)) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    projection Γ(X, U.val) G p = projection Γ(X, U.val) G q ↔
      ∃ g : G, U.property.1.fromSpec q = (σ g).asIso.hom (U.property.1.fromSpec p) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  refine (projection_eq_iff_exists_smul Γ(X, U.val) G p q).trans (exists_congr fun g ↦ ?_)
  rw [← Scheme.Hom.comp_apply, ← specAction_fromSpec U.property.1 U.property.2,
      Scheme.Hom.comp_apply]
  exact ⟨fun h ↦ by rw [h]; exact congrArg _ (specAction_apply _ _ g p).symm,
    fun h ↦ (U.property.1.fromSpec.isOpenEmbedding.injective h).trans (specAction_apply _ _ g p)⟩

omit [Finite G] in
/-- A point of the chart `Spec Γ(X, U)` lies over the basic open `D(r)` of an invariant section `r`
in the affine invariant quotient exactly when its image in `X` lies in `X.basicOpen r`. -/
lemma affineProjection_mem_basicOpen_iff (U : InvariantAffineOpens σ)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X, U.val) G)
    (p : Spec Γ(X, U.val)) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    projection Γ(X, U.val) G p ∈ PrimeSpectrum.basicOpen r ↔
      U.property.1.fromSpec p ∈ X.basicOpen (r : Γ(X, U.val)) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  rw [← Scheme.Hom.mem_preimage, IsAffineOpen.fromSpec_preimage_basicOpen]
  -- `projection_base_apply` is stated for points of `PrimeSpectrum`, not of the scheme `Spec`.
  erw [projection_base_apply]
  -- Both sides say that `r` does not lie in the prime `p`: membership in a basic open is
  -- non-membership in the prime ideal, and the ideal of `PrimeSpectrum.comap` is `Ideal.comap`.
  exact not_congr Ideal.mem_comap

/-- **Invariant basic opens form a basis of the invariant opens.** A point `x` of an invariant
affine open `U` lying in an invariant open `W` has a neighbourhood `X.basicOpen r ≤ W` with `r` an
invariant section over `U`. -/
theorem exists_basicOpen_le (U : InvariantAffineOpens σ) {W : X.Opens} (hW : W.IsInvariant σ)
    {x : X} (hxU : x ∈ U.val) (hxW : x ∈ W) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    ∃ r : FixedPoints.subring Γ(X, U.val) G,
      x ∈ X.basicOpen (r : Γ(X, U.val)) ∧ X.basicOpen (r : Γ(X, U.val)) ≤ W := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  set π := projection Γ(X, U.val) G
  set p := U.property.1.fromSpec
  -- The image `S` of the preimage of `W` is open, as the projection is a quotient map.
  set S : Set (quotient Γ(X, U.val) G) := π '' (p ⁻¹' W)
  have hsat (y : Spec Γ(X, U.val)) (hy : π y ∈ S) : p y ∈ W := by
    obtain ⟨w, hw, hwy⟩ := hy
    obtain ⟨g, hg⟩ := (affineProjection_eq_iff_exists_fromSpec_eq U w y).mp hwy
    rw [hg, hW.apply_mem_iff]
    exact hw
  have hS : IsOpen S := by
    rw [← (isQuotientMap_projection Γ(X, U.val) G).isOpen_preimage]
    convert (W.isOpen.preimage p.continuous) using 1
    exact Set.Subset.antisymm (fun y hy ↦ hsat y hy) (Set.subset_preimage_image _ _)
  obtain ⟨x, rfl⟩ : x ∈ Set.range p := by rwa [U.property.1.range_fromSpec]
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrS⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_image_of_mem π hxW) hS
  have hmem (y : Spec Γ(X, U.val)) := affineProjection_mem_basicOpen_iff U r y
  refine ⟨r, (hmem x).mp hxr, fun y hy ↦ ?_⟩
  obtain ⟨y, rfl⟩ : y ∈ Set.range p := by
    rw [U.property.1.range_fromSpec]
    exact X.basicOpen_le _ hy
  exact hsat y (hrS ((hmem y).mpr hy))

end Points

section Diagram

/-- Restriction of invariant sections along an inclusion `V ≤ U` of invariant opens. -/
noncomputable def resFixedPoints {U V : X.Opens} (hU : U.IsInvariant σ) (hV : V.IsInvariant σ)
    (h : V ≤ U) :
    letI := Scheme.sectionsMulSemiringAction σ hU
    letI := Scheme.sectionsMulSemiringAction σ hV
    FixedPoints.subring Γ(X, U) G →+* FixedPoints.subring Γ(X, V) G :=
  letI := Scheme.sectionsMulSemiringAction σ hU
  letI := Scheme.sectionsMulSemiringAction σ hV
  ((X.presheaf.map (homOfLE h).op).hom.comp (FixedPoints.subring Γ(X, U) G).subtype).codRestrict _
    fun a g ↦ by
      rw [RingHom.comp_apply, Subring.coe_subtype, ← Scheme.presheaf_map_smul hU hV h, a.property g]

/-- The restriction of an invariant section is its restriction as a section. -/
@[simp]
lemma coe_resFixedPoints {U V : X.Opens} (hU : U.IsInvariant σ) (hV : V.IsInvariant σ)
    (h : V ≤ U) (a : letI := Scheme.sectionsMulSemiringAction σ hU; FixedPoints.subring Γ(X, U) G) :
    letI := Scheme.sectionsMulSemiringAction σ hV
    (resFixedPoints hU hV h a : Γ(X, V)) = (X.presheaf.map (homOfLE h).op).hom a :=
  (rfl)

variable (σ) in
/-- The diagram of affine invariant quotients `Spec Γ(X, U)ᴳ` over the invariant affine opens
`U` of `X`, with the transition maps induced by restriction of invariant sections. It is exposed
and reducible so that its objects are, by definition and for instance search, the affine invariant
quotients, and the affine API applies to them directly. -/
@[expose, reducible] noncomputable def chartDiagram : InvariantAffineOpens σ ⥤ Scheme.{u} where
  obj U := letI := Scheme.sectionsMulSemiringAction σ U.property.2; quotient Γ(X, U.val) G
  map {V U} f := Spec.map (CommRingCat.ofHom (resFixedPoints U.property.2 V.property.2 (leOfHom f)))
  map_id U := by
    rw [← Spec.map_id]
    congr 1
    ext a
    exact congr(($(X.presheaf.map_id (op U.val))).hom a.val)
  map_comp {W V U} f g := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact congr(($(X.presheaf.map_comp (homOfLE (leOfHom g : V.val ≤ U.val)).op
      (homOfLE (leOfHom f : W.val ≤ V.val)).op)).hom a.val)

/-- The transition maps of the chart diagram are the spectra of restriction of invariant
sections. -/
lemma chartDiagram_map {U V : InvariantAffineOpens σ} (f : V ⟶ U) :
    (chartDiagram σ).map f =
      Spec.map (CommRingCat.ofHom (resFixedPoints U.property.2 V.property.2 (leOfHom f))) :=
  (rfl)

/-- Restriction of sections commutes with the projections to the affine invariant quotients. -/
@[reassoc]
lemma specMap_map_projection {U V : InvariantAffineOpens σ} (f : V ⟶ U) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    letI := Scheme.sectionsMulSemiringAction σ V.property.2
    Spec.map (X.presheaf.map (homOfLE (leOfHom f)).op) ≫ projection Γ(X, U.val) G =
      projection Γ(X, V.val) G ≫ (chartDiagram σ).map f := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let := Scheme.sectionsMulSemiringAction σ V.property.2
  rw [projection_def, projection_def, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map
    (CommRingCat.hom_ext (RingHom.ext fun a ↦ (coe_resFixedPoints U.property.2 V.property.2
        (leOfHom f) a).symm))

/-- The basic open of an invariant section over an invariant affine open, as an invariant affine
open. -/
noncomputable def InvariantAffineOpens.basicOpen (U : InvariantAffineOpens σ)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X,
        U.val) G) :
    InvariantAffineOpens σ :=
  ⟨X.basicOpen (r : Γ(X, U.val)), U.property.1.basicOpen _, U.property.2.basicOpen _ r.property⟩

/-- The underlying open of `U.basicOpen r` is the basic open of `r`. -/
@[simp]
lemma InvariantAffineOpens.coe_basicOpen (U : InvariantAffineOpens σ)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X,
        U.val) G) :
    (U.basicOpen r).val = X.basicOpen (r : Γ(X, U.val)) :=
  (rfl)

/-- The basic open of an invariant section over `U` lies in `U`. -/
lemma InvariantAffineOpens.basicOpen_le (U : InvariantAffineOpens σ)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X,
        U.val) G) :
    U.basicOpen r ≤ U :=
  X.basicOpen_le _

section BasicOpen

variable [Finite G]

/-- **Invariants commute with localization at an invariant section.** Over the basic open `V` of an
invariant section `r` over an affine open `U`, the invariant sections are the localization away from
`r` of those over `U`. -/
theorem isLocalization_resFixedPoints {U V : X.Opens} (hU : IsAffineOpen U)
    (hUσ : U.IsInvariant σ) (hVσ : V.IsInvariant σ) (h : V ≤ U)
    (r : letI := Scheme.sectionsMulSemiringAction σ hUσ; FixedPoints.subring Γ(X, U) G)
    (hV : V = X.basicOpen (r : Γ(X, U))) :
    letI := Scheme.sectionsMulSemiringAction σ hUσ
    letI := Scheme.sectionsMulSemiringAction σ hVσ
    letI := (resFixedPoints hUσ hVσ h).toAlgebra
    IsLocalization.Away r (FixedPoints.subring Γ(X, V) G) := by
  let := Scheme.sectionsMulSemiringAction σ hUσ
  let := Scheme.sectionsMulSemiringAction σ hVσ
  let := (resFixedPoints hUσ hVσ h).toAlgebra
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsLocalization.Away (algebraMap _ Γ(X, U) r) Γ(X, V) :=
    hU.isLocalization_of_eq_basicOpen _ (homOfLE h) hV
  -- The images of the invariant sections are the sections fixed by every `g`.
  have hfix {W : X.Opens} (hW : W.IsInvariant σ) (a : Γ(X, W)) :
      letI := Scheme.sectionsMulSemiringAction σ hW
      a ∈ Set.range (algebraMap (FixedPoints.subring Γ(X, W) G) Γ(X, W)) ↔
        ∀ g : G, MulSemiringAction.toRingHom G Γ(X, W) g a = a :=
    ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.property, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
  exact TauCeti.FixedPoints.isLocalization_of_mem_range_iff (MulSemiringAction.toRingHom G _)
    (MulSemiringAction.toRingHom G _) (fun g a ↦ (Scheme.presheaf_map_smul hUσ hVσ h g a).symm)
    Subtype.val_injective (hfix hUσ) Subtype.val_injective (hfix hVσ) fun _ ↦ rfl

/-- The transition map of the chart diagram along the inclusion of the basic open of an invariant
section is an open immersion. -/
theorem isOpenImmersion_chartDiagram_map_of_eq_basicOpen {U V : InvariantAffineOpens σ}
    (f : V ⟶ U)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X, U.val) G)
    (hV : V.val = X.basicOpen (r : Γ(X, U.val))) :
    IsOpenImmersion ((chartDiagram σ).map f) := by
  let := (resFixedPoints U.property.2 V.property.2 (leOfHom f)).toAlgebra
  have := isLocalization_resFixedPoints U.property.1 U.property.2 V.property.2 (leOfHom f) r hV
  exact IsOpenImmersion.of_isLocalization r

/-- The image of the transition map along the inclusion of the basic open of an invariant section
`r` is the basic open of `r` in the affine invariant quotient. -/
theorem range_chartDiagram_map_of_eq_basicOpen {U V : InvariantAffineOpens σ} (f : V ⟶ U)
    (r : letI := Scheme.sectionsMulSemiringAction σ U.property.2; FixedPoints.subring Γ(X, U.val) G)
    (hV : V.val = X.basicOpen (r : Γ(X, U.val))) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    Set.range ((chartDiagram σ).map f) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (FixedPoints.subring Γ(X, U.val) G))) := by
  let := (resFixedPoints U.property.2 V.property.2 (leOfHom f)).toAlgebra
  have := isLocalization_resFixedPoints U.property.1 U.property.2 V.property.2 (leOfHom f) r hV
  exact PrimeSpectrum.localization_away_comap_range _ r

end BasicOpen

/-- The transition maps of the chart diagram send projections of points to projections of their
images under restriction. -/
lemma chartDiagram_map_projection_apply {U V : InvariantAffineOpens σ} (f : V ⟶ U)
    (p : Spec Γ(X, V.val)) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    letI := Scheme.sectionsMulSemiringAction σ V.property.2
    (chartDiagram σ).map f (projection Γ(X, V.val) G p) =
      projection Γ(X, U.val) G (Spec.map (X.presheaf.map (homOfLE (leOfHom f)).op) p) := by
  exact congr($(specMap_map_projection (σ := σ) f) p).symm

variable [Finite G]

/-- Two points of charts `Spec Γ(X, T₁)` and `Spec Γ(X, T₂)` have the same image in the affine
invariant quotient of a larger invariant affine open exactly when their images in `X` lie in the
same `G`-orbit. -/
lemma chartDiagram_map_affineProjection_eq_iff {T₁ T₂ V : InvariantAffineOpens σ} (i : T₁ ⟶ V)
    (j : T₂ ⟶ V) (p : Spec Γ(X, T₁.val)) (q : Spec Γ(X, T₂.val)) :
    letI := Scheme.sectionsMulSemiringAction σ T₁.property.2
    letI := Scheme.sectionsMulSemiringAction σ T₂.property.2
    (chartDiagram σ).map i (projection Γ(X, T₁.val) G p) =
        (chartDiagram σ).map j (projection Γ(X, T₂.val) G q) ↔
      ∃ g : G, T₂.property.1.fromSpec q = (σ g).asIso.hom (T₁.property.1.fromSpec p) := by
  rw [chartDiagram_map_projection_apply, chartDiagram_map_projection_apply,
    affineProjection_eq_iff_exists_fromSpec_eq, V.property.1.map_fromSpec_apply T₂.property.1,
    V.property.1.map_fromSpec_apply T₁.property.1]

/-- The transition maps of the chart diagram are injective on points: the points of the affine
invariant quotients are the orbits in the invariant affine opens. -/
lemma chartDiagram_map_injective {U V : InvariantAffineOpens σ} (f : V ⟶ U) :
    Function.Injective ((chartDiagram σ).map f) := by
  let := Scheme.sectionsMulSemiringAction σ V.property.2
  intro y₁ y₂ hy
  obtain ⟨p₁, rfl⟩ := Surjective.surj (f := projection Γ(X, V.val) G) y₁
  obtain ⟨p₂, rfl⟩ := Surjective.surj (f := projection Γ(X, V.val) G) y₂
  exact (affineProjection_eq_iff_exists_fromSpec_eq V p₁ p₂).mpr
    ((chartDiagram_map_affineProjection_eq_iff f f p₁ p₂).mp hy)

/-- The transition maps of the chart diagram are open immersions. Near a point of `Spec Γ(X, V)ᴳ`,
the inclusion `V ≤ U` restricts to the inclusion of an invariant basic open of `U` lying in `V`,
whose transition map is a localization. -/
instance isOpenImmersion_chartDiagram_map {U V : InvariantAffineOpens σ} (f : V ⟶ U) :
    IsOpenImmersion ((chartDiagram σ).map f) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let := Scheme.sectionsMulSemiringAction σ V.property.2
  refine IsOpenImmersion.of_forall_source_exists _ (chartDiagram_map_injective f) fun y ↦ ?_
  obtain ⟨p, rfl⟩ := Surjective.surj (f := projection Γ(X, V.val) G) y
  have hpV : V.property.1.fromSpec p ∈ V.val := V.property.1.range_fromSpec.le ⟨p, rfl⟩
  obtain ⟨r, hpr, hrV⟩ := exists_basicOpen_le U V.property.2 (leOfHom f hpV) hpV
  let fT : U.basicOpen r ⟶ V := homOfLE hrV
  have hT : (U.basicOpen r).val =
      X.basicOpen (resFixedPoints U.property.2 V.property.2 (leOfHom f) r : Γ(X, V.val)) := by
    rw [coe_resFixedPoints, Scheme.basicOpen_res, InvariantAffineOpens.coe_basicOpen,
      inf_eq_right.mpr hrV]
  refine ⟨_, (chartDiagram σ).map fT, isOpenImmersion_chartDiagram_map_of_eq_basicOpen fT _ hT,
    ?_, ?_⟩
  · -- Membership in `Scheme.Hom.opensRange` is by definition membership in the set-theoretic
    -- range, which `range_chartDiagram_map_of_eq_basicOpen` computes.
    change _ ∈ Set.range _
    rw [range_chartDiagram_map_of_eq_basicOpen fT _ hT]
    exact (affineProjection_mem_basicOpen_iff V _ p).mpr (hT ▸ hpr)
  · rw [← Functor.map_comp]
    exact isOpenImmersion_chartDiagram_map_of_eq_basicOpen _ r rfl

/-- The chart diagram is locally directed: two charts meeting in a chart meet in a third one. -/
instance : (chartDiagram σ ⋙ Scheme.forget).IsLocallyDirected where
  cond {T₁ T₂ V} f₁ f₂ y₁ y₂ hy := by
    let := Scheme.sectionsMulSemiringAction σ T₁.property.2
    let := Scheme.sectionsMulSemiringAction σ T₂.property.2
    obtain ⟨p₁, rfl⟩ := Surjective.surj (f := projection Γ(X, T₁.val) G) y₁
    obtain ⟨p₂, rfl⟩ := Surjective.surj (f := projection Γ(X, T₂.val) G) y₂
    -- The hypothesis is an equation in the underlying types of the charts.
    have hy : (chartDiagram σ).map f₁ (projection Γ(X, T₁.val) G p₁) =
        (chartDiagram σ).map f₂ (projection Γ(X, T₂.val) G p₂) := hy
    obtain ⟨g, hg'⟩ := (chartDiagram_map_affineProjection_eq_iff f₁ f₂ p₁ p₂).mp hy
    -- The image `x` of `p₁` in `X` lies in both `T₁` and `T₂`.
    set x := T₁.property.1.fromSpec p₁
    have hx₁ : x ∈ T₁.val := T₁.property.1.range_fromSpec.le ⟨p₁, rfl⟩
    have hx₂ : x ∈ T₂.val :=
      (T₂.property.2.apply_mem_iff g).mp (hg' ▸ T₂.property.1.range_fromSpec.le ⟨p₂, rfl⟩)
    obtain ⟨r, hxr, hrT⟩ := exists_basicOpen_le V (T₁.property.2.inf T₂.property.2)
      (leOfHom f₁ hx₁) ⟨hx₁, hx₂⟩
    let T := V.basicOpen r
    obtain ⟨p, hp⟩ : x ∈ Set.range T.property.1.fromSpec := T.property.1.range_fromSpec.ge hxr
    let := Scheme.sectionsMulSemiringAction σ T.property.2
    let i₁ : T ⟶ T₁ := homOfLE (hrT.trans inf_le_left)
    let i₂ : T ⟶ T₂ := homOfLE (hrT.trans inf_le_right)
    refine ⟨T, i₁, i₂, projection Γ(X, T.val) G p, ?_, ?_⟩
    · refine (chartDiagram_map_projection_apply i₁ p).trans (congrArg _ ?_)
      exact T₁.property.1.fromSpec.isOpenEmbedding.injective
        ((T₁.property.1.map_fromSpec_apply T.property.1 _ p).trans hp)
    · refine (chartDiagram_map_projection_apply i₂ p).trans
        ((affineProjection_eq_iff_exists_fromSpec_eq T₂ _ _).mpr
          ⟨g, hg'.trans (congrArg _ ((T₂.property.1.map_fromSpec_apply T.property.1 _ p).trans
              hp).symm)⟩)

end Diagram

end Charts

section Quotient

variable [Finite G]

variable (σ) in
/-- The **quotient of `X` by `G`**: the gluing of the affine invariant quotients `Spec Γ(X, U)ᴳ` of
the invariant affine opens `U` of `X` along the open immersions induced by restriction. -/
noncomputable def quotient : Scheme.{u} :=
  colimit (chartDiagram σ)

variable (σ) in
/-- The chart `Spec Γ(X, U)ᴳ ⟶ X/G` of the quotient over an invariant affine open `U`. -/
noncomputable def chartι (U : InvariantAffineOpens σ) : (chartDiagram σ).obj U ⟶ quotient σ :=
  colimit.ι (chartDiagram σ) U

/-- The charts of the quotient are open immersions. -/
instance (U : InvariantAffineOpens σ) : IsOpenImmersion (chartι σ U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (chartDiagram σ) U))

/-- The charts cover the glued scheme, even when the invariant affine opens do not cover X. -/
lemma chartι_jointly_surjective (z : quotient σ) :
    ∃ (U : InvariantAffineOpens σ) (y : (chartDiagram σ).obj U), chartι σ U y = z :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (chartDiagram σ) z

/-- The charts of the quotient are compatible with the transition maps. -/
@[simp, reassoc]
lemma chartDiagram_map_chartι {U V : InvariantAffineOpens σ} (f : V ⟶ U) :
    (chartDiagram σ).map f ≫ chartι σ U = chartι σ V :=
  colimit.w (chartDiagram σ) f

/-- Two points of charts of the quotient agree exactly when they come from a common point of a
smaller chart. -/
lemma chartι_eq_chartι_iff {U V : InvariantAffineOpens σ} {y : (chartDiagram σ).obj U}
    {z : (chartDiagram σ).obj V} :
    chartι σ U y = chartι σ V z ↔ ∃ (T : InvariantAffineOpens σ) (i : T ⟶ U) (j : T ⟶ V)
      (t : (chartDiagram σ).obj T), (chartDiagram σ).map i t = y ∧ (chartDiagram σ).map j t = z :=
  Scheme.IsLocallyDirected.ι_eq_ι_iff (chartDiagram σ)

variable (σ) in
/-- The invariant affine opens of `X` cover `X`. This is the hypothesis under which `X` maps to its
quotient `quotient σ`; it holds when `X` is affine (`hasInvariantAffineCover_of_isAffine`) and when
`G` acts by automorphisms over a base along an affine morphism
(`hasInvariantAffineCover_of_isAffineHom`). -/
def HasInvariantAffineCover : Prop :=
  ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.val

omit [Finite G] in
/-- The invariant affine opens cover `X` exactly when every point lies in one of them. -/
lemma hasInvariantAffineCover_iff :
    HasInvariantAffineCover σ ↔ ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.val :=
  Iff.rfl

omit [Finite G] in
/-- An affine scheme has an invariant affine cover, by the open `⊤`. -/
lemma hasInvariantAffineCover_of_isAffine [IsAffine X] : HasInvariantAffineCover σ :=
  fun _ ↦ ⟨⟨⊤, isAffineOpen_top X, .top σ⟩, trivial⟩

omit [Finite G] in
/-- If `G` acts by automorphisms over a base `S` and the structure morphism is affine, then the
preimages of the affine opens of `S` form an invariant affine cover. -/
lemma hasInvariantAffineCover_of_isAffineHom {S : Scheme.{u}} (π : X ⟶ S) [IsAffineHom π]
    (hπ : ∀ g, (σ g).asIso.hom ≫ π = π) : HasInvariantAffineCover σ := fun x ↦ by
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (π x))
  exact ⟨⟨π ⁻¹ᵁ V, hV.preimage π, .preimage_of_comp_eq hπ V⟩, hx⟩

/-- **Invariant affine covers pull back.** If the invariant affine opens cover `X`, and `X'` is the
base change along `g : S' ⟶ S` of `X` over `S`, with an action of `G` over `S'` for which
`f : X' ⟶ X` is equivariant, then the invariant affine opens cover `X'`. -/
lemma HasInvariantAffineCover.of_isPullback (hσ : HasInvariantAffineCover σ) {X' S S' : Scheme.{u}}
    {σ' : G →* Aut X'} {f : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback f π' π g) (hf : ∀ a : G, (σ' a).asIso.hom ≫ f = f ≫ (σ a).asIso.hom)
    (hπ' : ∀ a : G, (σ' a).asIso.hom ≫ π' = π') : HasInvariantAffineCover σ' := fun x ↦ by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (g (π' x)))
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (g.mem_preimage.mpr hxV)
  -- The translates of `f x` lie over `V`, so `f x` lies in the largest invariant open `O` over `V`.
  let O : X.Opens := ⨅ a : G, (σ a).asIso.hom ⁻¹ᵁ π ⁻¹ᵁ V
  have hO {y : X} : y ∈ O ↔ ∀ a : G, ((σ a).asIso.hom ≫ π) y ∈ V := by
    simp [O, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  have hfx : f x ∈ O := hO.mpr fun a ↦ by
    rwa [← Scheme.Hom.comp_apply, ← reassoc_of% hf a, sq.w, reassoc_of% hπ' a,
      Scheme.Hom.comp_apply]
  have hOinv : O.IsInvariant σ := Scheme.Opens.isInvariant_iff.mpr fun b ↦ by
    ext y
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage]
    rw [hO, hO, ← (Equiv.mulRight b).forall_congr_right (q := fun a ↦ ((σ a).asIso.hom ≫ π) y ∈ V)]
    simp [Aut.mul_asIso]
  -- Shrink an invariant affine open around `f x` to one lying over `V`.
  obtain ⟨U₀, hxU₀⟩ := hσ (f x)
  obtain ⟨r, hxU, hUO⟩ := exists_basicOpen_le U₀ hOinv hxU₀ hfx
  let U := U₀.basicOpen r
  have hUV : U.val ≤ π ⁻¹ᵁ V := fun y hy ↦ by simpa using hO.mp (hUO hy) 1
  have : IsAffine V := hV
  have : IsAffine W := hW
  have : IsAffine U.val := U.property.1
  have hA : IsAffineOpen (f ⁻¹ᵁ U.val ⊓ π' ⁻¹ᵁ W) :=
    .of_isIso (Scheme.Hom.isPullback_resLE sq hWV hUV rfl).isoPullback.hom
  exact ⟨⟨f ⁻¹ᵁ U.val ⊓ π' ⁻¹ᵁ W, hA, (U.property.2.preimage hf).inf (.preimage_of_comp_eq hπ' W)⟩,
    hxU, hxW⟩

variable (σ) in
/-- The open cover of `X` by the spectra `Spec Γ(X, U)` of its invariant affine opens. -/
@[expose, simps I₀ X f]
noncomputable def invariantAffineCover (hσ : HasInvariantAffineCover σ) : X.OpenCover where
  I₀ := InvariantAffineOpens σ
  X U := Spec Γ(X, U.val)
  f U := U.property.1.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨U, hU⟩ := hσ x
    exact ⟨U, U.property.1.range_fromSpec.ge hU⟩

/-- A point of the intersection of the charts of two invariant affine opens `U` and `V` comes from
the chart of an invariant affine open contained in both. -/
private lemma exists_pullback_lift_eq (U V : InvariantAffineOpens σ)
    (x : (pullback U.property.1.fromSpec V.property.1.fromSpec : Scheme.{u})) :
    ∃ (T : InvariantAffineOpens σ) (i : T.val ≤ U.val) (j : T.val ≤ V.val) (y : Spec Γ(X, T.val)),
      pullback.lift (Spec.map (X.presheaf.map (homOfLE i).op))
        (Spec.map (X.presheaf.map (homOfLE j).op))
        ((IsAffineOpen.map_fromSpec _ T.property.1 _).trans
            (IsAffineOpen.map_fromSpec _ T.property.1 _).symm) y =
          x := by
  -- The image `z` of `x` in `X` lies in an invariant basic open `T` of `U` contained in `V`.
  set z := (pullback.fst _ _ ≫ U.property.1.fromSpec) x
  have hzU : z ∈ U.val := U.property.1.range_fromSpec.le ⟨_, rfl⟩
  have hzV : z ∈ V.val := V.property.1.range_fromSpec.le
    ⟨pullback.snd U.property.1.fromSpec V.property.1.fromSpec x, by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition]⟩
  obtain ⟨r, hzr, hrV⟩ := exists_basicOpen_le U V.property.2 hzU hzV
  let T := U.basicOpen r
  obtain ⟨y, hy⟩ : z ∈ Set.range T.property.1.fromSpec := T.property.1.range_fromSpec.ge hzr
  refine ⟨T, U.basicOpen_le r, hrV, y, ?_⟩
  apply (pullback.fst _ _ ≫ U.property.1.fromSpec).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, Scheme.Hom.comp_apply,
    U.property.1.map_fromSpec_apply T.property.1, hy]

/-- The indices of the cover by invariant affine opens are ordered by inclusion. -/
instance (hσ : HasInvariantAffineCover σ) : Preorder (invariantAffineCover σ hσ).I₀ :=
  inferInstanceAs (Preorder (InvariantAffineOpens σ))

/-- The cover of `X` by its invariant affine opens is locally directed, with the transition maps
induced by restriction of sections. -/
noncomputable instance (hσ : HasInvariantAffineCover σ) :
    (invariantAffineCover σ hσ).LocallyDirected where
  trans {V U} f := Spec.map (X.presheaf.map (homOfLE (leOfHom f : V.val ≤ U.val)).op)
  trans_id U := (congrArg Spec.map (X.presheaf.map_id (op U.val))).trans (Spec.map_id _)
  trans_comp {W V U} f g :=
    (congrArg Spec.map (X.presheaf.map_comp (homOfLE (leOfHom g : V.val ≤ U.val)).op
      (homOfLE (leOfHom f : W.val ≤ V.val)).op)).trans (Spec.map_comp _ _)
  w {V U} f := IsAffineOpen.map_fromSpec U.property.1 V.property.1 _
  directed {U V} x := by
    obtain ⟨T, i, j, y, hy⟩ := exists_pullback_lift_eq U V x
    exact ⟨T, homOfLE i, homOfLE j, y, hy⟩
  property_trans {V U} f := U.property.1.isOpenImmersion_SpecMap_presheaf_map V.property.1 _

/-- The projections of the charts of `X` to the charts of the quotient are compatible with the
transition maps. -/
private lemma trans_projection_chartι (hσ : HasInvariantAffineCover σ)
    {V U : (invariantAffineCover σ hσ).I₀} (f : V ⟶ U) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    letI := Scheme.sectionsMulSemiringAction σ V.property.2
    (invariantAffineCover σ hσ).trans f ≫
        AffineInvariantQuotient.projection Γ(X, U.val) G ≫ chartι σ U =
      AffineInvariantQuotient.projection Γ(X, V.val) G ≫ chartι σ V := by
  rw [← chartDiagram_map_chartι f]
  exact specMap_map_projection_assoc f _

variable (σ) in
/-- The **quotient projection** `X ⟶ X/G`, glued from the affine invariant quotient projections
`Spec Γ(X, U) ⟶ Spec Γ(X, U)ᴳ` of the invariant affine opens `U`. -/
noncomputable def projection (hσ : HasInvariantAffineCover σ) : X ⟶ quotient σ :=
  (invariantAffineCover σ hσ).glueMorphismsOfLocallyDirected
    (fun U ↦ letI := Scheme.sectionsMulSemiringAction σ U.property.2
      AffineInvariantQuotient.projection Γ(X, U.val) G ≫ chartι σ U)
    (trans_projection_chartι hσ)

/-- Over the chart of an invariant affine open `U`, the quotient projection is the affine invariant
quotient projection of `Γ(X, U)`. -/
@[reassoc (attr := simp)]
lemma fromSpec_projection (hσ : HasInvariantAffineCover σ) (U : InvariantAffineOpens σ) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    U.property.1.fromSpec ≫ projection σ hσ =
      AffineInvariantQuotient.projection Γ(X, U.val) G ≫ chartι σ U :=
  Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (invariantAffineCover σ hσ) _
    (trans_projection_chartι hσ) U

omit [Finite G] in
/-- Morphisms out of `X` are determined by their restrictions to the charts of the invariant affine
opens. -/
lemma hom_ext_fromSpec (hσ : HasInvariantAffineCover σ) {Z : Scheme.{u}} {f₁ f₂ : X ⟶ Z}
    (h : ∀ U : InvariantAffineOpens σ, U.property.1.fromSpec ≫ f₁ = U.property.1.fromSpec ≫ f₂) : f₁
        = f₂ :=
  (invariantAffineCover σ hσ).hom_ext _ _ h

/-- The quotient projection is invariant under the action of `G`. -/
@[reassoc (attr := simp)]
lemma asIso_hom_projection (hσ : HasInvariantAffineCover σ) (g : G) :
    (σ g).asIso.hom ≫ projection σ hσ = projection σ hσ := by
  refine hom_ext_fromSpec hσ fun U ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  rw [← specAction_fromSpec_assoc U.property.1 U.property.2, fromSpec_projection,
    AffineInvariantQuotient.specAction_asIso_hom,
    AffineInvariantQuotient.specComap_projection_assoc]

/-- The quotient projection is surjective. -/
instance (hσ : HasInvariantAffineCover σ) : Surjective (projection σ hσ) where
  surj z := by
    obtain ⟨U, y, rfl⟩ := chartι_jointly_surjective z
    let := Scheme.sectionsMulSemiringAction σ U.property.2
    obtain ⟨p, rfl⟩ := Surjective.surj (f := AffineInvariantQuotient.projection Γ(X, U.val) G) y
    exact ⟨U.property.1.fromSpec p, congr($(fromSpec_projection hσ U) p)⟩

/-- **The charts of the quotient.** Over the chart `Spec Γ(X, U)ᴳ` of an invariant affine open `U`,
the quotient projection `X ⟶ X/G` is the affine invariant quotient projection
`Spec Γ(X, U) ⟶ Spec Γ(X, U)ᴳ`: the square formed with `Spec Γ(X, U) ⟶ X` is a pullback square.
In particular the preimage of the chart is `U` (`projection_preimage_opensRange_chartι`). -/
theorem isPullback_projection_fromSpec (hσ : HasInvariantAffineCover σ)
    (U : InvariantAffineOpens σ) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    IsPullback (AffineInvariantQuotient.projection Γ(X, U.val) G) U.property.1.fromSpec (chartι σ U)
      (projection σ hσ) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  refine IsOpenImmersion.isPullback _ _ _ _ (fromSpec_projection hσ U) ?_
  ext x
  rw [IsAffineOpen.opensRange_fromSpec]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · -- `x` lies in some invariant affine open `V`, and its image is in the charts of `U` and `V`.
    obtain ⟨V, hxV⟩ := hσ x
    obtain ⟨q, rfl⟩ : x ∈ Set.range V.property.1.fromSpec := V.property.1.range_fromSpec.ge hxV
    let := Scheme.sectionsMulSemiringAction σ V.property.2
    have hq := hy.trans congr($(fromSpec_projection hσ V) q)
    obtain ⟨T, i, j, t, -, ht⟩ := chartι_eq_chartι_iff.mp hq
    let := Scheme.sectionsMulSemiringAction σ T.property.2
    obtain ⟨t, rfl⟩ := Surjective.surj (f := AffineInvariantQuotient.projection Γ(X, T.val) G) t
    obtain ⟨g, hg⟩ := (chartDiagram_map_affineProjection_eq_iff j (𝟙 V) t q).mp
      -- The identity morphism is the identity on points.
      (by rw [CategoryTheory.Functor.map_id]; exact ht)
    have hmem : T.property.1.fromSpec t ∈ U.val := leOfHom i (T.property.1.range_fromSpec.le ⟨t,
        rfl⟩)
    rw [hg]
    exact (U.property.2.apply_mem_iff g).mpr hmem
  · obtain ⟨p, rfl⟩ : x ∈ Set.range U.property.1.fromSpec := U.property.1.range_fromSpec.ge hx
    exact ⟨AffineInvariantQuotient.projection Γ(X, U.val) G p,
      congr($(fromSpec_projection hσ U) p).symm⟩

/-- The preimage in `X` of the chart of an invariant affine open `U` is `U`. -/
theorem projection_preimage_opensRange_chartι (hσ : HasInvariantAffineCover σ)
    (U : InvariantAffineOpens σ) :
    projection σ hσ ⁻¹ᵁ (chartι σ U).opensRange = U.val := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  exact (Scheme.preimage_opensRange_of_isPullback (isPullback_projection_fromSpec hσ U)).trans
    U.property.1.opensRange_fromSpec

/-- **Fibres of the quotient on field-valued points are orbits.** Two morphisms from the spectrum
of a field to `X` with the same image in `X/G` differ by the action of an element of `G`. -/
theorem exists_comp_eq_of_comp_projection_eq (hσ : HasInvariantAffineCover σ) {K : Type u}
    [Field K] {x₁ x₂ : Spec (.of K) ⟶ X} (h : x₁ ≫ projection σ hσ = x₂ ≫ projection σ hσ) :
    ∃ g : G, x₁ ≫ (σ g).asIso.hom = x₂ := by
  -- Choose an invariant affine open `U` containing the point of `x₁`; then `x₁` factors through
  -- the chart `Spec Γ(X, U) ⟶ X`, and so does `x₂` by the chart square.
  let pt : Spec (.of K) := default
  obtain ⟨U, hU⟩ := hσ (x₁ pt)
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have hpb := isPullback_projection_fromSpec hσ U
  have hrange : Set.range x₁ ⊆ Set.range U.property.1.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p pt, U.property.1.range_fromSpec]
    exact hU
  let y₁ := IsOpenImmersion.lift U.property.1.fromSpec x₁ hrange
  let y₂ := hpb.lift (y₁ ≫ AffineInvariantQuotient.projection Γ(X, U.val) G) x₂
    (by rw [Category.assoc, hpb.w, IsOpenImmersion.lift_fac_assoc, h])
  -- The chart points have the same image in the affine invariant quotient.
  obtain ⟨g, hg⟩ := AffineInvariantQuotient.exists_comp_specComap_eq Γ(X, U.val) G
    (x₁ := y₁) (x₂ := y₂) (hpb.lift_fst _ _ _).symm
  refine ⟨g⁻¹, ?_⟩
  rw [← IsOpenImmersion.lift_fac U.property.1.fromSpec x₁ hrange, Category.assoc,
    ← specComap_fromSpec U.property.1 U.property.2, ← Category.assoc, hg]
  exact hpb.lift_snd _ _ _

/-- The base change of the quotient projection along the chart of an invariant affine open `U`
has a property respecting isomorphisms exactly when the affine invariant quotient projection of `U`
has it, by the chart square. -/
private lemma pullback_snd_chartι_iff (hσ : HasInvariantAffineCover σ) (U : InvariantAffineOpens σ)
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso] :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    P (pullback.snd (projection σ hσ) (chartι σ U)) ↔
      P (AffineInvariantQuotient.projection Γ(X, U.val) G) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have h := (isPullback_projection_fromSpec hσ U).flip
  calc _ ↔ P (h.isoPullback.hom ≫ pullback.snd _ _) := (P.cancel_left_of_respectsIso _ _).symm
    _ ↔ _ := by rw [h.isoPullback_hom_snd]

/-- A property of morphisms which is local on the target holds for the quotient projection exactly
when it holds for the affine invariant quotient projections of all invariant affine opens. -/
theorem projection_iff (hσ : HasInvariantAffineCover σ) {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P] :
    P (projection σ hσ) ↔ ∀ U : InvariantAffineOpens σ,
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      P (AffineInvariantQuotient.projection Γ(X, U.val) G) :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := P)
    (Scheme.IsLocallyDirected.openCover (chartDiagram σ))).trans
      (forall_congr' fun U ↦ pullback_snd_chartι_iff hσ U)

/-- A property of morphisms which is local on the target holds for the quotient projection as soon
as it holds for the affine invariant quotient projections of a family of invariant affine opens
covering `X`. -/
theorem projection_of_forall_exists (hσ : HasInvariantAffineCover σ)
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    (h : ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.val ∧
      letI := Scheme.sectionsMulSemiringAction σ U.property.2
      P (AffineInvariantQuotient.projection Γ(X, U.val) G)) :
    P (projection σ hσ) := by
  let J := {U : InvariantAffineOpens σ // letI := Scheme.sectionsMulSemiringAction σ U.property.2
    P (AffineInvariantQuotient.projection Γ(X, U.val) G)}
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : J ↦ (chartι σ U.val).opensRange) ?_
    fun U ↦ (P.arrow_mk_iso_iff (morphismRestrictOpensRange _ _)).mpr
      ((pullback_snd_chartι_iff hσ U.val).mpr U.property)
  -- The charts of the opens of the family cover the quotient, since the projection is surjective.
  refine top_unique fun z _ ↦ ?_
  obtain ⟨x, rfl⟩ := (projection σ hσ).surjective z
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨p, rfl⟩ : x ∈ Set.range U.property.1.fromSpec := U.property.1.range_fromSpec.ge hxU
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩,
    AffineInvariantQuotient.projection Γ(X, U.val) G p, congr($(fromSpec_projection hσ U) p).symm⟩

/-- The quotient projection is integral, since sections are integral over invariant sections for
a finite group. -/
instance (hσ : HasInvariantAffineCover σ) : IsIntegralHom (projection σ hσ) := by
  refine (projection_iff hσ (P := @IsIntegralHom)).mpr fun U ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  infer_instance

/-! ### The universal property of the quotient -/

section UniversalProperty

variable {Z : Scheme.{u}}

omit [Finite G] in
/-- A `G`-invariant morphism restricts on the chart of an invariant affine open to a morphism
invariant under the action on the spectrum of the sections. -/
lemma specComap_fromSpec_comp_eq (f : X ⟶ Z) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    (U : InvariantAffineOpens σ) (g : G) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    AffineInvariantQuotient.specComap Γ(X, U.val) G g ≫ U.property.1.fromSpec ≫ f =
        U.property.1.fromSpec ≫ f := by
  rw [specComap_fromSpec_assoc, hf]

/-- The descents of a `G`-invariant morphism to the affine invariant quotients of the invariant
affine opens are compatible with the transition maps of the chart diagram. -/
private lemma chartDiagram_map_descOfFinite (f : X ⟶ Z) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    {U V : InvariantAffineOpens σ} (i : V ⟶ U) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    letI := Scheme.sectionsMulSemiringAction σ V.property.2
    (chartDiagram σ).map i ≫ AffineInvariantQuotient.descOfFinite (U.property.1.fromSpec ≫ f)
        (specComap_fromSpec_comp_eq f hf U) =
      AffineInvariantQuotient.descOfFinite (V.property.1.fromSpec ≫ f)
        (specComap_fromSpec_comp_eq f hf V) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let := Scheme.sectionsMulSemiringAction σ V.property.2
  apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, V.val)) (G := G)
  rw [AffineInvariantQuotient.projection_descOfFinite, ← Category.assoc,
    ← specMap_map_projection, Category.assoc, AffineInvariantQuotient.projection_descOfFinite,
    IsAffineOpen.map_fromSpec_assoc]

variable (σ) in
/-- The morphism `X/G ⟶ Z` induced by a `G`-invariant morphism `f : X ⟶ Z`. On the chart of an
invariant affine open `U`, it is the descent of the restriction of `f` to `Spec Γ(X, U)` along the
affine invariant quotient projection. -/
noncomputable def desc (f : X ⟶ Z) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) : quotient σ ⟶ Z :=
  colimit.desc (chartDiagram σ)
    { pt := Z
      ι :=
        { app U := letI := Scheme.sectionsMulSemiringAction σ U.property.2
            AffineInvariantQuotient.descOfFinite (U.property.1.fromSpec ≫ f)
              (specComap_fromSpec_comp_eq f hf U)
          naturality _ _ i :=
            (chartDiagram_map_descOfFinite f hf i).trans (Category.comp_id _).symm } }

/-- On the chart of an invariant affine open `U`, the induced morphism is the descent of the
restriction of `f` along the affine invariant quotient projection. -/
@[reassoc (attr := simp)]
lemma chartι_desc (f : X ⟶ Z) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)
    (U : InvariantAffineOpens σ) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    chartι σ U ≫ desc σ f hf =
      AffineInvariantQuotient.descOfFinite (U.property.1.fromSpec ≫ f)
        (specComap_fromSpec_comp_eq f hf U) :=
  colimit.ι_desc _ _

/-- The induced morphism factors the given invariant morphism through the quotient projection. -/
@[reassoc (attr := simp)]
lemma projection_desc (hσ : HasInvariantAffineCover σ) (f : X ⟶ Z)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) : projection σ hσ ≫ desc σ f hf = f := by
  refine hom_ext_fromSpec hσ fun U ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  rw [fromSpec_projection_assoc, chartι_desc, AffineInvariantQuotient.projection_descOfFinite]

/-- If X admits a G-invariant morphism locally of finite type to a scheme S, the quotient
projection is finite. -/
theorem isFinite_projection_of_locallyOfFiniteType (hσ : HasInvariantAffineCover σ)
    {S : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π]
    (hπ : ∀ g, (σ g).asIso.hom ≫ π = π) : IsFinite (projection σ hσ) := by
  have : LocallyOfFiniteType (projection σ hσ ≫ desc σ π hπ) := by
    rw [projection_desc]
    infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, locallyOfFiniteType_of_comp _ (desc σ π hπ)⟩

/-- The morphisms out of the quotient induced by invariant morphisms are compatible with composition
on the right. -/
@[reassoc]
lemma desc_comp (f : X ⟶ Z) (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) {W : Scheme.{u}} (k : Z ⟶ W) :
    desc σ f hf ≫ k = desc σ (f ≫ k) (fun g ↦ by rw [reassoc_of% hf g]) := by
  refine colimit.hom_ext fun U ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, U.val)) (G := G)
  -- `chartι σ U` is by definition the coprojection `colimit.ι (chartDiagram σ) U`.
  change _ ≫ chartι σ U ≫ _ = _ ≫ chartι σ U ≫ _
  rw [chartι_desc_assoc, chartι_desc, AffineInvariantQuotient.projection_descOfFinite_assoc,
    AffineInvariantQuotient.projection_descOfFinite, Category.assoc]

/-- Morphisms out of the quotient are determined by their composition with the quotient
projection. -/
lemma hom_ext (hσ : HasInvariantAffineCover σ) {h₁ h₂ : quotient σ ⟶ Z}
    (e : projection σ hσ ≫ h₁ = projection σ hσ ≫ h₂) : h₁ = h₂ := by
  refine colimit.hom_ext fun U ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, U.val)) (G := G)
  have := congr(U.property.1.fromSpec ≫ $e)
  rwa [fromSpec_projection_assoc, fromSpec_projection_assoc] at this

/-- The quotient projection is an epimorphism of schemes. -/
instance (hσ : HasInvariantAffineCover σ) : Epi (projection σ hσ) :=
  ⟨fun _ _ e ↦ hom_ext hσ e⟩

/-- **The universal property of the quotient by a finite group.** Every `G`-invariant morphism
from `X` to a scheme factors uniquely through the quotient projection `X ⟶ X/G`. -/
theorem existsUnique_projection_comp_eq (hσ : HasInvariantAffineCover σ) (f : X ⟶ Z)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f) : ∃! h : quotient σ ⟶ Z, projection σ hσ ≫ h = f :=
  ⟨desc σ f hf, projection_desc hσ f hf, fun _ hh ↦
    hom_ext hσ (hh.trans (projection_desc hσ f hf).symm)⟩

/-- The quotient projection is a categorical quotient of `X` by `G` in the category of schemes. -/
theorem isCategoricalQuotient_projection (hσ : HasInvariantAffineCover σ) :
    CategoryTheory.IsCategoricalQuotient σ (projection σ hσ) :=
  .of_existsUnique_comp_eq (asIso_hom_projection hσ) fun _ ↦ existsUnique_projection_comp_eq hσ

/-- Descending the composite of the quotient projection with a morphism out of the quotient
recovers that morphism. -/
@[simp]
lemma desc_projection_comp (hσ : HasInvariantAffineCover σ) (h : quotient σ ⟶ Z) :
    desc σ (projection σ hσ ≫ h) (fun g ↦ by rw [asIso_hom_projection_assoc]) = h :=
  hom_ext hσ (projection_desc hσ _ _)

/-- Let `p : X ⟶ Z` be a `G`-invariant morphism and `W` an open subset of `Z` whose preimage in `X`
is an invariant affine open `U`. Then the preimage of `W` under the descent `X/G ⟶ Z` of `p` is the
chart of `U`. -/
lemma desc_preimage_eq_opensRange_chartι (hσ : HasInvariantAffineCover σ) (p : X ⟶ Z)
    (hp : ∀ g : G, (σ g).asIso.hom ≫ p = p) {W : Z.Opens} (U : InvariantAffineOpens σ)
    (hU : U.val = p ⁻¹ᵁ W) : desc σ p hp ⁻¹ᵁ W = (chartι σ U).opensRange := by
  ext z
  obtain ⟨x, rfl⟩ := (projection σ hσ).surjective z
  rw [SetLike.mem_coe, SetLike.mem_coe, ← Scheme.Hom.mem_preimage (projection σ hσ),
    ← Scheme.Hom.mem_preimage (projection σ hσ), projection_preimage_opensRange_chartι,
    ← Scheme.Hom.comp_preimage, projection_desc, hU]

/-- **Quotients of schemes affine over a base are affine over the base.** If `G` acts by
automorphisms over a base `S` along an affine morphism `π : X ⟶ S`, then the induced morphism
`X/G ⟶ S` is affine: over an affine open `V` of `S` it is the chart of `π ⁻¹ᵁ V`. -/
theorem isAffineHom_desc {S : Scheme.{u}} (π : X ⟶ S) [IsAffineHom π]
    (hπ : ∀ g : G, (σ g).asIso.hom ≫ π = π) : IsAffineHom (desc σ π hπ) where
  isAffine_preimage V hV := by
    have hσ := hasInvariantAffineCover_of_isAffineHom π hπ
    let U : InvariantAffineOpens σ := ⟨π ⁻¹ᵁ V, hV.preimage π,
      .preimage_of_comp_eq hπ V⟩
    rw [desc_preimage_eq_opensRange_chartι hσ π hπ U rfl]
    exact isAffineOpen_opensRange (chartι σ U)

/-- **Recognition of the quotient by a finite group.** Let `p : X ⟶ Y` be an affine `G`-invariant
morphism. If every point of `Y` has an affine open neighbourhood `W` such that pullback identifies
the sections over `W` with the `G`-invariant sections over `p⁻¹(W)`, then `p` induces an isomorphism
`X/G ≅ Y`. -/
theorem isIso_desc_of_forall_exists {Y : Scheme.{u}} (p : X ⟶ Y) [IsAffineHom p]
    (hp : ∀ g, (σ g).asIso.hom ≫ p = p)
    (h : ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ IsAffineOpen W ∧ Function.Injective (p.app W) ∧
      letI := Scheme.sectionsMulSemiringAction σ (.preimage_of_comp_eq hp W)
      ∀ a : Γ(X, p ⁻¹ᵁ W), (∀ g : G, g • a = a) → a ∈ Set.range (p.app W)) :
    IsIso (desc σ p hp) := by
  choose W hyW hW hinj hinv using h
  have hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffineHom p hp
  let 𝒰 : Y.OpenCover := .mkOfCovers Y (fun y ↦ Spec Γ(Y, W y)) (fun y ↦ (hW y).fromSpec)
    (fun y ↦ ⟨y, (hW y).range_fromSpec.ge (hyW y)⟩) inferInstance
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰
    fun (y : Y) ↦ ?_
  let U : InvariantAffineOpens σ := ⟨p ⁻¹ᵁ W y, (hW y).preimage p, .preimage_of_comp_eq hp (W y)⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let φ : Γ(Y, W y) →+* FixedPoints.subring Γ(X, U.val) G :=
    (p.app (W y)).hom.codRestrict _ fun s g ↦ Scheme.smul_app_apply hp (W y) g s
  have hφ : Function.Bijective φ :=
    ⟨fun a b hab ↦ hinj y congr(($hab).val), fun a ↦
      have ⟨s, hs⟩ := hinv y a.val a.property
      ⟨s, Subtype.ext hs⟩⟩
  have : IsIso (CommRingCat.ofHom φ) := (ConcreteCategory.isIso_iff_bijective _).mpr hφ
  -- On the chart of `p⁻¹(W)`, the descent of `p` is the spectrum of the bijection `φ`.
  have hw : chartι σ U ≫ desc σ p hp = Spec.map (CommRingCat.ofHom φ) ≫ (hW y).fromSpec := by
    apply AffineInvariantQuotient.hom_ext_of_finite (A := Γ(X, U.val)) (G := G)
    rw [chartι_desc, AffineInvariantQuotient.projection_descOfFinite,
      AffineInvariantQuotient.projection_def, ← Spec.map_comp_assoc,
      ← IsAffineOpen.SpecMap_appLE_fromSpec p (hW y) U.property.1 le_rfl, ← Scheme.Hom.app_eq_appLE]
    -- the composite of `φ` with the inclusion of the invariants is `p.app (W y)` by definition
    rfl
  have hsq : IsPullback (chartι σ U) (Spec.map (CommRingCat.ofHom φ)) (desc σ p hp)
      (hW y).fromSpec := by
    refine (IsOpenImmersion.isPullback _ _ _ _ hw ?_).flip
    rw [IsAffineOpen.opensRange_fromSpec, desc_preimage_eq_opensRange_chartι hσ p hp U rfl]
  have : IsIso (pullback.snd (desc σ p hp) (hW y).fromSpec) := by
    rw [← hsq.isoPullback_inv_snd]
    infer_instance
  -- `𝒰.pullbackHom _ y` is by definition this projection
  exact (MorphismProperty.isomorphisms.iff _).mpr this

end UniversalProperty

/-! ### Functoriality of the quotient -/

section Map

variable {Y Z : Scheme.{u}} {τ : G →* Aut Y} {υ : G →* Aut Z}

variable (σ) in
/-- The morphism of quotients `X/G ⟶ Y/G` induced by a `G`-equivariant morphism `f : X ⟶ Y`. -/
noncomputable def map (hτ : HasInvariantAffineCover τ) (f : X ⟶ Y)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f ≫ (τ g).asIso.hom) : quotient σ ⟶ quotient τ :=
  desc σ (f ≫ projection τ hτ) fun g ↦ by rw [reassoc_of% hf g, asIso_hom_projection]

/-- The quotient projections are natural for equivariant morphisms. -/
@[reassoc (attr := simp)]
lemma projection_map (hσ : HasInvariantAffineCover σ) (hτ : HasInvariantAffineCover τ) (f : X ⟶ Y)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f ≫ (τ g).asIso.hom) :
    projection σ hσ ≫ map σ hτ f hf = f ≫ projection τ hτ :=
  projection_desc hσ _ _

/-- The identity induces the identity of the quotient. -/
@[simp]
lemma map_id (hσ : HasInvariantAffineCover σ) :
    map σ hσ (𝟙 X) (fun _ ↦ by rw [Category.comp_id, Category.id_comp]) = 𝟙 (quotient σ) :=
  hom_ext hσ (by rw [projection_map, Category.id_comp, Category.comp_id])

/-- The morphism induced by an equivariant morphism, followed by the descent of an invariant
morphism, is the descent of the composite. -/
@[reassoc (attr := simp)]
lemma map_desc (hτ : HasInvariantAffineCover τ) (f : X ⟶ Y)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f ≫ (τ g).asIso.hom) (f' : Y ⟶ Z)
    (hf' : ∀ g : G, (τ g).asIso.hom ≫ f' = f') :
    map σ hτ f hf ≫ desc τ f' hf' =
      desc σ (f ≫ f') (fun g ↦ by rw [reassoc_of% hf g, hf' g]) := by
  simp [map, desc_comp]

/-- The morphisms of quotients induced by equivariant morphisms compose. -/
@[reassoc (attr := simp)]
lemma map_comp_map (hτ : HasInvariantAffineCover τ) (hυ : HasInvariantAffineCover υ) (f : X ⟶ Y)
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f ≫ (τ g).asIso.hom) (f' : Y ⟶ Z)
    (hf' : ∀ g : G, (τ g).asIso.hom ≫ f' = f' ≫ (υ g).asIso.hom) :
    map σ hτ f hf ≫ map τ hυ f' hf' =
      map σ hυ (f ≫ f') (fun g ↦ by rw [reassoc_of% hf g, hf' g, Category.assoc]) := by
  simp [map, desc_comp]

/-- An equivariant isomorphism induces an isomorphism of quotients. -/
theorem isIso_map (hτ : HasInvariantAffineCover τ) (f : X ⟶ Y) [IsIso f]
    (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f ≫ (τ g).asIso.hom) : IsIso (map σ hτ f hf) := by
  have hσ : HasInvariantAffineCover σ := hτ.of_isPullback (π' := f ≫ projection τ hτ)
    (g := 𝟙 _) (.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) hf fun g ↦ by
      rw [reassoc_of% hf g, asIso_hom_projection]
  have hf' (g : G) : (τ g).asIso.hom ≫ inv f = inv f ≫ (σ g).asIso.hom := by
    rw [IsIso.comp_inv_eq, Category.assoc, hf, IsIso.inv_hom_id_assoc]
  exact ⟨map τ hσ (inv f) hf', hom_ext hσ (by simp), hom_ext hτ (by simp)⟩

/-- **Base change of the quotient by a finite group, reduced to the projection.** Let `π : X ⟶ S` be
a `G`-invariant morphism, and let `X'` be the base change of `X` along `g : S' ⟶ S`, with an action
of `G` over `S'` for which `f : X' ⟶ X` is equivariant. Then `X'` is also the base change of the
projection `X ⟶ X/G` along `X/G ×_S S' ⟶ X/G`. If every `G`-invariant `q : X' ⟶ X/G ×_S S'` which
exhibits `X'` as this base change identifies `X/G ×_S S'` with `X'/G`, then `X'/G` is the base
change of `X/G` along `g`. -/
theorem isPullback_map_of_isIso_desc (hσ : HasInvariantAffineCover σ) {X' S S' : Scheme.{u}}
    {σ' : G →* Aut X'} {f : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback f π' π g) (hf : ∀ a : G, (σ' a).asIso.hom ≫ f = f ≫ (σ a).asIso.hom)
    (hπ' : ∀ a : G, (σ' a).asIso.hom ≫ π' = π') (hπ : ∀ a : G, (σ a).asIso.hom ≫ π = π)
    (h : ∀ (q : X' ⟶ pullback (desc σ π hπ) g) (hq : ∀ a : G, (σ' a).asIso.hom ≫ q = q),
      IsPullback f q (projection σ hσ) (pullback.fst (desc σ π hπ) g) → IsIso (desc σ' q hq)) :
    IsPullback (map σ' hσ f hf) (desc σ' π' hπ') (desc σ π hπ) g := by
  have hσ' : HasInvariantAffineCover σ' := hσ.of_isPullback sq hf hπ'
  let q : X' ⟶ pullback (desc σ π hπ) g :=
    pullback.lift (f ≫ projection σ hσ) π' (by simp [sq.w])
  have hq (a : G) : (σ' a).asIso.hom ≫ q = q := by
    ext <;> simp [q, reassoc_of% hf a, hπ' a]
  have := h q hq (.of_bot (by simpa [q] using sq) (by simp [q]) (IsPullback.of_hasPullback _ g))
  refine .of_iso_pullback ⟨hom_ext hσ' (by simp [sq.w])⟩ (asIso (desc σ' q hq)) ?_ ?_ <;>
    exact hom_ext hσ' (by simp [q])

end Map

end Quotient

end TauCeti.InvariantQuotient
