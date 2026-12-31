/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.Topology.Sober

/-!
# The iso locus and centre of a morphism of schemes

For a morphism of schemes `f : X ⟶ Y`, being an isomorphism over an open of `Y` is local on `Y`,
so there is a largest open `f.isoLocus` of `Y` over which `f` is an isomorphism: the union of all
opens `U` with `f ∣_ U` an isomorphism. Its closed complement `f.centre` is the set of points of
`Y` over which `f` fails to be an isomorphism: a point lies in it exactly when `f` is an
isomorphism over none of its open neighbourhoods.

Over its iso locus a morphism induces isomorphisms of stalks, so it is quasi-finite at every point
lying over it. Conversely, a separated morphism with reduced source is an isomorphism over every
open over which it has a section with dense range. In particular, a proper birational morphism
with reduced source is an isomorphism near a point if it has a section with dense range over an
open neighbourhood of that point.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.isoLocus f`: the largest open of `Y` over which `f` is an
  isomorphism.
* `AlgebraicGeometry.Scheme.Hom.centre f`: its complement, a closed subset of `Y`.
* `AlgebraicGeometry.Scheme.Hom.exceptionalLocus f`: the inverse image of the centre, a closed
  subset of `X`.
* `AlgebraicGeometry.Scheme.Hom.liftOfRangeSubsetIsoLocus`: the lift through `f` of a morphism
  with range in the iso locus of `f`, unique by
  `AlgebraicGeometry.Scheme.Hom.eq_liftOfRangeSubsetIsoLocus`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ext_of_dense_preimage_isoLocus`: two lifts from a reduced
  scheme through a separated morphism agree if the preimage of its iso locus is dense.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_iSup`: an isomorphism over each of a
  family of opens is an isomorphism over their union.
* `AlgebraicGeometry.Scheme.Hom.le_isoLocus_iff`: an open lies in the iso locus exactly when `f`
  is an isomorphism over it.
* `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_isoLocus`: `f` is an isomorphism over its
  iso locus, that is, over the complement of its centre.
* `AlgebraicGeometry.Scheme.Hom.preimage_isoLocus_le_of_isPullback`: the inverse image of the
  iso locus lies in the iso locus after base change.
* `AlgebraicGeometry.Scheme.Hom.isPullback_of_isIso_of_range_subset_isoLocus`: a commutative
  square with an isomorphism on one side and the opposite side in the iso locus is cartesian.
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_iff`, `AlgebraicGeometry.Scheme.Hom.mem_centre_iff`:
  the pointwise descriptions of the two loci.
* `AlgebraicGeometry.Scheme.Hom.injOn_preimage_isoLocus`: `f` is injective on the preimage of
  its iso locus.
* `AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_mem_isoLocus`: a point over a closed point
  of `Y` lying in the iso locus is closed.
* `AlgebraicGeometry.Scheme.Hom.isClosed_centre`: the centre is closed.
* `AlgebraicGeometry.Scheme.Hom.centre_eq_empty_iff`: the centre is empty exactly when `f` is an
  isomorphism.
* `AlgebraicGeometry.Scheme.Hom.centre_comp`: the centre of a composite `f ≫ g` is the centre of
  `g` together with the image of the centre of `f`, for `f` surjective onto a reduced scheme.
* `AlgebraicGeometry.Scheme.Hom.comp_apply_mem_isoLocus`: `f ≫ g` is an isomorphism near the image
  of `x` if `f` is one near `f x` and `g` is one near `g (f x)`, for arbitrary `f` and `g`. The
  converse for `f` surjective onto a reduced scheme is
  `AlgebraicGeometry.Scheme.Hom.comp_apply_mem_isoLocus_iff`.
* `AlgebraicGeometry.Scheme.Hom.exceptionalLocus_comp`: the exceptional locus of a composite
  `f ≫ g`, for `f` surjective onto a reduced scheme, is that of `f` together with the inverse image
  of that of `g`.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mem_isoLocus` and
  `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_mem_isoLocus`: over the iso locus, `f` induces
  isomorphisms of stalks and is quasi-finite.
* `AlgebraicGeometry.Scheme.Hom.coheight_apply_of_mem_isoLocus`: over the iso locus, `f`
  preserves the coheight of points.
* `AlgebraicGeometry.Scheme.Hom.one_le_coheight_of_mem_exceptionalLocus_of_genericPoints_subset`: if
  the generic points of `X` lie over the iso locus, exceptional points have codimension at least
  one.
* `AlgebraicGeometry.Scheme.Hom.isDominant_of_mem_isoLocus`: a morphism to an irreducible scheme
  with nonempty iso locus is dominant.
* `AlgebraicGeometry.Scheme.Hom.le_isoLocus_of_isDominant_of_comp_eq_ι`: a separated morphism with
  reduced source is an isomorphism over an open over which it has a section with dense range.

## References

* [Stacks Project, Definition 29.52.11](https://stacks.math.columbia.edu/tag/0AAZ).
* `AlgebraicGeometry.Scheme.Hom.injOn_preimage_isoLocus` adapts
  `QPainleve/AlgebraicGeometry/Morphisms/IsoLocus.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
  The base-change comparison and the cartesian-square criterion adapt
  `QPainleve/AlgebraicGeometry/Morphisms/Pullback/IsoLocus.lean` from the same project.
  The stalk and section criteria adapt `QPainleve/AlgebraicGeometry/Morphisms/IsoLocus.lean`.
* `AlgebraicGeometry.Scheme.Hom.comp_apply_mem_isoLocus_iff` and
  `AlgebraicGeometry.Scheme.Hom.centre_comp` adapt `centre_comp` of
  [`QPainleve/AlgebraicGeometry/Morphisms/IsoLocus.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Morphisms/IsoLocus.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- A morphism that is an isomorphism over each of a family of opens is an isomorphism over their
union. -/
theorem isIso_morphismRestrict_iSup (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (H : ∀ i, IsIso (f ∣_ U i)) : IsIso (f ∣_ iSup U) :=
  IsZariskiLocalAtTarget.restrict_iSup (MorphismProperty.isomorphisms Scheme) H

/-- The *iso locus* of `f : X ⟶ Y`: the largest open of `Y` over which `f` is an isomorphism. -/
def isoLocus (f : X ⟶ Y) : Y.Opens :=
  ⨆ U : {U : Y.Opens // IsIso (f ∣_ U)}, U.val

/-- The iso locus is the union of the opens over which `f` is an isomorphism. -/
theorem isoLocus_def (f : X ⟶ Y) :
    f.isoLocus = ⨆ U : {U : Y.Opens // IsIso (f ∣_ U)}, U.val := by
  rw [isoLocus]

/-- `f` is an isomorphism over its iso locus. -/
instance isIso_morphismRestrict_isoLocus (f : X ⟶ Y) : IsIso (f ∣_ f.isoLocus) :=
  isIso_morphismRestrict_iSup f _ fun U ↦ U.property

/-- An open lies in the iso locus of `f` exactly when `f` is an isomorphism over it. -/
theorem le_isoLocus_iff (f : X ⟶ Y) {U : Y.Opens} : U ≤ f.isoLocus ↔ IsIso (f ∣_ U) :=
  ⟨fun h ↦ IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
      (inferInstanceAs (IsIso (f ∣_ f.isoLocus))) h,
    fun h ↦ le_iSup_of_le ⟨U, h⟩ le_rfl⟩

/-- A base change is an isomorphism over the inverse image of the original iso locus. -/
theorem preimage_isoLocus_le_of_isPullback (f : X ⟶ Y) {P Z : Scheme.{u}}
    {g : P ⟶ Z} {a : P ⟶ X} {b : Z ⟶ Y}
    (h : IsPullback g a b f) : b ⁻¹ᵁ f.isoLocus ≤ g.isoLocus :=
  g.le_isoLocus_iff.mpr ((h.flip.restrictTarget (le_refl (b ⁻¹ᵁ f.isoLocus))).isIso_snd_of_isIso
    (isIso_morphismRestrict_isoLocus f))

/-- A commutative square `i ≫ f = e ≫ j` whose left map `e` is an isomorphism and whose bottom map
`j` lands in the iso locus of `f` is cartesian: over its iso locus `f` changes nothing, so `A` is
the fibre product `X ×_Y B`. -/
theorem isPullback_of_isIso_of_range_subset_isoLocus (f : X ⟶ Y) {A B : Scheme.{u}}
    {i : A ⟶ X} {e : A ⟶ B} {j : B ⟶ Y} [IsIso e] (h : i ≫ f = e ≫ j)
    (hj : Set.range j ⊆ f.isoLocus) : IsPullback i e f j := by
  let U := f.isoLocus
  have hjU : Set.range j ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  have hiU : Set.range i ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    refine f.mem_preimage.mpr ?_
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    exact hj (Set.mem_range_self (e a))
  let i' := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι i hiU
  let j' := IsOpenImmersion.lift U.ι j hjU
  have hi' : i' ≫ (f ⁻¹ᵁ U).ι = i := IsOpenImmersion.lift_fac _ _ _
  have hj' : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hcomm : i' ≫ f ∣_ U = e ≫ j' := by
    refine (cancel_mono U.ι).mp ?_
    simpa only [Category.assoc, morphismRestrict_ι, ← Category.assoc i', hi', hj'] using h
  have hpb : IsPullback i' e (f ∣_ U) j' := .of_vert_isIso ⟨hcomm⟩
  simpa only [hi', hj'] using hpb.paste_horiz (isPullback_morphismRestrict f U).flip

/-- A point lies in the iso locus of `f` exactly when `f` is an isomorphism over one of its open
neighbourhoods. -/
theorem mem_isoLocus_iff (f : X ⟶ Y) {y : Y} :
    y ∈ f.isoLocus ↔ ∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U) :=
  ⟨fun hy ↦ ⟨f.isoLocus, hy, inferInstance⟩,
    fun ⟨_, hy, hU⟩ ↦ (f.le_isoLocus_iff.mpr hU) hy⟩

/-- The iso locus of `f` is the whole target exactly when `f` is an isomorphism. -/
@[simp]
theorem isoLocus_eq_top_iff (f : X ⟶ Y) : f.isoLocus = ⊤ ↔ IsIso f := by
  rw [eq_top_iff, le_isoLocus_iff]
  have h := IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (f := f) (fun _ : Unit ↦ ⊤) (by simp)
  exact ⟨fun hf ↦ h.mpr fun _ ↦ hf, fun hf ↦ h.mp hf ()⟩

/-- The *centre* of `f : X ⟶ Y`: the closed set of points of `Y` over which `f` is not an
isomorphism, the complement of `f.isoLocus`. -/
def centre (f : X ⟶ Y) : Set Y :=
  (f.isoLocus : Set Y)ᶜ

/-- The centre of `f` is the complement of its iso locus. -/
theorem centre_def (f : X ⟶ Y) : f.centre = (f.isoLocus : Set Y)ᶜ := by
  rw [centre]

/-- A point lies in the centre of `f` exactly when `f` is an isomorphism over none of its open
neighbourhoods. -/
theorem mem_centre_iff (f : X ⟶ Y) {y : Y} :
    y ∈ f.centre ↔ ∀ U : Y.Opens, y ∈ U → ¬IsIso (f ∣_ U) := by
  rw [centre_def, Set.mem_compl_iff, SetLike.mem_coe, mem_isoLocus_iff]
  push Not
  rfl

/-- The centre of a morphism is closed. -/
theorem isClosed_centre (f : X ⟶ Y) : IsClosed f.centre :=
  f.isoLocus.isOpen.isClosed_compl

/-- A singleton center of a morphism is a closed point. -/
theorem isClosed_singleton_of_centre_eq_singleton (f : X ⟶ Y) {y : Y} (h : f.centre = {y}) :
    IsClosed ({y} : Set Y) := h ▸ f.isClosed_centre

/-- `f` is an isomorphism over the complement of its centre. -/
@[simp]
theorem compl_centre (f : X ⟶ Y) : f.centreᶜ = f.isoLocus :=
  compl_compl _

/-- The isomorphism locus consists of the points outside the centre. -/
theorem mem_isoLocus_iff_notMem_centre (f : X ⟶ Y) {y : Y} :
    y ∈ f.isoLocus ↔ y ∉ f.centre := by
  rw [← SetLike.mem_coe, ← f.compl_centre, Set.mem_compl_iff]

/-- A morphism with singleton centre is an isomorphism away from that point. -/
theorem mem_isoLocus_of_centre_eq_singleton (f : X ⟶ Y) {q y : Y}
    (hc : f.centre = {q}) (hy : y ≠ q) : y ∈ f.isoLocus :=
  f.mem_isoLocus_iff_notMem_centre.mpr (by rw [hc]; exact hy)

/-- An open avoids the centre of `f` exactly when `f` is an isomorphism over it. -/
theorem disjoint_centre_iff (f : X ⟶ Y) {U : Y.Opens} :
    Disjoint (U : Set Y) f.centre ↔ IsIso (f ∣_ U) := by
  rw [centre_def, Set.disjoint_compl_right_iff_subset, ← le_isoLocus_iff]
  rfl

/-- The *exceptional locus* of `f : X ⟶ Y`: the set of points of `X` lying over the centre of `f`,
the complement of the largest open of `Y` over which `f` is an isomorphism. -/
def exceptionalLocus (f : X ⟶ Y) : Set X :=
  f ⁻¹' f.centre

/-- The exceptional locus is the preimage of the centre. -/
theorem exceptionalLocus_def (f : X ⟶ Y) : f.exceptionalLocus = f ⁻¹' f.centre :=
  (rfl)

/-- A point is exceptional exactly when `f` is not an isomorphism near its image. -/
@[simp, grind =]
theorem mem_exceptionalLocus_iff (f : X ⟶ Y) {x : X} :
    x ∈ f.exceptionalLocus ↔ f x ∉ f.isoLocus := by
  rw [f.mem_isoLocus_iff_notMem_centre, not_not, exceptionalLocus_def, Set.mem_preimage]

/-- A point is exceptional exactly when its image lies in the centre. -/
theorem mem_exceptionalLocus_iff_mem_centre (f : X ⟶ Y) {x : X} :
    x ∈ f.exceptionalLocus ↔ f x ∈ f.centre := by
  rw [exceptionalLocus_def, Set.mem_preimage]

/-- The exceptional locus is closed. -/
theorem isClosed_exceptionalLocus (f : X ⟶ Y) : IsClosed f.exceptionalLocus :=
  f.isClosed_centre.preimage f.continuous

/-- A set of points of `X` is carried into the iso locus of `f` exactly when it avoids the
exceptional locus of `f`. -/
theorem image_subset_isoLocus_iff (f : X ⟶ Y) {s : Set X} :
    f '' s ⊆ f.isoLocus ↔ Disjoint s f.exceptionalLocus := by
  rw [exceptionalLocus_def, ← compl_centre, Set.image_subset_iff, Set.preimage_compl,
    Set.subset_compl_iff_disjoint_right]

/-- A morphism is injective on the preimage of its iso locus. -/
theorem injOn_preimage_isoLocus (f : X ⟶ Y) : Set.InjOn f (f ⁻¹' (f.isoLocus : Set Y)) :=
  fun _ hx _ _ hxy ↦ (f.existsUnique_apply_eq_of_isIso_morphismRestrict f.isoLocus hx).unique
    rfl hxy.symm

/-- The fibre over a point in the isomorphism locus has at most one point. -/
theorem subsingleton_preimage_singleton_of_mem_isoLocus (f : X ⟶ Y) {y : Y}
    (hy : y ∈ f.isoLocus) : (f ⁻¹' {y}).Subsingleton := by
  intro a ha b hb
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
  have h : f a ∈ f.isoLocus := ha.symm ▸ hy
  have h' : f b ∈ f.isoLocus := hb.symm ▸ hy
  exact f.injOn_preimage_isoLocus h h' (ha.trans hb.symm)

/-- A point over a closed point of `Y` lying in the iso locus is closed: it is the whole fibre. -/
theorem isClosed_singleton_of_mem_isoLocus (f : X ⟶ Y) {x : X}
    (hfx : IsClosed ({f x} : Set Y)) (h : f x ∈ f.isoLocus) : IsClosed ({x} : Set X) := by
  rw [← (f.subsingleton_preimage_singleton_of_mem_isoLocus h).eq_singleton_of_mem
    (Set.mem_singleton (f x))]
  exact hfx.preimage f.continuous

/-- The centre of `f` is empty exactly when `f` is an isomorphism. -/
@[simp]
theorem centre_eq_empty_iff (f : X ⟶ Y) : f.centre = ∅ ↔ IsIso f := by
  rw [← isoLocus_eq_top_iff, centre_def, Set.compl_empty_iff, ← TopologicalSpace.Opens.coe_top,
    SetLike.coe_set_eq]

/-- A surjective morphism has empty exceptional locus exactly when it is an isomorphism. -/
@[simp]
theorem exceptionalLocus_eq_empty_iff (f : X ⟶ Y) [Surjective f] :
    f.exceptionalLocus = ∅ ↔ IsIso f := by
  rw [exceptionalLocus_def, ← centre_eq_empty_iff, ← Set.preimage_empty (f := f),
    f.surjective.preimage_injective.eq_iff]

/-- An isomorphism has no exceptional points. -/
@[simp]
theorem exceptionalLocus_eq_empty (f : X ⟶ Y) [IsIso f] : f.exceptionalLocus = ∅ :=
  f.exceptionalLocus_eq_empty_iff.mpr inferInstance

/-- **The iso locus of a composite, pointwise.** If `f` is an isomorphism near `f x` and `g` is an
isomorphism near `g (f x)`, then `f ≫ g` is an isomorphism near `g (f x)`. -/
theorem comp_apply_mem_isoLocus {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    (hf : f x ∈ f.isoLocus) (hg : g (f x) ∈ g.isoLocus) : (f ≫ g) x ∈ (f ≫ g).isoLocus := by
  -- Over its iso locus, `g` has an open whose preimage is the part of `f.isoLocus` lying there.
  obtain ⟨V, hV, hVf⟩ :=
    g.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict g.isoLocus f.isoLocus
  have hx : f x ∈ g ⁻¹ᵁ V := hVf ▸ ⟨hg, hf⟩
  refine (f ≫ g).mem_isoLocus_iff.mpr ⟨V, hx, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (f.le_isoLocus_iff.mp (hVf.le.trans inf_le_right))
    (g.le_isoLocus_iff.mp hV)

/-- **The iso locus of a composite with surjective first factor, pointwise.** For a surjective
`f : X ⟶ Y` onto a reduced scheme, the composite `f ≫ g` is an isomorphism near `g (f x)` exactly
when `f` is an isomorphism near `f x` and `g` is an isomorphism near `g (f x)`. -/
theorem comp_apply_mem_isoLocus_iff {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f]
    [IsReduced Y] {x : X} :
    (f ≫ g) x ∈ (f ≫ g).isoLocus ↔ f x ∈ f.isoLocus ∧ g (f x) ∈ g.isoLocus := by
  refine ⟨fun hx ↦ ?_, fun h ↦ comp_apply_mem_isoLocus f g h.1 h.2⟩
  -- Over the iso locus `U` of `f ≫ g`, the restriction of `f` is a surjective immersion onto a
  -- reduced scheme, hence an isomorphism, and then so is the restriction of `g`.
  let U := (f ≫ g).isoLocus
  have hcomp : IsIso (f ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U) :=
    morphismRestrict_comp f g U ▸ (f ≫ g).le_isoLocus_iff.mp le_rfl
  have : IsImmersion (f ∣_ (g ⁻¹ᵁ U)) := .of_comp _ (g ∣_ U)
  have : Surjective (f ∣_ (g ⁻¹ᵁ U)) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f _).flip ‹Surjective f›
  have : IsClosedImmersion (f ∣_ (g ⁻¹ᵁ U)) :=
    .of_isPreimmersion _ ((f ∣_ (g ⁻¹ᵁ U)).surjective.range_eq ▸ isClosed_univ)
  have hfIso : IsIso (f ∣_ (g ⁻¹ᵁ U)) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨f.le_isoLocus_iff.mpr hfIso hx,
    g.le_isoLocus_iff.mpr (IsIso.of_isIso_comp_left (f ∣_ (g ⁻¹ᵁ U)) _) hx⟩

/-- **The centre of a composite.** For a surjective `f : X ⟶ Y` onto a reduced scheme, for instance
a modification of a reduced scheme, the composite `f ≫ g` fails to be an isomorphism exactly over
the centre of `g` and over the image of the centre of `f`. -/
theorem centre_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y] :
    (f ≫ g).centre = g.centre ∪ g '' f.centre := by
  ext z
  rw [← not_iff_not, ← mem_isoLocus_iff_notMem_centre, Set.mem_union, not_or,
    ← mem_isoLocus_iff_notMem_centre]
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ :=
      ((f ≫ g).existsUnique_apply_eq_of_isIso_morphismRestrict _ hz).exists
    obtain ⟨hf, hg⟩ := (comp_apply_mem_isoLocus_iff f g).mp hz
    refine ⟨hg, ?_⟩
    rintro ⟨y, hy, h⟩
    -- `g` is injective over its iso locus, so `y = f x`.
    have hyg : g y ∈ g.isoLocus := by rwa [h]
    exact f.mem_isoLocus_iff_notMem_centre.mp hf (g.injOn_preimage_isoLocus hyg hg h ▸ hy)
  · rintro ⟨hz, hzf⟩
    obtain ⟨y, rfl⟩ := (g.existsUnique_apply_eq_of_isIso_morphismRestrict _ hz).exists
    obtain ⟨x, rfl⟩ := f.surjective y
    exact comp_apply_mem_isoLocus f g
      (f.mem_isoLocus_iff_notMem_centre.mpr fun h ↦ hzf ⟨_, h, rfl⟩) hz

/-- An exceptional point of a composite `f ≫ g` is exceptional for `f`, or its image is exceptional
for `g`. -/
theorem exceptionalLocus_comp_subset {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).exceptionalLocus ⊆ f.exceptionalLocus ∪ f ⁻¹' g.exceptionalLocus := by
  intro x hx
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, mem_exceptionalLocus_iff, not_or, not_not] at h
  exact (f ≫ g).mem_exceptionalLocus_iff.mp hx (comp_apply_mem_isoLocus f g h.1 h.2)

/-- **The exceptional locus of a composite.** For a surjective `f : X ⟶ Y` onto a reduced scheme,
for instance a modification of a reduced scheme, the exceptional locus of `f ≫ g` is that of `f`
together with the inverse image of that of `g`. -/
theorem exceptionalLocus_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f]
    [IsReduced Y] : (f ≫ g).exceptionalLocus = f.exceptionalLocus ∪ f ⁻¹' g.exceptionalLocus := by
  ext x
  simp only [Set.mem_union, Set.mem_preimage, mem_exceptionalLocus_iff,
    comp_apply_mem_isoLocus_iff, not_and_or]

/-- The stalk maps of `f` at the points lying over its iso locus are isomorphisms. -/
theorem isIso_stalkMap_of_mem_isoLocus (f : X ⟶ Y) {x : X} (hx : f x ∈ f.isoLocus) :
    IsIso (f.stalkMap x) :=
  ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f f.isoLocus ⟨x, hx⟩)).mp
    (((isIso_iff_isIso_stalkMap (f ∣_ f.isoLocus)).mp inferInstance).2 _)

/-- The lift through `f` of a morphism `j : B ⟶ Y` whose range lies in the iso locus of `f`: `j`
followed by the inverse of `f` over its iso locus. -/
noncomputable def liftOfRangeSubsetIsoLocus (f : X ⟶ Y) {B : Scheme.{u}} (j : B ⟶ Y)
    (hj : Set.range j ⊆ f.isoLocus) : B ⟶ X :=
  IsOpenImmersion.lift f.isoLocus.ι j (by rwa [Scheme.Opens.range_ι]) ≫
    inv (f ∣_ f.isoLocus) ≫ (f ⁻¹ᵁ f.isoLocus).ι

/-- The lift of `j` through `f` over its iso locus is a lift. -/
@[reassoc (attr := simp)]
theorem liftOfRangeSubsetIsoLocus_comp (f : X ⟶ Y) {B : Scheme.{u}} (j : B ⟶ Y)
    (hj : Set.range j ⊆ f.isoLocus) : f.liftOfRangeSubsetIsoLocus j hj ≫ f = j := by
  simp [liftOfRangeSubsetIsoLocus, ← morphismRestrict_ι]

/-- The lift of an open immersion through `f` over its iso locus is an open immersion. -/
instance isOpenImmersion_liftOfRangeSubsetIsoLocus (f : X ⟶ Y) {B : Scheme.{u}} (j : B ⟶ Y)
    [IsOpenImmersion j] (hj : Set.range j ⊆ f.isoLocus) :
    IsOpenImmersion (f.liftOfRangeSubsetIsoLocus j hj) := by
  dsimp only [liftOfRangeSubsetIsoLocus]
  infer_instance

/-- **Uniqueness of the lift over the iso locus.** Every lift of `j` through `f` is the lift
`f.liftOfRangeSubsetIsoLocus j hj`: it factors through the preimage of the iso locus, over which
`f` is an isomorphism. -/
theorem eq_liftOfRangeSubsetIsoLocus (f : X ⟶ Y) {B : Scheme.{u}} {j : B ⟶ Y}
    (hj : Set.range j ⊆ f.isoLocus) (h : B ⟶ X) (hh : h ≫ f = j) :
    h = f.liftOfRangeSubsetIsoLocus j hj := by
  have hh' : Set.range h ⊆ Set.range (f ⁻¹ᵁ f.isoLocus).ι := by
    rintro _ ⟨b, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      hh]
    exact hj ⟨b, rfl⟩
  rw [← IsOpenImmersion.lift_fac _ _ hh', liftOfRangeSubsetIsoLocus, ← Category.assoc]
  congr 1
  rw [IsIso.eq_comp_inv, ← cancel_mono f.isoLocus.ι]
  simp [hh]

/-- Two lifts from a reduced scheme through a separated morphism agree if the preimage
of its iso locus is dense. -/
theorem ext_of_dense_preimage_isoLocus {S : Scheme.{u}} [IsReduced X] (q : Y ⟶ S)
    [IsSeparated q] {a b : X ⟶ Y} (h : a ≫ q = b ≫ q)
    (hd : Dense ((a ≫ q) ⁻¹ᵁ q.isoLocus : Set X)) : a = b := by
  let U := (a ≫ q) ⁻¹ᵁ q.isoLocus
  have := Opens.isDominant_ι hd
  have hr : Set.range (U.ι ≫ a ≫ q) ⊆ q.isoLocus := Set.range_subset_iff.mpr fun x ↦ x.property
  apply ext_of_isDominant_of_isSeparated q h U.ι
  exact (q.eq_liftOfRangeSubsetIsoLocus hr _ (Category.assoc ..)).trans
    (q.eq_liftOfRangeSubsetIsoLocus hr _ (by rw [Category.assoc, h])).symm

/-- Precomposing the lift of `j` through `f` over its iso locus gives the lift of the composite. -/
@[reassoc]
theorem comp_liftOfRangeSubsetIsoLocus (f : X ⟶ Y) {B B' : Scheme.{u}} (k : B' ⟶ B) (j : B ⟶ Y)
    (hj : Set.range j ⊆ f.isoLocus) :
    k ≫ f.liftOfRangeSubsetIsoLocus j hj = f.liftOfRangeSubsetIsoLocus (k ≫ j)
      (.trans (by simp [Set.range_comp_subset_range]) hj) :=
  f.eq_liftOfRangeSubsetIsoLocus _ _ (by simp)

/-- A point of `X` over `j b` is the image of `b` under the lift of `j` through `f` over its iso
locus, since `f` is injective over the iso locus. -/
theorem liftOfRangeSubsetIsoLocus_apply_eq (f : X ⟶ Y) {B : Scheme.{u}} {j : B ⟶ Y}
    (hj : Set.range j ⊆ f.isoLocus) {b : B} {x : X} (hx : f x = j b) :
    f.liftOfRangeSubsetIsoLocus j hj b = x := by
  have hb : f (f.liftOfRangeSubsetIsoLocus j hj b) = j b := by
    rw [← Scheme.Hom.comp_apply, liftOfRangeSubsetIsoLocus_comp]
  refine f.injOn_preimage_isoLocus ?_ ?_ (hb.trans hx.symm)
  · rw [Set.mem_preimage, hb]; exact hj ⟨b, rfl⟩
  · rw [Set.mem_preimage, hx]; exact hj ⟨b, rfl⟩

/-- A point lying over the iso locus has the same coheight as its image: the stalk map there is
an isomorphism, and the coheight of a point is the Krull dimension of its local ring. -/
theorem coheight_apply_of_mem_isoLocus (f : X ⟶ Y) {x : X} (hx : f x ∈ f.isoLocus) :
    Order.coheight (f x) = Order.coheight x := by
  have := f.isIso_stalkMap_of_mem_isoLocus hx
  refine WithBot.coe_injective ?_
  rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

/-- If the generic points of the irreducible components of `X` lie over the iso locus of
`f : X ⟶ Y`, then every exceptional point of `f` has codimension at least one. -/
theorem one_le_coheight_of_mem_exceptionalLocus_of_genericPoints_subset (f : X ⟶ Y)
    (hf : genericPoints X ⊆ f ⁻¹ᵁ f.isoLocus) {x : X} (hx : x ∈ f.exceptionalLocus) :
    1 ≤ Order.coheight x :=
  Order.one_le_iff_pos.mpr <| Order.coheight_pos.mpr fun hmax ↦
    f.mem_exceptionalLocus_iff.mp hx (hf (TauCeti.isMax_iff_mem_genericPoints.mp hmax))

/-- A morphism to an irreducible scheme with nonempty iso locus is dominant: the iso locus is a
nonempty, hence dense, open subset of the target, and it lies in the range. -/
theorem isDominant_of_mem_isoLocus [PreirreducibleSpace Y] (f : X ⟶ Y) {y : Y}
    (hy : y ∈ f.isoLocus) : IsDominant f :=
  have := f.le_isoLocus_iff.mp le_rfl
  ⟨(f.isoLocus.isOpen.dense ⟨_, hy⟩).mono fun _ hx ↦
    (f.existsUnique_apply_eq_of_isIso_morphismRestrict _ hx).exists⟩

/-- A morphism is quasi-finite at the points lying over its iso locus. -/
theorem quasiFiniteAt_of_mem_isoLocus (f : X ⟶ Y) {x : X} (hx : f x ∈ f.isoLocus) :
    f.QuasiFiniteAt x :=
  have := f.isIso_stalkMap_of_mem_isoLocus hx
  RingHom.QuasiFinite.of_finite <| RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).2

/-- **A dense section over an open lies in the iso locus.** If a separated morphism `f` with
reduced source has, over an open `U` of its target, a section `s` with dense range, then `f` is an
isomorphism over `U`. -/
theorem le_isoLocus_of_isDominant_of_comp_eq_ι (f : X ⟶ Y) [IsReduced X] [IsSeparated f]
    {U : Y.Opens} (s : U.toScheme ⟶ X) [IsDominant s] (hs : s ≫ f = U.ι) :
    U ≤ f.isoLocus := by
  let H := (isPullback_morphismRestrict f U).flip
  -- `s` factors through `f ⁻¹ᵁ U` as a section `t` of `f ∣_ U`, again with dense range.
  let t := H.lift s (𝟙 U.toScheme) (by simpa using hs)
  have ht : t ≫ (f ⁻¹ᵁ U).ι = s := H.lift_fst _ _ _
  have : IsDominant (t ≫ (f ⁻¹ᵁ U).ι) := ht ▸ ‹IsDominant s›
  have : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t (f ⁻¹ᵁ U).ι
  exact f.le_isoLocus_iff.mpr (isIso_of_isDominant_of_comp_eq_id (s := t) (H.lift_snd _ _ _))

section

variable {T : Scheme.{u}} (f : X ⟶ Y)

/-- If `f` is an open immersion on a dense open, the preimage of its iso locus is dense. -/
theorem dense_preimage_isoLocus_of_isOpenImmersion_comp [IsReduced X] [IsSeparated f]
    (i : T ⟶ X) [IsDominant i] [IsOpenImmersion (i ≫ f)] :
    Dense (f ⁻¹ᵁ f.isoLocus : Set X) := by
  have h := f.le_isoLocus_of_isDominant_of_comp_eq_ι ((i ≫ f).isoOpensRange.inv ≫ i)
    (by rw [Category.assoc, isoOpensRange_inv_comp])
  refine i.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  exact h ⟨x, rfl⟩

/-- If the preimage of the iso locus is dense, a section over an open has dense image
in the inverse image of that open. -/
theorem exists_isDominant_section_of_dense_preimage_isoLocus
    (hd : Dense (f ⁻¹ᵁ f.isoLocus : Set X)) {V : Y.Opens} (s : V.toScheme ⟶ X)
    (hs : s ≫ f = V.ι) :
    ∃ t : V.toScheme ⟶ (f ⁻¹ᵁ V).toScheme, t ≫ (f ⁻¹ᵁ V).ι = s ∧
      t ≫ f ∣_ V = 𝟙 _ ∧ IsDominant t := by
  let H := (isPullback_morphismRestrict f V).flip
  let t := H.lift s (𝟙 V.toScheme) (by simpa using hs)
  have ht : t ≫ (f ⁻¹ᵁ V).ι = s := H.lift_fst _ _ _
  refine ⟨t, ht, H.lift_snd _ _ _, ⟨(hd.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap).mono ?_⟩⟩
  intro x hx
  refine ⟨(f ∣_ V) x, (f ⁻¹ᵁ V).ι.injective ?_⟩
  refine (f.existsUnique_apply_eq_of_isIso_morphismRestrict f.isoLocus
    (f.mem_preimage.mp hx)).unique ?_ rfl
  rw [← comp_apply t, ht, ← comp_apply s, hs]
  exact morphismRestrict_base_coe f V x

variable [IsSeparated f]

/-- When the preimage of the iso locus is dense, an open lies in the iso locus precisely
when `f` admits a section over it. The section need not have dense image in `X`. -/
theorem le_isoLocus_iff_exists_section [IsReduced X] (hd : Dense (f ⁻¹ᵁ f.isoLocus : Set X))
    {V : Y.Opens} :
    V ≤ f.isoLocus ↔ ∃ s : V.toScheme ⟶ X, s ≫ f = V.ι := by
  constructor
  · intro h
    exact ⟨_, f.liftOfRangeSubsetIsoLocus_comp V.ι (by rwa [Opens.range_ι])⟩
  rintro ⟨s, hs⟩
  obtain ⟨t, -, ht, hdom⟩ := f.exists_isDominant_section_of_dense_preimage_isoLocus hd s hs
  exact f.le_isoLocus_iff.mpr (isIso_of_isDominant_of_comp_eq_id ht)

/-- An open immersion into `X` remains an open immersion after composition with `f` exactly
when its composite lands in the iso locus, provided the latter has dense preimage. -/
theorem isOpenImmersion_comp_iff_of_dense_preimage_isoLocus
    (hd : Dense (f ⁻¹ᵁ f.isoLocus : Set X)) (i : T ⟶ X) [IsOpenImmersion i] :
    IsOpenImmersion (i ≫ f) ↔ i.opensRange ≤ f ⁻¹ᵁ f.isoLocus := by
  constructor
  · intro hi
    let V := (i ≫ f).opensRange
    obtain ⟨t, ht, htf, hdom⟩ := f.exists_isDominant_section_of_dense_preimage_isoLocus hd
      (V := V) ((i ≫ f).isoOpensRange.inv ≫ i) (by rw [Category.assoc, isoOpensRange_inv_comp])
    have : IsOpenImmersion (t ≫ (f ⁻¹ᵁ V).ι) := by rw [ht]; infer_instance
    have : IsIso t := (isIso_iff_isOpenImmersion_and_surjective t).mpr
      ⟨IsOpenImmersion.of_comp _ (f ⁻¹ᵁ V).ι, surjective_of_isDominant_of_comp_eq_id htf⟩
    have hr : V ≤ f.isoLocus := f.le_isoLocus_iff.mpr (isIso_of_hom_comp_eq_id t htf)
    rintro _ ⟨x, rfl⟩
    exact hr ⟨x, rfl⟩
  · intro h
    have hr : Set.range i ⊆ Set.range (f ⁻¹ᵁ f.isoLocus).ι := by
      rw [Opens.range_ι]
      exact h
    rw [← IsOpenImmersion.lift_fac _ _ hr, Category.assoc]
    infer_instance

end

end AlgebraicGeometry.Scheme.Hom

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- Two points have the same image under a morphism with singleton centre if and only if
they are equal or both belong to the fibre over that centre. -/
theorem apply_eq_iff_of_centre_eq_singleton {X Y : Scheme.{u}} (c : X ⟶ Y) {q : Y}
    (hc : c.centre = {q}) (x y : X) :
    c x = c y ↔ x = y ∨ (x ∈ c ⁻¹' {q} ∧ y ∈ c ⁻¹' {q}) := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hxy
    by_cases hxq : c x = q
    · exact Or.inr ⟨hxq, hxy ▸ hxq⟩
    · left
      have hxiso := c.mem_isoLocus_of_centre_eq_singleton hc hxq
      exact c.subsingleton_preimage_singleton_of_mem_isoLocus hxiso rfl hxy.symm
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact hx.trans hy.symm

end AlgebraicGeometry.Scheme.Hom
