/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens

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
* `AlgebraicGeometry.Scheme.Hom.liftOfRangeSubsetIsoLocus`: the lift through `f` of a morphism
  with range in the iso locus of `f`, unique by
  `AlgebraicGeometry.Scheme.Hom.eq_liftOfRangeSubsetIsoLocus`.

## Main results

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
* `AlgebraicGeometry.Scheme.Hom.isClosed_centre`: the centre is closed.
* `AlgebraicGeometry.Scheme.Hom.centre_eq_empty_iff`: the centre is empty exactly when `f` is an
  isomorphism.
* `AlgebraicGeometry.Scheme.Hom.centre_comp`: the centre of a composite `f ≫ g` is the centre of
  `g` together with the image of the centre of `f`, for `f` surjective onto a reduced scheme and
  `g` separated and universally closed.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mem_isoLocus` and
  `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_mem_isoLocus`: over the iso locus, `f` induces
  isomorphisms of stalks and is quasi-finite.
* `AlgebraicGeometry.Scheme.Hom.eq_of_comp_eq_of_dense_preimage_isoLocus`: two morphisms from a
  reduced scheme with the same composite with a separated morphism `p` are equal if the points
  mapped to the iso locus of `p` are dense.
* `AlgebraicGeometry.Scheme.Hom.coheight_apply_of_mem_isoLocus`: over the iso locus, `f`
  preserves the coheight of points.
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
* `AlgebraicGeometry.Scheme.Hom.centre_comp` adapts `centre_comp` of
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
    (h : IsPullback g a b f) : b ⁻¹ᵁ f.isoLocus ≤ g.isoLocus := by
  let U := f.isoLocus
  have he : g ⁻¹ᵁ (b ⁻¹ᵁ U) = g ⁻¹ᵁ (b ⁻¹ᵁ U) ⊓ a ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← comp_preimage, ← comp_preimage, h.w, inf_idem]
  have hr := isPullback_resLE h (US := U) (UT := f ⁻¹ᵁ U)
    (UX := b ⁻¹ᵁ U) le_rfl le_rfl he
  apply g.le_isoLocus_iff.mpr
  simpa only [resLE_eq_morphismRestrict] using
    hr.isIso_fst_of_isIso (by simpa only [resLE_eq_morphismRestrict] using
      isIso_morphismRestrict_isoLocus f)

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

/-- A set of points of `X` is carried into the iso locus of `f` exactly when it avoids the preimage
of the centre of `f`. -/
theorem image_subset_isoLocus_iff (f : X ⟶ Y) {s : Set X} :
    f '' s ⊆ f.isoLocus ↔ Disjoint s (f ⁻¹' f.centre) := by
  rw [← compl_centre, Set.image_subset_iff, Set.preimage_compl, Set.subset_compl_iff_disjoint_right]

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

/-- The centre of `f` is empty exactly when `f` is an isomorphism. -/
@[simp]
theorem centre_eq_empty_iff (f : X ⟶ Y) : f.centre = ∅ ↔ IsIso f := by
  rw [← isoLocus_eq_top_iff, centre_def, Set.compl_empty_iff, ← TopologicalSpace.Opens.coe_top,
    SetLike.coe_set_eq]

/-- **The centre of a composite.** For a surjective `f : X ⟶ Y` onto a reduced scheme and a
separated, universally closed `g : Y ⟶ Z`, for instance a composite of two proper birational
contractions, the composite `f ≫ g` fails to be an isomorphism exactly over the centre of `g` and
over the image of the centre of `f`. -/
theorem centre_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y]
    [IsSeparated g] [UniversallyClosed g] : (f ≫ g).centre = g.centre ∪ g '' f.centre := by
  apply compl_injective
  ext z
  simp only [Set.compl_union, Set.mem_inter_iff, compl_centre, SetLike.mem_coe]
  constructor
  · intro hz
    -- Over the iso locus `U` of `f ≫ g`, the restriction of `f` is a surjective closed immersion
    -- onto a reduced scheme, hence an isomorphism, and then so is the restriction of `g`.
    let U := (f ≫ g).isoLocus
    have hcomp : IsIso (f ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U) :=
      morphismRestrict_comp f g U ▸ (f ≫ g).le_isoLocus_iff.mp le_rfl
    have : IsClosedImmersion (f ∣_ (g ⁻¹ᵁ U)) := .of_comp _ (g ∣_ U)
    have : Surjective (f ∣_ (g ⁻¹ᵁ U)) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict f _).flip ‹Surjective f›
    have hfIso : IsIso (f ∣_ (g ⁻¹ᵁ U)) := isIso_of_isClosedImmersion_of_surjective _
    have hgIso : IsIso (g ∣_ U) := IsIso.of_isIso_comp_left (f ∣_ (g ⁻¹ᵁ U)) _
    refine ⟨g.le_isoLocus_iff.mpr hgIso hz, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rw [centre_def] at hy
    exact hy (f.le_isoLocus_iff.mpr hfIso (g.mem_preimage.mpr hz))
  · rintro ⟨hz, hImage⟩
    -- Away from the closed set `g(f.centre)`, both restrictions are isomorphisms.
    let W : Z.Opens := ⟨(g '' f.centre)ᶜ, (g.isClosedMap _ f.isClosed_centre).isOpen_compl⟩
    let U := g.isoLocus ⊓ W
    have hV : g ⁻¹ᵁ U ≤ f.isoLocus := fun y hy ↦ by
      by_contra hnot
      exact (g.mem_preimage.mp hy).2 ⟨y, by rwa [centre_def], rfl⟩
    refine (f ≫ g).mem_isoLocus_iff.mpr ⟨U, ⟨hz, hImage⟩, ?_⟩
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (f.le_isoLocus_iff.mp hV) (g.le_isoLocus_iff.mp inf_le_left)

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

/-- **Lifts are unique.** Two morphisms `h₁ h₂ : X ⟶ Y'` from a reduced scheme whose composites with
a separated morphism `p : Y' ⟶ Y` are equal are equal if the points of `X` which are mapped to the
iso locus of `p` are dense. -/
theorem eq_of_comp_eq_of_dense_preimage_isoLocus {Y' : Scheme.{u}} (p : Y' ⟶ Y) [IsReduced X]
    [IsSeparated p] {h₁ h₂ : X ⟶ Y'} (e : h₁ ≫ p = h₂ ≫ p)
    (hd : Dense ((h₁ ≫ p) ⁻¹' (p.isoLocus : Set Y))) : h₁ = h₂ := by
  let U := (h₁ ≫ p) ⁻¹ᵁ p.isoLocus
  have : IsDominant U.ι := Opens.isDominant_ι (by rwa [Scheme.Hom.coe_preimage])
  have hU : Set.range (U.ι ≫ h₁ ≫ p) ⊆ p.isoLocus := by
    rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, Scheme.Hom.comp_preimage]
    exact U.ι_preimage_self
  refine ext_of_isDominant_of_isSeparated p e U.ι ?_
  rw [p.eq_liftOfRangeSubsetIsoLocus hU (U.ι ≫ h₁) (Category.assoc _ _ _),
    p.eq_liftOfRangeSubsetIsoLocus hU (U.ι ≫ h₂) (by rw [Category.assoc, e])]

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
