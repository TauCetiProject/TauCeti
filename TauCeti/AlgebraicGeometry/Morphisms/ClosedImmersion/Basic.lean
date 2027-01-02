/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sets.Opens

/-!
# Closed immersions over a base

Mathlib's `IsClosedImmersion.lift` factors a scheme morphism through a closed immersion
when the defining ideal vanishes on the source. The factor remains over the same base.
When the morphism is itself a closed immersion, so is the lift
(`AlgebraicGeometry.IsClosedImmersion.isClosedImmersion_lift`).
This file packages that lift in `Over S`, for use with structure maps of group schemes.
The factor exists exactly when the ideal vanishes on the source
(`TauCeti.exists_over_comp_eq_iff_ker_le_ker`).
Sections over a base with at most one point are also closed immersions.

A closed immersion `s` that is surjective on global sections stays so when read on the closed
subscheme `V(ker s)` (`AlgebraicGeometry.Scheme.Hom.ker_subschemeι_appTop_surjective`).

A closed immersion also preserves the height of every point for the specialization order
(`AlgebraicGeometry.Scheme.Hom.height_apply_eq_height`): the closure of a point of the source is
carried homeomorphically onto the closure of its image. So the dimension of the closure of a point
can be computed in a closed subscheme or in the ambient scheme alike.

The inclusion of an open subscheme is a closed immersion exactly when its underlying set is
closed (an instance when closedness is recorded by `Fact`), so every member of a
pairwise-disjoint open cover has a closed-immersion inclusion.
These inclusions support clopen decompositions.
An immersion which is both open and closed has a bundled clopen range
(`AlgebraicGeometry.Scheme.Hom.clopensRange`), and every closed immersion `i : Z ⟶ X` has a
canonical open complement `X \ Z` (`AlgebraicGeometry.Scheme.Hom.closedComplOpens`) through which
any morphism with image disjoint from `Z` factors
(`AlgebraicGeometry.Scheme.Hom.closedComplOpensLift`).

## Provenance

`AlgebraicGeometry.Scheme.Hom.exists_ideal_le_ker_iff_factors` is adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean`
(`New.Variety.exists_ideal_le_ker_iff_factors`).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- A section over a base with at most one point is a closed immersion. -/
instance isClosedImmersion_section [Subsingleton S] (x : Over.mk (𝟙 S) ⟶ X) :
    IsClosedImmersion x.left :=
  isClosedImmersion_of_comp_eq_id X.hom x.left (Over.w x)

/-- Factor a morphism over `S` through a closed immersion over `S`, when the defining ideal
of the immersion vanishes on the morphism. -/
noncomputable def closedImmersionOverLift (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) : Z ⟶ X :=
  Over.homMk (IsClosedImmersion.lift i.left f.left h) (by
    rw [← i.w, ← Category.assoc, IsClosedImmersion.lift_fac, f.w])

/-- The underlying scheme morphism of the lift is Mathlib's closed-immersion lift. -/
@[simp]
theorem closedImmersionOverLift_left (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) :
    (closedImmersionOverLift i f h).left = IsClosedImmersion.lift i.left f.left h := (rfl)

/-- The lift factors the original morphism over the base. -/
@[reassoc (attr := simp)]
theorem closedImmersionOverLift_comp (i : X ⟶ Y) (f : Z ⟶ Y)
    [IsClosedImmersion i.left] (h : i.left.ker ≤ f.left.ker) :
    closedImmersionOverLift i f h ≫ i = f := by
  ext
  simp

/-- A morphism over `S` factors through a closed immersion over `S` if and only if the defining
ideal of the immersion vanishes on the morphism. -/
theorem exists_over_comp_eq_iff_ker_le_ker (i : X ⟶ Y) (f : Z ⟶ Y) [IsClosedImmersion i.left] :
    (∃ g : Z ⟶ X, g ≫ i = f) ↔ i.left.ker ≤ f.left.ker := by
  refine ⟨?_, fun h ↦ ⟨closedImmersionOverLift i f h, closedImmersionOverLift_comp i f h⟩⟩
  rintro ⟨g, rfl⟩
  exact Scheme.Hom.le_ker_comp g.left i.left

end TauCeti

/-- The lift of a closed immersion `g` along a closed immersion `f` is a closed immersion. -/
instance AlgebraicGeometry.IsClosedImmersion.isClosedImmersion_lift {X Y Z : Scheme}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion f] [IsClosedImmersion g] (H : f.ker ≤ g.ker) :
    IsClosedImmersion (IsClosedImmersion.lift f g H) :=
  have : IsClosedImmersion (IsClosedImmersion.lift f g H ≫ f) := by
    rw [IsClosedImmersion.lift_fac]
    infer_instance
  .of_comp_isClosedImmersion _ f

namespace AlgebraicGeometry.Scheme.Hom

open TopologicalSpace

/-- The range of a scheme morphism which is both an open and a closed immersion. -/
def clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s] [IsClosedImmersion s] :
    Clopens X :=
  ⟨s.opensRange, by rw [coe_opensRange]; exact s.isClosedEmbedding.isClosed_range,
    s.opensRange.isOpen⟩

/-- The open underlying the clopen range is the open range. -/
@[simp]
theorem clopensRange_toOpens {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] : s.clopensRange.toOpens = s.opensRange :=
  (rfl)

/-- The set underlying the clopen range is the range on points. -/
@[simp]
theorem coe_clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] : (s.clopensRange : Set X) = Set.range s :=
  coe_opensRange s

/-- Membership in the clopen range is membership in the range on points. -/
@[simp]
theorem mem_clopensRange {U X : Scheme.{u}} (s : U ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] {x : X} : x ∈ s.clopensRange ↔ x ∈ Set.range s := by
  rw [← SetLike.mem_coe, coe_clopensRange]

/-- The canonical open complement `X \ Z` of a closed immersion `i : Z ⟶ X`. -/
def closedComplOpens {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

@[simp]
theorem coe_closedComplOpens {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    (i.closedComplOpens : Set X) = (Set.range i)ᶜ := (rfl)

@[simp]
theorem mem_closedComplOpens {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {x : X} :
    x ∈ i.closedComplOpens ↔ x ∉ Set.range i := Iff.rfl

/-- The image of a closed immersion and the image of the inclusion of its canonical open complement
are complementary subsets of the ambient scheme. -/
theorem isCompl_range_closedComplOpens {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    IsCompl (Set.range i) (Set.range i.closedComplOpens.ι) := by
  rw [Scheme.Opens.range_ι, coe_closedComplOpens]
  exact isCompl_compl

/-- A morphism `j : U ⟶ X` whose image is disjoint from a closed immersion `i : Z ⟶ X` lifts
canonically to the open complement `X \ Z`. -/
noncomputable def closedComplOpensLift {U X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j)) :
    U ⟶ i.closedComplOpens.toScheme :=
  IsOpenImmersion.lift i.closedComplOpens.ι j <| by
    rw [Scheme.Opens.range_ι, coe_closedComplOpens]
    exact hij.symm.subset_compl_right

/-- The lift to the open complement `X \ Z` followed by the inclusion `X \ Z ⟶ X` recovers `j`. -/
@[reassoc (attr := simp)]
theorem closedComplOpensLift_comp_ι {U X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) (hij : Disjoint (Set.range i) (Set.range j)) :
    i.closedComplOpensLift j hij ≫ i.closedComplOpens.ι = j :=
  IsOpenImmersion.lift_fac _ _ _

/-- Restricting a morphism `u : V ⟶ X` along open complements of closed immersions `i : Z ⟶ X`
and `i' : Z' ⟶ V` with `u ⁻¹' Set.range i = Set.range i'`. -/
noncomputable def closedComplOpensRestrict {V X Z Z' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (u : V ⟶ X) (i' : Z' ⟶ V) [IsClosedImmersion i']
    (hpre : u ⁻¹' Set.range i = Set.range i') :
    i'.closedComplOpens.toScheme ⟶ i.closedComplOpens.toScheme :=
  i.closedComplOpensLift (i'.closedComplOpens.ι ≫ u) <| by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨v, hv⟩
    have hmem : i'.closedComplOpens.ι v ∈ u ⁻¹' Set.range i := by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hv]
      exact Set.mem_range_self z
    rw [hpre] at hmem
    exact i'.isCompl_range_closedComplOpens.disjoint.le_bot ⟨hmem, Set.mem_range_self v⟩

/-- The restriction `V \ Z' ⟶ X \ Z` forms a pullback square with `u : V ⟶ X` and the open
complement inclusions. -/
theorem isPullback_closedComplOpensRestrict {V X Z Z' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (u : V ⟶ X) (i' : Z' ⟶ V) [IsClosedImmersion i']
    (hpre : u ⁻¹' Set.range i = Set.range i') :
    IsPullback i'.closedComplOpens.ι (i.closedComplOpensRestrict u i' hpre) u
      i.closedComplOpens.ι :=
  (IsOpenImmersion.isPullback (i.closedComplOpensRestrict u i' hpre) i'.closedComplOpens.ι
    i.closedComplOpens.ι u (i.closedComplOpensLift_comp_ι _ _).symm <| by
      ext v
      simp only [Scheme.Opens.opensRange_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage,
        mem_closedComplOpens]
      exact not_congr (Set.ext_iff.1 hpre v)).flip

/-- A closed immersion preserves the height of points for the specialization order, that is, the
dimension of the closure of a point, since its underlying map is a closed embedding. -/
@[simp]
theorem height_apply_eq_height {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f] (x : X) :
    Order.height (f x) = Order.height x :=
  f.isClosedEmbedding.height_apply_eq_height x

variable {X Z : Scheme.{u}}

/-- A nonempty open in a closed subscheme strictly enlarges a disjoint open of the
ambient scheme, with inverse image contained in the chosen open of the subscheme. -/
theorem exists_lt_and_preimage_le (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens)
    (hU : Disjoint (U : Set X) (Set.range i)) (W : Z.Opens) (hW : (W : Set Z).Nonempty) :
    ∃ V : X.Opens, U < V ∧ i ⁻¹ᵁ V ≤ W := by
  let P : X.Opens := ⟨(i.base '' (W : Set Z)ᶜ)ᶜ,
    (i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have outside (z : Z) : i z ∉ U := fun hz ↦
    (Set.disjoint_left.mp hU) hz ⟨z, rfl⟩
  refine ⟨U ⊔ P, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hW
    refine lt_of_le_of_ne le_sup_left fun he ↦ outside z ?_
    rw [he, TopologicalSpace.Opens.mem_sup]
    refine Or.inr fun ⟨w, hw, heq⟩ ↦ hw ?_
    rwa [i.isClosedEmbedding.injective heq]
  · intro z hz
    rw [Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_sup] at hz
    obtain hz | hz := hz
    · exact (outside z hz).elim
    · by_contra h
      exact hz ⟨z, h, rfl⟩

/-- For a closed immersion `i : Z ⟶ X` and `a : Spec S ⟶ X`, there is an ideal `I` of `S`
(finitely generated if `i` is locally of finite presentation) such that `Spec γ ≫ a` factors
through `i` iff `I ≤ RingHom.ker γ`. -/
theorem exists_ideal_le_ker_iff_factors {S : Type*} [CommRing S] {X Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] (a : Spec (CommRingCat.of S) ⟶ X) :
    ∃ I : Ideal S,
      (LocallyOfFinitePresentation i → I.FG) ∧
      ∀ ⦃B : Type _⦄ [CommRing B] (γ : S →+* B),
        I ≤ RingHom.ker γ ↔
          ∃ l : Spec (CommRingCat.of B) ⟶ Z, l ≫ i = Spec.map (CommRingCat.ofHom γ) ≫ a := by
  obtain ⟨I, e, he⟩ :
      ∃ (I : Ideal S) (e : Limits.pullback i a ≅ Spec (CommRingCat.of (S ⧸ I))),
        Limits.pullback.snd i a = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
    (IsClosedImmersion.Spec_iff (f := Limits.pullback.snd i a)).mp inferInstance
  refine ⟨I, fun _ ↦ ?_, fun B _ γ ↦ ⟨fun hI ↦ ?_, fun ⟨l, hl⟩ x hx ↦ ?_⟩⟩
  · have h_scheme :
        LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
      rw [← e.inv_comp_eq.mpr he]
      infer_instance
    have : Algebra.FinitePresentation S (S ⧸ I) := HasRingHomProperty.Spec_iff.mp h_scheme
    simpa using Algebra.FinitePresentation.ker_fG_of_surjective
      (Ideal.Quotient.mkₐ S I) Ideal.Quotient.mk_surjective
  · refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I γ fun _ h ↦
      RingHom.mem_ker.mp (hI h))) ≫ e.inv ≫ Limits.pullback.fst i a, ?_⟩
    have hcomp : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        CommRingCat.ofHom (Ideal.Quotient.lift I γ fun _ h ↦ RingHom.mem_ker.mp (hI h)) =
        CommRingCat.ofHom γ := by
      rw [← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
    simp only [Category.assoc, Limits.pullback.condition, he, Iso.inv_hom_id_assoc,
      ← Spec.map_comp_assoc, hcomp]
  · let u : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (S ⧸ I)) :=
      Limits.pullback.lift l (Spec.map (CommRingCat.ofHom γ)) hl ≫ e.hom
    have hu : u ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom γ) := by
      rw [Category.assoc, ← he, Limits.pullback.lift_snd]
    have h_factor : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage u =
        CommRingCat.ofHom γ := Spec.map_inj.mp (by simpa using hu)
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hx] using
      (ConcreteCategory.congr_hom h_factor x).symm

/-- If a closed immersion `s : Z ⟶ X` is surjective on global sections, then so is the inclusion of
the closed subscheme `V(ker s)` that it defines. -/
theorem ker_subschemeι_appTop_surjective (s : Z ⟶ X) [IsClosedImmersion s]
    (hs : Function.Surjective s.appTop) : Function.Surjective s.ker.subschemeι.appTop := by
  have := IsClosedImmersion.isIso_lift s _ s.ker.ker_subschemeι.symm
  rw [← IsClosedImmersion.lift_fac s s.ker.subschemeι s.ker.ker_subschemeι.ge, comp_appTop,
    ConcreteCategory.coe_comp]
  -- `appTop` abbreviates `app ⊤`, for which Mathlib registers the `IsIso` instance.
  exact (ConcreteCategory.bijective_of_isIso ((IsClosedImmersion.lift s _ _).app ⊤)).2.comp hs

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Opens

/-- The inclusion of an open subscheme is a closed immersion exactly when its underlying set is
closed. -/
@[simp]
theorem isClosedImmersion_ι_iff {X : Scheme} (U : X.Opens) :
    IsClosedImmersion U.ι ↔ IsClosed (U : Set X) := by
  rw [IsClosedImmersion.iff_isPreimmersion, range_ι]
  exact and_iff_right inferInstance

/-- The inclusion of an open subscheme whose underlying set is closed is a closed immersion, as an
instance for a clopen subscheme recorded by `Fact`. -/
instance isClosedImmersion_ι_of_fact_isClosed {X : Scheme} (U : X.Opens)
    [h : Fact (IsClosed (U : Set X))] : IsClosedImmersion U.ι :=
  U.isClosedImmersion_ι_iff.mpr h.out

end AlgebraicGeometry.Scheme.Opens

namespace TauCeti

namespace AlgebraicGeometry

/-- Every inclusion in a pairwise-disjoint open cover is a closed immersion. -/
theorem isClosedImmersion_ι_of_pairwiseDisjoint_iSup_eq_top {X : Scheme} {J : Type*}
    (U : J → X.Opens)
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) (j : J) :
    IsClosedImmersion (U j).ι :=
  (U j).isClosedImmersion_ι_iff.mpr
    (TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top
      U hcover hdisj j).isClosed

end AlgebraicGeometry

end TauCeti
