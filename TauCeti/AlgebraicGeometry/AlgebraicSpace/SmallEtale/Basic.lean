/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.LocallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.CategoryTheory.Sites.JointlySurjective

/-!
# The small étale site of an algebraic space

The small étale site of an algebraic space `F` is the category `Spaces.AlgSpace.SmallEtale F` of
algebraic spaces étale over `F`, with the topology `Spaces.AlgSpace.smallEtaleTopology F` in which a
family of morphisms `Vᵢ ⟶ V` over `F` covers if it is jointly surjective on points,
`|V| = ⋃ φᵢ(|Vᵢ|)` (Stacks, Definition 66.18.2 (03G0)). Every morphism of
`SmallEtale F` is étale, so the members of a covering family are étale without further
assumption.

The objects are algebraic spaces and not only schemes, so that `F` itself is an object, the terminal
one, and the pullback of an object along a morphism `F' ⟶ F` of algebraic spaces is again of this
kind.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale`: the category of algebraic spaces étale
  over `F`. It has finite limits and is locally small.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.points`: the functor `V ↦ |V|` on it.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.smallEtaleTopology`: the étale topology on it.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofArrows_mem_smallEtaleTopology_iff`: a family covers
  exactly when it is jointly surjective on points.

## References

* [Stacks Project, Definition 66.18.2](https://stacks.math.columbia.edu/tag/03G0)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

universe u

variable (F : AlgSpace.{u})

/-- The category of algebraic spaces étale over the algebraic space `F`, with morphisms over `F`
(Stacks, Definition 66.18.2 (03G0)). -/
@[stacks 03G0]
abbrev SmallEtale : Type (u + 1) :=
  (IsEtaleSpace.inverseImage toPresheaf.{u}).Over ⊤ F

/-- The small étale site of an algebraic space is locally small. -/
instance locallySmall_smallEtale : LocallySmall.{u} (SmallEtale F) :=
  locallySmall_of_faithful (MorphismProperty.Over.forget _ ⊤ F ⋙ CategoryTheory.Over.forget F)

variable {F}

namespace SmallEtale

/-- The object of the small étale site of `F` given by an étale morphism `f : V ⟶ F`. -/
abbrev mk {V : AlgSpace.{u}} (f : V ⟶ F) (hf : IsEtaleSpace f.hom) : SmallEtale F :=
  MorphismProperty.Over.mk ⊤ f hf

/-- Every morphism of the small étale site is étale. -/
theorem isEtaleSpace_left {V W : SmallEtale F} (f : V ⟶ W) : IsEtaleSpace f.left.hom :=
  (IsEtaleSpace.inverseImage toPresheaf.{u}).of_postcomp f.left W.hom W.prop
    (by simpa only [MorphismProperty.Over.w] using V.prop)

/-- Fibre products in the small étale site of `F` are fibre products of presheaves. -/
theorem isPullback_iff {U V W T : SmallEtale F} {fst : U ⟶ V} {snd : U ⟶ W} {f : V ⟶ T}
    {g : W ⟶ T} :
    IsPullback fst snd f g ↔ IsPullback fst.left.hom snd.left.hom f.left.hom g.left.hom :=
  let G := MorphismProperty.Over.forget _ ⊤ F ⋙ CategoryTheory.Over.forget F ⋙ toPresheaf
  ⟨fun h ↦ h.map G, IsPullback.of_map_of_faithful G⟩

end SmallEtale

variable (F)

/-- The functor sending an algebraic space `V` étale over `F` to its set of points `|V|`, in the
form `points.obj V`; the bijection with `pointSet V` is `pointsHomeomorph`. -/
noncomputable abbrev SmallEtale.points : SmallEtale F ⥤ Type (u + 1) :=
  MorphismProperty.Over.forget _ ⊤ F ⋙ CategoryTheory.Over.forget F ⋙ AlgSpace.points ⋙
    CategoryTheory.forget TopCat

variable {F} in
/-- A point of `W` lies in the image of `(SmallEtale.points F).map f` exactly when it lies in the
image of `pointSet.map f`. -/
theorem SmallEtale.mem_range_points_map_iff {V W : SmallEtale F} (f : V ⟶ W)
    (p : (SmallEtale.points F).obj W) :
    p ∈ Set.range ((SmallEtale.points F).map f) ↔
      pointsHomeomorph W.left.obj p ∈ Set.range (pointSet.map f.left.hom) := by
  refine Iff.trans ?_ (pointsHomeomorph V.left.obj).surjective.exists.symm
  exact exists_congr fun q ↦ (pointsHomeomorph W.left.obj).injective.eq_iff.symm.trans
    (Eq.congr_left (pointsHomeomorph_map f.left.hom q))

/-- Families of morphisms of the small étale site that are jointly surjective on points are stable
under base change, because `|V ×_T W| ⟶ |V| ×_{|T|} |W|` is surjective. -/
instance isStableUnderBaseChange_comap_points :
    (Types.jointlySurjectivePrecoverage.comap (SmallEtale.points F)).IsStableUnderBaseChange :=
  isStableUnderBaseChange_comap_jointlySurjectivePrecoverage _ fun {V W T} f g _ x ↦ by
    let P := SmallEtale.points F
    have hx := congrArg (pointsHomeomorph T.left.obj)
      (ConcreteCategory.congr_hom (pullback.condition (f := P.map f) (g := P.map g)) x)
    obtain ⟨r, hr₁, hr₂⟩ := pointSet.exists_map_eq_map_eq
      (SmallEtale.isPullback_iff.1 (IsPullback.of_hasPullback f g))
      ((pointsHomeomorph_map f.left.hom _).symm.trans
        (hx.trans (pointsHomeomorph_map g.left.hom _)))
    obtain ⟨r, rfl⟩ := (pointsHomeomorph _).surjective r
    refine ⟨r, Types.ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
    · exact (ConcreteCategory.congr_hom (pullbackComparison_comp_fst P f g) r).trans
        ((pointsHomeomorph _).injective ((pointsHomeomorph_map _ r).trans hr₁))
    · exact (ConcreteCategory.congr_hom (pullbackComparison_comp_snd P f g) r).trans
        ((pointsHomeomorph _).injective ((pointsHomeomorph_map _ r).trans hr₂))

/-- The étale topology on the small étale site of an algebraic space `F`: the topology generated by
the families of morphisms `Vᵢ ⟶ V` that are jointly surjective on points. A sieve on `V` covers if
every point of `|V|` lies in the image of `|W|` for a member `W ⟶ V` of the sieve,
`mem_smallEtaleTopology_iff` (Stacks, Definition 66.18.2 (03G0), condition (3)). -/
@[stacks 03G0 "condition (3)"]
noncomputable def smallEtaleTopology : GrothendieckTopology (SmallEtale F) :=
  (Types.jointlySurjectivePrecoverage.comap (SmallEtale.points F)).toGrothendieck

variable {F}

/-- A sieve on an object `V` of the small étale site of `F` is a covering sieve if and only if
every point of `V` is the image of a point under a member of the sieve. -/
theorem mem_smallEtaleTopology_iff {V : SmallEtale F} (S : Sieve V) :
    S ∈ smallEtaleTopology F V ↔ ∀ p : pointSet V.left.obj, ∃ (W : SmallEtale F) (f : W ⟶ V)
      (q : pointSet W.left.obj), S f ∧ pointSet.map f.left.hom q = p := by
  refine Types.mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff.trans ?_
  simp only [SmallEtale.mem_range_points_map_iff, exists_and_left]
  exact ((pointsHomeomorph V.left.obj).surjective.forall (p := fun p ↦ ∃ (W : SmallEtale F)
    (f : W ⟶ V), S f ∧ p ∈ Set.range (pointSet.map f.left.hom))).symm

/-- A family of morphisms of the small étale site of `F` generates a covering sieve if and only if
it is jointly surjective on points. -/
theorem ofArrows_mem_smallEtaleTopology_iff {ι : Type*} {V : SmallEtale F}
    {W : ι → SmallEtale F} (f : ∀ i, W i ⟶ V) :
    Sieve.ofArrows W f ∈ smallEtaleTopology F V ↔
      ⋃ i, Set.range (pointSet.map (f i).left.hom) = .univ := by
  refine Types.ofArrows_mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff.trans ?_
  simp only [SmallEtale.mem_range_points_map_iff, Set.eq_univ_iff_forall, Set.mem_iUnion]
  exact ((pointsHomeomorph V.left.obj).surjective.forall
    (p := fun p ↦ ∃ i, p ∈ Set.range (pointSet.map (f i).left.hom))).symm

/-- A morphism of the small étale site of `F` generates a covering sieve if and only if it is
surjective on points. -/
theorem generate_singleton_mem_smallEtaleTopology_iff {V W : SmallEtale F} (f : W ⟶ V) :
    Sieve.generate (.singleton f) ∈ smallEtaleTopology F V ↔
      SurjectiveOnPoints f.left.hom := by
  rw [← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows, ofArrows_mem_smallEtaleTopology_iff,
    Set.iUnion_const, Set.range_eq_univ, SurjectiveOnPoints.iff_surjective_map]

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
