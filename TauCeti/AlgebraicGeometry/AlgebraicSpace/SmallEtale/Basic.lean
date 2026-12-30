/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# The small étale site of an algebraic space

The small étale site of an algebraic space `F` is the category `Spaces.AlgSpace.SmallEtale F` of
algebraic spaces étale over `F`, with the topology `Spaces.AlgSpace.smallEtaleTopology F` in which a
family of morphisms `Vᵢ ⟶ V` over `F` covers if it is jointly surjective on points,
`|V| = ⋃ φᵢ(|Vᵢ|)` (Stacks, Definition 66.18.2 (03G0)). Every morphism of
`SmallEtale F` is étale, so the members of a covering family are étale without further
assumption.

The objects are algebraic spaces and not only schemes, so that the category has fibre products and
the pullback of an object along a morphism `F' ⟶ F` of algebraic spaces is again of this kind.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale`: the category of algebraic spaces étale
  over `F`. It has finite limits.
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
  ⟨fun h ↦ h.map G, fun h ↦ .of_map G (G.map_injective ((G.map_comp _ _).trans
    (h.w.trans (G.map_comp _ _).symm))) h⟩

end SmallEtale

variable (F)

/-- The étale topology on the small étale site of an algebraic space `F`: a sieve on `V` covers if
every point of `|V|` lies in the image of `|W|` for a member `W ⟶ V` of the sieve
(Stacks, Definition 66.18.2 (03G0), condition (3)). -/
@[stacks 03G0 "condition (3)"]
def smallEtaleTopology : GrothendieckTopology (SmallEtale F) where
  sieves V := {S | ∀ p : pointSet V.left.obj, ∃ (W : SmallEtale F) (f : W ⟶ V)
    (q : pointSet W.left.obj), S f ∧ pointSet.map f.left.hom q = p}
  top_mem' V p := ⟨V, 𝟙 V, p, trivial, congrFun pointSet.map_id p⟩
  pullback_stable' V V' S g hS p := by
    obtain ⟨W, f, q, hf, hq⟩ := hS (pointSet.map g.left.hom p)
    obtain ⟨r, hr, -⟩ := pointSet.exists_map_eq_map_eq
      (SmallEtale.isPullback_iff.1 (IsPullback.of_hasPullback g f)) hq.symm
    refine ⟨pullback g f, pullback.fst g f, r, ?_, hr⟩
    rw [Sieve.pullback_apply, pullback.condition]
    exact S.downward_closed hf _
  transitive' V S hS R hR p := by
    obtain ⟨W, f, q, hf, rfl⟩ := hS p
    obtain ⟨W', g, r, hg, rfl⟩ := hR hf q
    exact ⟨W', g ≫ f, r, hg, (pointSet.map_map _ _ r).symm⟩

variable {F}

/-- A sieve on an object `V` of the small étale site of `F` is a covering sieve if and only if
every point of `V` is the image of a point under a member of the sieve. -/
theorem mem_smallEtaleTopology_iff {V : SmallEtale F} (S : Sieve V) :
    S ∈ smallEtaleTopology F V ↔ ∀ p : pointSet V.left.obj, ∃ (W : SmallEtale F) (f : W ⟶ V)
      (q : pointSet W.left.obj), S f ∧ pointSet.map f.left.hom q = p :=
  Iff.rfl

/-- A family of morphisms of the small étale site of `F` generates a covering sieve if and only if
it is jointly surjective on points. -/
theorem ofArrows_mem_smallEtaleTopology_iff {ι : Type*} {V : SmallEtale F}
    {W : ι → SmallEtale F} (f : ∀ i, W i ⟶ V) :
    Sieve.ofArrows W f ∈ smallEtaleTopology F V ↔
      ⋃ i, Set.range (pointSet.map (f i).left.hom) = .univ := by
  rw [mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, Set.mem_range, Sieve.mem_ofArrows_iff]
  refine forall_congr' fun p ↦ ⟨?_, fun ⟨i, q, hq⟩ ↦ ⟨_, f i, q, ⟨i, 𝟙 _, by simp⟩, hq⟩⟩
  rintro ⟨W', _, q, ⟨i, a, rfl⟩, rfl⟩
  exact ⟨i, pointSet.map a.left.hom q, pointSet.map_map _ _ q⟩

/-- A morphism of the small étale site of `F` generates a covering sieve if and only if it is
surjective on points. -/
theorem generate_singleton_mem_smallEtaleTopology_iff {V W : SmallEtale F} (f : W ⟶ V) :
    Sieve.generate (.singleton f) ∈ smallEtaleTopology F V ↔
      SurjectiveOnPoints f.left.hom := by
  rw [← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows, ofArrows_mem_smallEtaleTopology_iff,
    Set.iUnion_const, Set.range_eq_univ, SurjectiveOnPoints.iff_surjective_map]

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
