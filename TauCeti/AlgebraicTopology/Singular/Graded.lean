/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.HomologyPretheory
public import TauCeti.CategoryTheory.GradedObject

/-!
# Singular homology as a graded object

This file collects the singular homology of a space in all degrees into one graded object
`H_*(X; R)`, functorial in `X` (`TauCeti.gradedSingularHomology`), and likewise the reduced homology
`H_*(X, x₀; R)` of a pointed space, taken relative to the basepoint
(`TauCeti.gradedReducedSingularHomology`).

The constant map `X → {x₀}` splits the homology sequence of the pair `(X, x₀)`. So `H_*(X, x₀; R)`
is a summand of `H_*(X; R)`, included by `TauCeti.gradedReducedSingularHomologyι`, naturally in
pointed maps. It lies in the kernel of the map induced by `X → {x₀}`. No hypothesis on the basepoint
is needed.

## Main definitions

* `TauCeti.gradedSingularHomology`: the functor `X ↦ H_*(X; R)`.
* `TauCeti.gradedSingularHomologyπ`: the map `H_*(X; R) ⟶ H_*(X, A; R)` of a pair.
* `TauCeti.gradedReducedSingularHomology`, `TauCeti.gradedReducedSingularHomologyMap`: the graded
  object `H_*(X, x₀; R)` and the maps induced by pointed maps, functorially
  (`TauCeti.gradedReducedSingularHomologyMap_id`, `TauCeti.gradedReducedSingularHomologyMap_comp`).
* `TauCeti.gradedReducedSingularHomologyι`: the inclusion `H_*(X, x₀; R) ⟶ H_*(X; R)`.

## Main results

* `TauCeti.gradedReducedSingularHomologyι_comp_gradedSingularHomologyπ`,
  `TauCeti.gradedReducedSingularHomologyι_comp_map_const` and
  `TauCeti.gradedSingularHomologyπ_comp_gradedReducedSingularHomologyι`: the inclusion is a
  section of `H_*(X; R) ⟶ H_*(X, x₀; R)`, is killed by constant maps, and is given by the projection
  of `H_*(X; R)` away from the class of the basepoint. These determine it.
* `TauCeti.gradedReducedSingularHomologyι_naturality`: the inclusion is natural in pointed maps.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, on the reduced homology of a pointed space.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]

section Preadditive

variable [Preadditive C] [CategoryWithHomology C] (R : C)

/-- Singular homology `H_*(X; R)` as a functor to graded objects. -/
abbrev gradedSingularHomology : TopCat.{w} ⥤ GradedObject ℕ C :=
  Functor.pi' fun n ↦ (AlgebraicTopology.singularHomologyFunctor C n).obj R

/-- The map `H_*(X; R) ⟶ H_*(X, A; R)` of graded objects from the homology of the ambient space of a
pair to the relative homology, given by `TopPair.singularHomologyπ` in each degree. -/
abbrev gradedSingularHomologyπ (P : TopPair.{w}) :
    (gradedSingularHomology R).obj P.fst ⟶ fun n ↦ P.singularHomology R n :=
  fun n ↦ P.singularHomologyπ R n

/-- The reduced homology `H_*(X, x₀; R)` of a pointed space, relative to its basepoint, as a graded
object. -/
abbrev gradedReducedSingularHomology (X : Type w) [TopologicalSpace X] (x₀ : X) :
    GradedObject ℕ C :=
  fun n ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology R n

/-- The map `H_*(X, x₀; R) ⟶ H_*(Y, y₀; R)` of graded objects induced by a pointed map. -/
abbrev gradedReducedSingularHomologyMap {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    gradedReducedSingularHomology R X x₀ ⟶ gradedReducedSingularHomology R Y y₀ :=
  fun n ↦ TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f)
    (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀})) R n

/-- The identity of a pointed space induces the identity on its reduced homology. -/
@[simp]
theorem gradedReducedSingularHomologyMap_id {X : Type w} [TopologicalSpace X] (x₀ : X) :
    gradedReducedSingularHomologyMap R (ContinuousMap.id X) (ContinuousMap.id_apply x₀) = 𝟙 _ := by
  funext n
  rw [GradedObject.categoryOfGradedObjects_id, ← TopPair.singularHomologyMap_id]
  exact congrArg (TopPair.singularHomologyMap · R n) (TopPair.ofSubsetMap_id _)

/-- The map induced on reduced homology by a composite of pointed maps is the composite of the
induced maps. -/
@[reassoc]
theorem gradedReducedSingularHomologyMap_comp {X Y Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z} (f : C(X, Y))
    (hf : f x₀ = y₀) (g : C(Y, Z)) (hg : g y₀ = z₀) :
    gradedReducedSingularHomologyMap R (g.comp f) ((congrArg g hf).trans hg) =
      gradedReducedSingularHomologyMap R f hf ≫ gradedReducedSingularHomologyMap R g hg := by
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R n) (TopPair.ofSubsetMap_comp _ _ _ _ _)

end Preadditive

variable [Abelian C] (R : C) (X : Type w) [TopologicalSpace X] (x₀ : X)

/-- The retraction of `X` onto the basepoint. -/
private def basepointRetraction : (TopPair.ofSubset (X := TopCat.of X) {x₀}).fst ⟶
    (TopPair.ofSubset (X := TopCat.of X) {x₀}).snd :=
  TopCat.ofHom (ContinuousMap.const X (⟨x₀, rfl⟩ : ({x₀} : Set X)))

variable {X x₀} in
private theorem map_basepointRetraction : (TopPair.ofSubset (X := TopCat.of X) {x₀}).map ≫
    basepointRetraction X x₀ = 𝟙 _ :=
  TopCat.ext fun _ ↦ Subsingleton.elim (α := ({x₀} : Set X)) _ _

/-- The splitting of the homology sequence of `(X, x₀)` by the constant map. -/
private def basepointSplitting (n : ℕ) : ((TopPair.ofSubset (X := TopCat.of X)
    {x₀}).singularHomologyShortComplex R n).Splitting :=
  TopPair.singularHomologySplittingOfRetraction _ (basepointRetraction X x₀)
    map_basepointRetraction n

private theorem basepointSplitting_r (n : ℕ) : (basepointSplitting R X x₀ n).r =
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (basepointRetraction X x₀) :=
  TopPair.singularHomologySplittingOfRetraction_r _ _ _ n

/-- The inclusion `H_*(X, x₀; R) ⟶ H_*(X; R)` of the reduced homology: the section of
`H_*(X; R) ⟶ H_*(X, x₀; R)` given by the constant map at the basepoint, through the splitting
`TopPair.singularHomologySplittingOfRetraction`. It is defined on the relative homology,
unlike `TauCeti.reducedSingularHomologyι`, which includes the kernel of the augmentation in degree
zero and is the identity in positive degrees. -/
def gradedReducedSingularHomologyι :
    gradedReducedSingularHomology R X x₀ ⟶ (gradedSingularHomology R).obj (TopCat.of X) :=
  fun n ↦ (basepointSplitting R X x₀ n).s

private theorem gradedReducedSingularHomologyι_apply (n : ℕ) :
    gradedReducedSingularHomologyι R X x₀ n = (basepointSplitting R X x₀ n).s :=
  rfl

/-- `gradedReducedSingularHomologyι` is a section of the map from absolute to relative homology. -/
@[reassoc (attr := simp)]
theorem gradedReducedSingularHomologyι_comp_gradedSingularHomologyπ :
    gradedReducedSingularHomologyι R X x₀ ≫
      gradedSingularHomologyπ R (TopPair.ofSubset (X := TopCat.of X) {x₀}) = 𝟙 _ := by
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, gradedReducedSingularHomologyι_apply,
    GradedObject.categoryOfGradedObjects_id]
  exact (basepointSplitting R X x₀ n).s_g

/-- Constant maps vanish on the reduced homology. For the map `X → {x₀}` this says that the reduced
homology lies in the kernel of the map it induces. -/
@[reassoc (attr := simp)]
theorem gradedReducedSingularHomologyι_comp_map_const {Y : Type w} [TopologicalSpace Y] (y : Y) :
    gradedReducedSingularHomologyι R X x₀ ≫
      (gradedSingularHomology R).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  funext n
  have h := (basepointSplitting R X x₀ n).s_r
  rw [basepointSplitting_r] at h
  -- A constant map factors through the retraction onto the basepoint.
  have hy : TopCat.ofHom (ContinuousMap.const X y) = basepointRetraction X x₀ ≫
      TopCat.ofHom (ContinuousMap.const _ y) := rfl
  have hn : (gradedSingularHomology R).map (TopCat.ofHom (ContinuousMap.const X y)) n =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (basepointRetraction X x₀) ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (ContinuousMap.const _ y)) := by
    rw [hy, Functor.map_comp, GradedObject.categoryOfGradedObjects_comp, Functor.pi'_map,
      Functor.pi'_map]
  rw [GradedObject.categoryOfGradedObjects_comp, gradedReducedSingularHomologyι_apply, hn,
    reassoc_of% h, zero_comp, GradedObject.zero_apply]

/-- The projection `H_*(X; R) ⟶ H_*(X, x₀; R)` followed by the inclusion of the reduced homology is
the identity minus the map induced by the constant map at the basepoint. -/
@[reassoc]
theorem gradedSingularHomologyπ_comp_gradedReducedSingularHomologyι :
    gradedSingularHomologyπ R (TopPair.ofSubset (X := TopCat.of X) {x₀}) ≫
        gradedReducedSingularHomologyι R X x₀ =
      𝟙 _ - (gradedSingularHomology R).map (TopCat.ofHom (ContinuousMap.const X x₀)) := by
  funext n
  have h := (basepointSplitting R X x₀ n).g_s
  rw [basepointSplitting_r] at h
  rw [GradedObject.sub_apply, GradedObject.categoryOfGradedObjects_comp,
    GradedObject.categoryOfGradedObjects_id, gradedReducedSingularHomologyι_apply, Functor.pi'_map]
  -- The constant map at `x₀` is the retraction onto the basepoint followed by its inclusion.
  exact h.trans (congrArg (𝟙 _ - ·) (Functor.map_comp _ _ _).symm)

variable {X x₀}

/-- The inclusion of the reduced homology is natural in pointed maps. -/
@[reassoc]
theorem gradedReducedSingularHomologyι_naturality {Y : Type w} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    gradedReducedSingularHomologyMap R f hf ≫ gradedReducedSingularHomologyι R Y y₀ =
      gradedReducedSingularHomologyι R X x₀ ≫ (gradedSingularHomology R).map (TopCat.ofHom f) := by
  funext n
  have h := TopPair.singularHomologySplittingOfRetraction_s_naturality R
    (basepointRetraction X x₀) map_basepointRetraction (basepointRetraction Y y₀)
    map_basepointRetraction (TopPair.ofSubsetMap (TopCat.ofHom f)
      (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀}))
    (TopCat.ext fun _ ↦ Subsingleton.elim (α := ({y₀} : Set Y)) _ _) n
  rw [TopPair.ofSubsetMap_fst] at h
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    gradedReducedSingularHomologyι_apply, gradedReducedSingularHomologyι_apply, Functor.pi'_map,
    basepointSplitting, basepointSplitting]
  exact h.symm

end TauCeti
