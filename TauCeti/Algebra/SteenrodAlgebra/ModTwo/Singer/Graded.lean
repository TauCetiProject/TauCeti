/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.DirectSum.RestrictScalars
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Grading
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Basic

/-!
# The Singer construction on graded modules at the prime 2

Let `A` be the mod 2 Steenrod algebra. For a graded `A`-module `M` the Singer construction `R₊(M)`
is again a graded `A`-module, with `x^r ⊗ a` in degree `r + 1 + |a|`. This file makes `R₊` into an
exact functor from the category of graded `A`-modules to itself, and the augmentation
`ε : R₊(M) → M` into a natural transformation from it to the identity.

The Singer construction of a nonzero module has nonzero elements of arbitrarily negative degree,
also if `M` is bounded below.

## Main definitions

* `TauCeti.SingerModule.ModTwo.gradedFunctor`: the Singer construction as a functor on graded
  modules, given on objects by `TauCeti.SingerModule.ModTwo.gradedObj`.
* `TauCeti.SingerModule.ModTwo.gradedAugmentation`: the augmentation as a natural transformation.

## Main results

* `TauCeti.SingerModule.ModTwo.gradedFunctor_map_exact`: the functor is exact; it is additive and
  preserves finite limits and colimits.
* The components of the augmentation are epimorphisms.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

/-- The Singer construction of a graded module `M` over the mod 2 Steenrod algebra, as a graded
module: the element `x^r ⊗ a` has degree `r + 1 + |a|`. The underlying module is
`TauCeti.SingerModule M` by definition. -/
@[expose]
def gradedObj (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) :
    GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading :=
  gradedModuleOfSteenrodSq (SingerModule.grading fun d ↦ (M.grading.piece d).toAddSubgroup)
    fun i _ _ ↦ steenrodSq_smul_mem_grading (steenrodSq_smul_mem_piece M) i

/-- The homogeneous elements of the Singer construction of a graded module are those for the grading
`TauCeti.SingerModule.grading`. -/
theorem mem_gradedObj_piece_iff {M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading} {d : ℤ}
    {v : SingerModule M} : v ∈ (gradedObj M).grading.piece d ↔
      v ∈ SingerModule.grading (fun d ↦ (M.grading.piece d).toAddSubgroup) d :=
  Iff.rfl

/-- A subobject of the Singer construction of a graded module is homogeneous if and only if it is
homogeneous for the grading `TauCeti.SingerModule.grading`. -/
theorem isHomogeneous_gradedObj_iff {M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading}
    {P : Type*} [SetLike P (SingerModule M)] (U : P) :
    DirectSum.SetLike.IsHomogeneous (M := gradedObj M) (gradedObj M).grading.piece U ↔
      DirectSum.SetLike.IsHomogeneous
        (SingerModule.grading fun d ↦ (M.grading.piece d).toAddSubgroup) U :=
  isHomogeneous_gradedModuleOfSteenrodSq_iff _ _ U

/-- The element `x^r ⊗ a` has degree `d` if and only if `a` has degree `d - 1 - r`. -/
@[simp]
theorem single_mem_gradedObj_piece_iff {M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading}
    {d r : ℤ} {a : M} :
    single r a ∈ (gradedObj M).grading.piece d ↔ a ∈ M.grading.piece (d - 1 - r) :=
  single_mem_grading_iff

/-- The Singer construction as a functor on graded modules over the mod 2 Steenrod algebra. -/
@[expose]
def gradedFunctor : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading ⥤
    GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading where
  obj := gradedObj
  map {M N} f := GradedModuleCat.ofHom (M := gradedObj M) (N := gradedObj N) (map f.hom) <|
    LinearMap.isHomogeneous_def.2 fun d v hv ↦ by
      rw [add_zero]
      exact mem_gradedObj_piece_iff.2 <|
        map_mem_grading (fun _ _ ↦ GradedModuleCat.map_mem f) (mem_gradedObj_piece_iff.1 hv)
  map_id _ := GradedModuleCat.hom_ext map_id
  map_comp f g := GradedModuleCat.hom_ext (map_comp g.hom f.hom)

@[simp]
theorem gradedFunctor_obj (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) :
    gradedFunctor.obj M = gradedObj M :=
  rfl

/-- The underlying linear map of the map of Singer constructions induced by a graded map. -/
@[simp]
theorem hom_gradedFunctor_map {M N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading}
    (f : M ⟶ N) : (gradedFunctor.map f).hom = map f.hom :=
  rfl

instance : gradedFunctor.{v}.Additive where
  map_add {_ _ f g} := GradedModuleCat.hom_ext (ModTwo.map_add f.hom g.hom)

/-- **The Singer construction is exact** on graded modules over the mod 2 Steenrod algebra. -/
theorem gradedFunctor_map_exact
    {S : ShortComplex (GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading)} (hS : S.Exact) :
    (S.map gradedFunctor).Exact :=
  GradedModuleCat.exact_iff.2 (map_exact (GradedModuleCat.exact_iff.1 hS))

private theorem preservesFiniteLimitsAndColimits_gradedFunctor :
    PreservesFiniteLimits gradedFunctor.{v} ∧ PreservesFiniteColimits gradedFunctor.{v} :=
  ((Functor.exact_tfae gradedFunctor.{v}).out 2 4).mp fun _ hS ↦ gradedFunctor_map_exact hS

instance : PreservesFiniteLimits gradedFunctor.{v} :=
  preservesFiniteLimitsAndColimits_gradedFunctor.1

instance : PreservesFiniteColimits gradedFunctor.{v} :=
  preservesFiniteLimitsAndColimits_gradedFunctor.2

/-- The augmentation `ε : R₊(M) → M` of the Singer construction, as a natural transformation of
functors on graded modules over the mod 2 Steenrod algebra. -/
@[expose]
def gradedAugmentation : gradedFunctor.{v} ⟶ 𝟭 _ where
  app M := GradedModuleCat.ofHom (M := gradedObj M) (N := M) augmentation <|
    LinearMap.isHomogeneous_def.2 fun d v hv ↦ by
      rw [add_zero]
      exact augmentation_mem_of_mem_grading (steenrodSq_smul_mem_piece M) hv
  naturality _ _ f := GradedModuleCat.hom_ext (augmentation_comp_map f.hom)

/-- The underlying linear map of the graded augmentation is the augmentation. -/
@[simp]
theorem hom_gradedAugmentation_app (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) :
    (gradedAugmentation.app M).hom = augmentation (M := M) :=
  rfl

/-- The augmentation of the Singer construction of a graded module is an epimorphism. -/
instance (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) :
    Epi (gradedAugmentation.app M) :=
  (GradedModuleCat.epi_iff_surjective _).2 augmentation_surjective

end TauCeti.SingerModule.ModTwo
