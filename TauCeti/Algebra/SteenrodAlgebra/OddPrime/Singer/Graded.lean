/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.DirectSum.RestrictScalars
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Grading
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Basic
import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Coinvariants

/-!
# The Singer construction on graded modules at an odd prime

Let `p` be an odd prime and `A` the mod `p` Steenrod algebra. For a graded `A`-module `M` the Singer
construction `R₊(M)` is again a graded `A`-module, with `t_d ⊗ a` in degree `d + 1 + |a|`, where
`t_(2 r) = y^r` and `t_(2 r + 1) = x y^r`. This file makes `R₊` into an exact functor from the
category of graded `A`-modules to itself, and the augmentation `ε : R₊(M) → M` into a natural
transformation from it to the identity.

The Singer construction of a nonzero module has nonzero elements of arbitrarily negative degree,
also if `M` is bounded below. Nevertheless every graded map from `R₊(M)` to a graded module `N`
which is bounded below factors uniquely through the augmentation. The assumption on `N` cannot be
dropped, by `TauCeti.SingerModule.OddPrime.not_exists_comp_augmentation_eq_id`.

## Main definitions

* `TauCeti.SingerModule.OddPrime.gradedFunctor`: the Singer construction as a functor on graded
  modules, given on objects by `TauCeti.SingerModule.OddPrime.gradedObj`.
* `TauCeti.SingerModule.OddPrime.gradedAugmentation`: the augmentation as a natural transformation.

## Main results

* `TauCeti.SingerModule.OddPrime.gradedFunctor_map_exact`: the functor is exact; it is additive and
  preserves finite limits and colimits.
* The components of the augmentation are epimorphisms.
* `TauCeti.SingerModule.OddPrime.existsUnique_gradedAugmentation_comp_eq`: graded maps from `R₊(M)`
  to a module which is bounded below factor uniquely through the augmentation.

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

namespace TauCeti.SingerModule.OddPrime

open OddPrimeSteenrodAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- The Singer construction of a graded module `M` over the mod `p` Steenrod algebra, as a graded
module: the element `t_d ⊗ a` has degree `d + 1 + |a|`. The underlying module is
`TauCeti.SingerModule M` by definition. -/
@[expose]
def gradedObj (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) :
    GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p) :=
  gradedModuleOfOperations (SingerModule.grading fun d ↦ (M.grading.piece d).toAddSubgroup)
    (fun _ _ ↦ bockstein_smul_mem_grading)
    fun i _ _ ↦ reducedPower_smul_mem_grading (bockstein_smul_mem_piece M)
      (reducedPower_smul_mem_piece M) i

/-- The homogeneous elements of the Singer construction of a graded module are those for the grading
`TauCeti.SingerModule.grading`. -/
theorem mem_gradedObj_piece_iff {M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    {d : ℤ} {v : SingerModule M} : v ∈ (gradedObj M).grading.piece d ↔
      v ∈ SingerModule.grading (fun d ↦ (M.grading.piece d).toAddSubgroup) d :=
  Iff.rfl

/-- A subobject of the Singer construction of a graded module is homogeneous if and only if it is
homogeneous for the grading `TauCeti.SingerModule.grading`. -/
theorem isHomogeneous_gradedObj_iff {M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    {P : Type*} [SetLike P (SingerModule M)] (U : P) :
    DirectSum.SetLike.IsHomogeneous (M := gradedObj M) (gradedObj M).grading.piece U ↔
      DirectSum.SetLike.IsHomogeneous
        (SingerModule.grading fun d ↦ (M.grading.piece d).toAddSubgroup) U :=
  isHomogeneous_gradedModuleOfOperations_iff _ _ _ U

/-- The element `t_r ⊗ a` has degree `d` if and only if `a` has degree `d - 1 - r`. -/
@[simp]
theorem single_mem_gradedObj_piece_iff
    {M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)} {d r : ℤ} {a : M} :
    single r a ∈ (gradedObj M).grading.piece d ↔ a ∈ M.grading.piece (d - 1 - r) :=
  single_mem_grading_iff

variable (p) in
/-- The Singer construction as a functor on graded modules over the mod `p` Steenrod algebra. -/
@[expose]
def gradedFunctor : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p) ⥤
    GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p) where
  obj := gradedObj
  map {M N} f := GradedModuleCat.ofHom (M := gradedObj M) (N := gradedObj N) (map f.hom) <|
    LinearMap.isHomogeneous_def.2 fun d v hv ↦ by
      rw [add_zero]
      exact mem_gradedObj_piece_iff.2 <|
        map_mem_grading (fun _ _ ↦ GradedModuleCat.map_mem f) (mem_gradedObj_piece_iff.1 hv)
  map_id _ := GradedModuleCat.hom_ext map_id
  map_comp f g := GradedModuleCat.hom_ext (map_comp g.hom f.hom)

@[simp]
theorem gradedFunctor_obj (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) :
    (gradedFunctor p).obj M = gradedObj M :=
  rfl

/-- The underlying linear map of the map of Singer constructions induced by a graded map. -/
@[simp]
theorem hom_gradedFunctor_map {M N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)}
    (f : M ⟶ N) : ((gradedFunctor p).map f).hom = map f.hom :=
  rfl

instance : (gradedFunctor.{v} p).Additive where
  map_add {_ _ f g} := GradedModuleCat.hom_ext (OddPrime.map_add f.hom g.hom)

/-- **The Singer construction is exact** on graded modules over the mod `p` Steenrod algebra. -/
theorem gradedFunctor_map_exact
    {S : ShortComplex (GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p))} (hS : S.Exact) :
    (S.map (gradedFunctor p)).Exact :=
  GradedModuleCat.exact_iff.2 (map_exact (GradedModuleCat.exact_iff.1 hS))

private theorem preservesFiniteLimitsAndColimits_gradedFunctor :
    PreservesFiniteLimits (gradedFunctor.{v} p) ∧ PreservesFiniteColimits (gradedFunctor.{v} p) :=
  ((Functor.exact_tfae (gradedFunctor.{v} p)).out 2 4).mp fun _ hS ↦ gradedFunctor_map_exact hS

instance : PreservesFiniteLimits (gradedFunctor.{v} p) :=
  preservesFiniteLimitsAndColimits_gradedFunctor.1

instance : PreservesFiniteColimits (gradedFunctor.{v} p) :=
  preservesFiniteLimitsAndColimits_gradedFunctor.2

variable (p) in
/-- The augmentation `ε : R₊(M) → M` of the Singer construction, as a natural transformation of
functors on graded modules over the mod `p` Steenrod algebra. -/
@[expose]
def gradedAugmentation : gradedFunctor.{v} p ⟶ 𝟭 _ where
  app M := GradedModuleCat.ofHom (M := gradedObj M) (N := M) (augmentation p) <|
    LinearMap.isHomogeneous_def.2 fun d v hv ↦ by
      rw [add_zero]
      exact augmentation_mem_of_mem_grading (bockstein_smul_mem_piece M)
        (reducedPower_smul_mem_piece M) hv
  naturality _ _ f := GradedModuleCat.hom_ext (LinearMap.ext (augmentation_map f.hom))

/-- The underlying linear map of the graded augmentation is the augmentation. -/
@[simp]
theorem hom_gradedAugmentation_app
    (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) :
    ((gradedAugmentation p).app M).hom = augmentation p (M := M) :=
  rfl

/-- The augmentation of the Singer construction of a graded module is an epimorphism. -/
instance (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) :
    Epi ((gradedAugmentation p).app M) :=
  (GradedModuleCat.epi_iff_surjective _).2 augmentation_surjective

/-- **Unique factorisation through the Singer augmentation.** Every graded map from the Singer
construction `R₊(M)` to a graded module which vanishes below some degree factors uniquely through
the augmentation `R₊(M) ⟶ M`. -/
theorem existsUnique_gradedAugmentation_comp_eq
    {M N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)} {b : ℤ}
    (hN : ∀ d < b, N.grading.piece d = ⊥) (u : (gradedFunctor p).obj M ⟶ N) :
    ∃! g : M ⟶ N, (gradedAugmentation p).app M ≫ g = u := by
  obtain ⟨g, hg, -⟩ := existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot
    (fun d ↦ (N.grading.piece d).toAddSubgroup) (bockstein_smul_mem_piece N)
    (reducedPower_smul_mem_piece N) (d₀ := b) (fun d hd ↦ by simp [hN d hd]) u.hom
  have hdeg : LinearMap.IsHomogeneous g M.grading.piece N.grading.piece 0 :=
    LinearMap.isHomogeneous_def.2 <|
      (forall_comp_augmentation_mem_iff (ℳ := fun d ↦ (M.grading.piece d).toAddSubgroup)
        (𝒩 := fun d ↦ (N.grading.piece d).toAddSubgroup) (bockstein_smul_mem_piece M)
        (reducedPower_smul_mem_piece M)).1 fun d v hv ↦ by
          rw [hg]
          exact LinearMap.isHomogeneous_def.1 u.isHomogeneous d v hv
  exact ⟨GradedModuleCat.ofHom g hdeg, GradedModuleCat.hom_ext hg,
    fun g' hg' ↦ (cancel_epi ((gradedAugmentation p).app M)).1
      (hg'.trans (GradedModuleCat.hom_ext hg).symm)⟩

end TauCeti.SingerModule.OddPrime
