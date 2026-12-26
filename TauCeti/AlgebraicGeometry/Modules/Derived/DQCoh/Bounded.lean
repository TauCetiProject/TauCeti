/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Bounded below complexes with quasi-coherent cohomology

Let `X` be a scheme. This file defines `TauCeti.AlgebraicGeometry.Coherent.DQCohPlus X`, written
`D⁺_QCoh(𝒪_X)`: the full subcategory of the derived category `D(𝒪_X)` of all `𝒪_X`-modules
consisting of the complexes with quasi-coherent cohomology sheaves that vanish in all sufficiently
negative degrees. It is the intersection of `D_QCoh(𝒪_X)` with the bounded below part of the
standard t-structure.

## Main results

* `DQCohPlus.mem_iff`: membership is membership in `D_QCoh(𝒪_X)` and boundedness below.
* `DQCohPlus.isTriangulated`: `D⁺_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`.
* `DQCohPlus.singleFunctor_obj_mem_iff`: a module sheaf placed in one degree lies in
  `D⁺_QCoh(𝒪_X)` if and only if it is quasi-coherent.
* `DQCohPlus.restrict`: derived restriction along an open immersion preserves `D⁺_QCoh`.
* `DQCohPlus.mapDerivedCategory_tildeFunctor_obj_iff`: for a commutative ring `A` and `M ∈ D(A)`,
  the complex `M~` lies in `D⁺_QCoh(𝒪_{Spec A})` if and only if `M` is bounded below.

## References

* [Stacks: Section 36.3](https://stacks.math.columbia.edu/tag/06YZ), complexes with quasi-coherent
  cohomology.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w w' u

section

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- `D⁺_QCoh(𝒪_X)`: the objects of the derived category of `𝒪_X`-modules whose cohomology sheaves
are quasi-coherent and vanish in all sufficiently negative degrees. -/
def DQCohPlus : ObjectProperty (DerivedCategory X.Modules) :=
  DQCoh X ⊓ TStructure.t.plus

variable {X} in
/-- An object of `D(𝒪_X)` lies in `D⁺_QCoh(𝒪_X)` if and only if it lies in `D_QCoh(𝒪_X)` and its
cohomology sheaves vanish in degrees `< n` for some `n`. -/
theorem DQCohPlus.mem_iff {K : DerivedCategory X.Modules} :
    DQCohPlus X K ↔ DQCoh X K ∧ ∃ n : ℤ, K.IsGE n :=
  Iff.rfl

/-- Membership in `D⁺_QCoh(𝒪_X)` is invariant under isomorphism in `D(𝒪_X)`. -/
instance : (DQCohPlus X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (DQCoh X ⊓ TStructure.t.plus).IsClosedUnderIsomorphisms

/-- `D⁺_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance DQCohPlus.isTriangulated : (DQCohPlus X).IsTriangulated :=
  inferInstanceAs (DQCoh X ⊓ TStructure.t.plus).IsTriangulated

variable {X} in
/-- A sheaf of modules placed in one degree lies in `D⁺_QCoh(𝒪_X)` if and only if it is
quasi-coherent. -/
@[simp]
theorem DQCohPlus.singleFunctor_obj_mem_iff (F : X.Modules) (n : ℤ) :
    DQCohPlus X ((singleFunctor X.Modules n).obj F) ↔ F.IsQuasicoherent :=
  ⟨fun h ↦ (DQCoh.singleFunctor_obj_mem_iff F n).1 h.1,
    fun h ↦ ⟨(DQCoh.singleFunctor_obj_mem_iff F n).2 h, n, inferInstance⟩⟩

end

/-- Derived restriction along an open immersion `f : U ⟶ X`, the functor `D(𝒪_X) ⥤ D(𝒪_U)` induced
by the exact restriction functor, sends `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(𝒪_U)`. -/
theorem DQCohPlus.restrict {X U : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} U.Modules] (f : U ⟶ X) [IsOpenImmersion f]
    {K : DerivedCategory X.Modules} (hK : DQCohPlus X K) :
    DQCohPlus U ((Scheme.Modules.restrictFunctor f).mapDerivedCategory.obj K) := by
  obtain ⟨hK, n, _⟩ := hK
  exact ⟨DQCoh.restrict f hK, n,
    (Scheme.Modules.restrictFunctor f).mapDerivedCategory.isGE_obj TStructure.t TStructure.t K n⟩

/-- For a commutative ring `A` and `M ∈ D(A)`, the image `M~` of `M` under the functor
`D(A) ⥤ D(𝒪_{Spec A})` induced by `M ↦ M~` lies in `D⁺_QCoh(𝒪_{Spec A})` if and only if `M` is
bounded below. -/
theorem DQCohPlus.mapDerivedCategory_tildeFunctor_obj_iff (A : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec A).Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
    (M : DerivedCategory (ModuleCat.{u} A)) :
    DQCohPlus (Spec A) ((tilde.functor A).mapDerivedCategory.obj M) ↔ ∃ m : ℤ, M.IsGE m := by
  simp only [DQCohPlus.mem_iff, DQCoh.mapDerivedCategory_tildeFunctor_obj, true_and,
    Functor.isGE_mapDerivedCategory_obj_iff]

end TauCeti.AlgebraicGeometry.Coherent
