/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.KFlat
import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# Unbounded affine K-flat resolution checks

These examples exercise the native free cellular resolution and its natural augmentation on
arbitrary unbounded complexes. The degreewise associated sheaf of a complex of free modules with
zero differentials is K-flat, and the complex with one copy of `ℤ` in every integer degree gives
an example unbounded in both directions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex CochainComplex
open TauCeti.AlgebraicGeometry

universe u

section FreeResolution

variable (R : CommRingCat.{u}) (K L : CochainComplex (ModuleCat.{u} R) ℤ)

example : IsKFlat ((kFlatResolutionFunctor
    (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).obj K) :=
  inferInstance

example : QuasiIso ((kFlatResolutionNatTrans
    (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).app K) :=
  inferInstance

example : IsKFlat (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj
    ((kFlatResolutionFunctor
      (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).obj K)) :=
  inferInstance

example : QuasiIso (((tilde.functor R).mapHomologicalComplex (.up ℤ)).map
    ((kFlatResolutionNatTrans
      (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R) (ModuleCat.adj R).counit).app K)) :=
  inferInstance

-- Naturality of the mapped augmentation, using the native resolution's action on morphisms.
example (f : K ⟶ L) :
    let E := forget (ModuleCat.{u} R) ⋙ ModuleCat.free R
    let p := (ModuleCat.adj R).counit
    let F := (tilde.functor R).mapHomologicalComplex (.up ℤ)
    F.map ((kFlatResolutionFunctor E p).map f) ≫ F.map ((kFlatResolutionNatTrans E p).app L) =
      F.map ((kFlatResolutionNatTrans E p).app K) ≫ F.map f := by
  intro E p F
  exact (Functor.whiskerRight (kFlatResolutionNatTrans E p) F).naturality f

-- Arbitrarily large bases in each degree; no upper or lower support bound.
example (I : ℤ → Type u) : IsKFlat (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj
    (graded (.up ℤ) fun n ↦ (ModuleCat.free R).obj (I n))) := by
  have := hasExactColimitsOfShape_discrete_of_nat (Spec R).Modules ℤ
  exact (tilde.functor R).isKFlat_map_graded _

end FreeResolution

-- A copy of `ℤ` in every degree becomes a copy of the structure sheaf in every degree.
-- Infer additivity over an abstract ring before specializing to the concrete bundled ring.
example :
    let R : CommRingCat.{0} := .of ℤ
    letI : (tilde.functor R).Additive :=
      (fun S : CommRingCat.{0} ↦ (inferInstance : (tilde.functor S).Additive)) R
    IsKFlat (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj
      (graded (.up ℤ) fun _ ↦ ModuleCat.of R R)) := by
  -- the same holds over every ring, where instances are found without help
  suffices h : ∀ R : CommRingCat.{0}, IsKFlat (((tilde.functor R).mapHomologicalComplex
      (.up ℤ)).obj (graded (.up ℤ) fun _ ↦ ModuleCat.of R R)) from h _
  intro R
  -- `R` is the free module on one generator, so its associated sheaf is flat
  let e : (ModuleCat.free R).obj PUnit ≅ ModuleCat.of R R :=
    (Finsupp.uniqueLinearEquiv R R PUnit.unit).toModuleIso
  have : PreservesFiniteLimits (tensorLeft
      (C := (Spec R).Modules) ((tilde.functor R).obj (ModuleCat.of R R))) :=
    preservesFiniteLimits_of_natIso
      ((curriedTensor (Spec R).Modules).mapIso ((tilde.functor R).mapIso e))
  have := hasExactColimitsOfShape_discrete_of_nat (Spec R).Modules ℤ
  exact (tilde.functor R).isKFlat_map_graded _
