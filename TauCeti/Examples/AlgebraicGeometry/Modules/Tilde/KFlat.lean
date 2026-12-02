/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.KFlat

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
  have : AB4OfSize.{0} (Spec R).Modules := AB4OfSize_shrink.{0, u} _
  exact (tilde.functor R).isKFlat_map_graded _

end FreeResolution

-- A copy of ℤ in every degree becomes a copy of the structure sheaf in every degree.
-- Supplying Mathlib's instance explicitly avoids inference through the concrete bundled ring.
example :
    let R : CommRingCat.{0} := .of ℤ
    letI := AlgebraicGeometry.instAdditiveModuleCatCarrierModulesSpecFunctor (R := R)
    IsKFlat (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj
      (graded (.up ℤ) fun _ ↦ ModuleCat.of R R)) := by
  intro R
  let := AlgebraicGeometry.instAdditiveModuleCatCarrierModulesSpecFunctor (R := R)
  let := tildeMonoidal (R := R)
  have : PreservesFiniteLimits (tensorLeft
      (C := (Spec R).Modules) ((tilde.functor R).obj (ModuleCat.of R R))) := by
    have : PreservesFiniteLimits (tensorLeft (𝟙_ (Spec R).Modules)) :=
      preservesFiniteLimits_of_natIso (leftUnitorNatIso _).symm
    exact preservesFiniteLimits_of_natIso
      ((curriedTensor (Spec R).Modules).mapIso
        (Functor.Monoidal.εIso (tilde.functor R)))
  have : AB4OfSize.{0} (Spec R).Modules := AB4OfSize_shrink.{0, 0} _
  exact (tilde.functor R).isKFlat_map_graded _
