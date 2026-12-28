/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-!
# Finite locally free sheaves are the flat sheaves of finite presentation

Call an `𝒪_X`-module `M` on a scheme *flat* if tensoring with `M` is exact on all `𝒪_X`-modules,
quasi-coherent or not. In Lean this is `PreservesFiniteLimits (tensorLeft M)`, since tensoring with
`M` is always right exact. This file shows that an `𝒪_X`-module of finite presentation is finite
locally free if and only if it is flat.

Flatness passes to open subschemes: a module `N` on an open subscheme `j : Y ⟶ X` is the
restriction of `j_* N`, so `M|_Y ⊗ N` is the restriction of `M ⊗ j_* N`. On an affine scheme, if the
sheaf `M~` associated with an `R`-module `M` is flat, then so is `M`, because `N ↦ N~` is exact,
faithful and monoidal. This reduces the statement to modules over a ring, where a flat module of
finite presentation is projective.

## Main results

* `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_tensorLeft_restrict`: flatness passes to
  open subschemes.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_preservesFiniteLimits_tensorLeft`: a
  module of finite presentation is finite locally free if and only if it is flat.

## References

* [Stacks Project, Lemma 10.78.2](https://stacks.math.columbia.edu/tag/00NX), for modules over a
  ring.
-/

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The restriction of a flat module along an open immersion is flat: tensoring with `M|_Y` is the
exact functor `N ↦ (M ⊗ j_* N)|_Y`. -/
theorem preservesFiniteLimits_tensorLeft_restrict (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    [PreservesFiniteLimits (tensorLeft M)] : PreservesFiniteLimits (tensorLeft (M.restrict j)) := by
  have : (pushforward j).IsRightAdjoint := (restrictAdjunction j).isRightAdjoint
  let e : pushforward j ⋙ pullback j ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback j).symm ≪≫
      asIso (restrictAdjunction j).counit
  have : PreservesFiniteLimits (pushforward j ⋙ tensorLeft M ⋙ pullback j) := inferInstance
  exact preservesFiniteLimits_of_natIso (F := pushforward j ⋙ tensorLeft M ⋙ pullback j)
    (Functor.isoWhiskerLeft (pushforward j) (Functor.Monoidal.commTensorLeft (pullback j) M).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e (tensorLeft ((pullback j).obj M)) ≪≫ Functor.leftUnitor _ ≪≫
      (curriedTensor _).mapIso ((restrictFunctorIsoPullback j).app M).symm)

/-- An `R`-module `M` is flat if the associated sheaf `M~` on `Spec R` is flat. -/
theorem flat_of_preservesFiniteLimits_tensorLeft_tilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [PreservesFiniteLimits (tensorLeft (tilde M))] : Module.Flat R M := by
  have : PreservesFiniteLimits (tensorLeft ((tilde.functor R).obj M)) := ‹_›
  have : PreservesFiniteLimits (tensorLeft M ⋙ tilde.functor R) :=
    preservesFiniteLimits_of_natIso (F := tilde.functor R ⋙ tensorLeft ((tilde.functor R).obj M))
      (Functor.Monoidal.commTensorLeft (tilde.functor R) M)
  have := this.preservesFiniteLimits WalkingCospan
  have := preservesMonomorphisms_of_preservesLimitsOfShape (tensorLeft M ⋙ tilde.functor R)
  have : (tensorLeft M).PreservesMonomorphisms := ⟨fun f _ ↦
    (tilde.functor R).mono_of_mono_map ((tensorLeft M ⋙ tilde.functor R).map_mono f)⟩
  exact (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).2
    (Functor.preservesFiniteLimits_of_preservesMonomorphisms _)

/-- A finite locally free module is flat. -/
theorem preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree {M : X.Modules}
    (h : isFiniteLocallyFree X M) : PreservesFiniteLimits (tensorLeft M) :=
  have : PreservesLimits (tensorLeft M) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) M h
  PreservesLimits.preservesFiniteLimits _

/-- **Finite locally free means flat and of finite presentation**: a module of finite presentation
on a scheme is finite locally free if and only if tensoring with it is exact. -/
theorem isFiniteLocallyFree_iff_preservesFiniteLimits_tensorLeft (M : X.Modules)
    [M.IsFinitePresentation] :
    isFiniteLocallyFree X M ↔ PreservesFiniteLimits (tensorLeft M) := by
  refine ⟨preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree, fun h ↦
    M.isFiniteLocallyFree_iff_forall_isAffineOpen.2 fun U hU ↦ ?_⟩
  have : Module.FinitePresentation Γ(X, U) Γ(M, U) :=
    finitePresentation_sections_of_isAffineOpen M U hU
  refine ⟨inferInstance, ?_⟩
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let K : (Spec Γ(X, U)).Modules := M.restrict hU.fromSpec
  have := preservesFiniteLimits_tensorLeft_restrict hU.fromSpec M
  let e : K ≅ tilde (moduleSpecΓFunctor.obj K) :=
    (@asIso _ _ _ _ K.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent K)).symm
  have : PreservesFiniteLimits (tensorLeft (tilde (moduleSpecΓFunctor.obj K))) :=
    preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso e)
  have := flat_of_preservesFiniteLimits_tensorLeft_tilde (moduleSpecΓFunctor.obj K)
  let eΓ : Γ(M, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj K := M.fromSpecSectionsEquiv hU
  have : Module.Flat Γ(X, U) Γ(M, U) := .of_linearEquiv eΓ
  exact Module.Flat.projective_of_finitePresentation

end AlgebraicGeometry.Scheme.Modules
