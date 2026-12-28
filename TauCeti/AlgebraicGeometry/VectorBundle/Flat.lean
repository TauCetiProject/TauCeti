/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# Finite locally free sheaves are the flat sheaves of finite presentation

Call an `𝒪_X`-module `M` on a scheme *flat* if tensoring with `M` is exact on all `𝒪_X`-modules,
quasi-coherent or not. In Lean this is `PreservesFiniteLimits (tensorLeft M)`, since tensoring with
`M` is always right exact. This file shows that an `𝒪_X`-module of finite presentation is finite
locally free if and only if it is flat.

Flatness passes to open subschemes
(`AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_tensorLeft_restrict`), and an `R`-module
`M` is flat if the associated sheaf `M~` on `Spec R` is flat
(`ModuleCat.flat_of_preservesFiniteLimits_tensorLeft_tilde`). This reduces the statement to modules
over a ring, where a flat module of finite presentation is projective.

## Main results

* `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree`: a
  finite locally free module is flat.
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

variable {X : Scheme.{u}}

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
  -- The functor `moduleSpecΓFunctor` evaluates at `⊤`, so `moduleSpecΓFunctor.obj K` is by
  -- definition the module of global sections of `K` in the types of `fromTildeΓ` and
  -- `fromSpecSectionsEquiv`.
  let e : K ≅ tilde (moduleSpecΓFunctor.obj K) :=
    (@asIso _ _ _ _ K.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent K)).symm
  have : PreservesFiniteLimits (tensorLeft (tilde (moduleSpecΓFunctor.obj K))) :=
    preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso e)
  have := (moduleSpecΓFunctor.obj K).flat_of_preservesFiniteLimits_tensorLeft_tilde
  let eΓ : Γ(M, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj K := M.fromSpecSectionsEquiv hU
  have : Module.Flat Γ(X, U) Γ(M, U) := .of_linearEquiv eΓ
  exact Module.Flat.projective_of_finitePresentation

end AlgebraicGeometry.Scheme.Modules
