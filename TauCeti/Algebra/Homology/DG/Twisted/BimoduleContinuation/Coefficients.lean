/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.Functor

/-!
# Naturality of continuation maps through a bimodule in the coefficients

Let `mP` and `mQ` be twisting cocycles over DG algebras `𝒜` and `ℬ`, and `ν` a continuation cocycle
from `mP` to `mQ` through a DG `(𝒜, ℬ)`-bimodule `N` (`TauCeti.BimoduleContinuationCocycle`). Its
continuation map goes from the twisted complex of `mP` with coefficients in a DG right module `M`
over `𝒜` to the twisted complex of `mQ` with coefficients in `M ⊗ N`. This file proves that it is
natural in `M`: a morphism `ψ : M ⟶ M'` acts on the coefficients of the source, and `ψ ⊗ N` on those
of the target.

## Main results

* `TauCeti.BimoduleContinuationCocycle.twistedCochainComplexMap_comp_continuationHom`: continuation
  maps through a bimodule are natural in the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 6.
-/

public section

open CategoryTheory

namespace TauCeti

open DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

namespace BimoduleContinuationCocycle

/-- **Continuation maps through a bimodule are natural in the coefficients**: for a morphism
`ψ : M ⟶ M'` of DG right modules over the source algebra, the continuation map of `ν` commutes with
the morphisms of twisted complexes induced by `ψ` and by `ψ ⊗ N : M ⊗ N ⟶ M' ⊗ N`. -/
@[reassoc]
theorem twistedCochainComplexMap_comp_continuationHom (ν : BimoduleContinuationCocycle mP mQ N)
    {M M' : DGRightModuleCat.{uR, uA, max uM uN} hA} (ψ : M ⟶ M') :
    mP.twistedCochainComplexMap _ _ ψ ≫ ν.continuationHom M' =
      ν.continuationHom M ≫ mQ.twistedCochainComplexMap _ _ (tensorBimoduleMap ψ (𝟙 N)) := by
  refine mQ.twistedCochainComplex_hom_ext _ fun n f ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, continuationHom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    continuationHom_f_apply]
  funext y
  simp only [Function.comp_apply, bimoduleContinuationMap_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorBimoduleMap_tmul, DGBimoduleCat.id_apply]

end BimoduleContinuationCocycle

end TauCeti
