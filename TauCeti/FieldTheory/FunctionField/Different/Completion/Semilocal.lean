/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Different.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Semilocal
import TauCeti.RingTheory.Ideal.Maps

/-!
# Semilocal decomposition of the different under completion

For a place `P` of `F / k` and a finite separable extension `F' / F` (with arbitrary constant
extension `k' / k` where `k'` is integral over `k`), extending the different ideal of `𝒪'_P` over
`𝒪_P` to `𝒪̂_P ⊗[𝒪_P] 𝒪'_P` and transporting along
`TauCeti.Place.integralCompletionSemilocalEquiv` yields the product of the completed different
ideals at the places of `F' / k'` lying over `P`.

## Main results

* `TauCeti.Place.map_differentIdeal_pi_eq_pi_differentIdeal_completionIntegers`: extending
  `differentIdeal 𝒪_P 𝒪'_P` diagonally to `∏_{Q' ∣ P} 𝒪̂_{Q'}` yields the product of the completed
  different ideals.
* `TauCeti.Place.differentIdeal_integralCompletionSemilocal`: fibrewise product decomposition of
  `differentIdeal 𝒪_P 𝒪'_P` under `integralCompletionSemilocalEquiv`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, Proposition (2.2).
* `IsDedekindDomain.HeightOneSpectrum.differentIdeal_adicCompletionIntegersSemilocal` in
  `TauCeti/RingTheory/DedekindDomain/Different/Completion.lean`.
-/

public section
noncomputable section

open IsDedekindDomain
open scoped PlaceCompletionExtension TensorProduct

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

variable (k' F') in
/-- **The different ideal across the semilocal product above `P`** (Neukirch, Chapter III,
Proposition (2.2)). Extending `differentIdeal 𝒪_P 𝒪'_P` diagonally to `∏_{Q' ∣ P} 𝒪̂_{Q'}` yields
the product of the completed different ideals `differentIdeal 𝒪̂_P 𝒪̂_{Q'}`. -/
theorem map_differentIdeal_pi_eq_pi_differentIdeal_completionIntegers (P : Place k F) :
    letI := fun Q' : {Q' : Place k' F' // Q'.restrict k F = P} ↦
      P.completionIntegersExtensionAlgebra Q'.val Q'.property
    letI := fun Q' : {Q' : Place k' F' // Q'.restrict k F = P} ↦
      P.completionIntegersBaseAlgebra Q'.val Q'.property
    (differentIdeal P.integers (integralClosure P.integers F')).map
        (RingHom.pi fun Q' : {Q' : Place k' F' // Q'.restrict k F = P} ↦
          (P.completionIntegersIntegralClosureHom Q'.val Q'.property).toRingHom) =
      Ideal.pi fun Q' : {Q' : Place k' F' // Q'.restrict k F = P} ↦
        differentIdeal P.completionPlace.integers Q'.val.completionPlace.integers := by
  let J := {Q' : Place k' F' // Q'.restrict k F = P}
  let _ := fun Q' : J ↦ P.completionIntegersExtensionAlgebra Q'.val Q'.property
  let _ := fun Q' : J ↦ P.completionIntegersBaseAlgebra Q'.val Q'.property
  refine Ideal.map_eq_pi_of_map_evalRingHom _ _ _ fun Q' ↦ ?_
  have hcomp : (Pi.evalRingHom (fun i : J ↦ i.val.completionPlace.integers) Q').comp
      (RingHom.pi fun R' : J ↦
        (P.completionIntegersIntegralClosureHom R'.val R'.property).toRingHom) =
      (P.completionIntegersIntegralClosureHom Q'.val Q'.property).toRingHom :=
    RingHom.ext fun x ↦ by rw [RingHom.comp_apply, Pi.evalRingHom_apply, RingHom.pi_apply]
  rw [hcomp, P.map_differentIdeal_eq_differentIdeal_completionIntegers Q'.val Q'.property]

variable [Algebra.IsIntegral k k']

/-- **The different ideal in the integral semilocal decomposition.** Extending the different ideal
of `𝒪'_P` over `𝒪_P` to `𝒪̂_P ⊗[𝒪_P] 𝒪'_P` and transporting along
`TauCeti.Place.integralCompletionSemilocalEquiv` yields the product of the completed different
ideals at the places of `F' / k'` lying over `P`. -/
theorem differentIdeal_integralCompletionSemilocal (P : Place k F) :
    ((differentIdeal P.integers (integralClosure P.integers F')).map
        (Algebra.TensorProduct.includeRight :
          integralClosure P.integers F' →ₐ[P.integers]
            P.completionPlace.integers ⊗[P.integers] integralClosure P.integers F')).map
        (integralCompletionSemilocalEquiv k' F' P) =
      Ideal.pi fun Q : {P' : Place k' F' // P'.restrict k F = P} ↦
        differentIdeal P.completionPlace.integers Q.val.completionPlace.integers := by
  let _ := fun Q : {P' : Place k' F' // P'.restrict k F = P} ↦
    P.completionIntegersBaseAlgebra Q.val Q.property
  have hcomp : (integralCompletionSemilocalEquiv k' F' P).toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        integralClosure P.integers F' →ₐ[P.integers]
          P.completionPlace.integers ⊗[P.integers] integralClosure P.integers F').toRingHom =
      RingHom.pi fun Q : {P' : Place k' F' // P'.restrict k F = P} ↦
        (P.completionIntegersIntegralClosureHom Q.val Q.property).toRingHom := by
    ext x Q
    simp [integralCompletionSemilocalEquiv_tmul]
  refine (Ideal.map_map
    (Algebra.TensorProduct.includeRight :
      integralClosure P.integers F' →ₐ[P.integers]
        P.completionPlace.integers ⊗[P.integers] integralClosure P.integers F').toRingHom
    (integralCompletionSemilocalEquiv k' F' P).toRingEquiv.toRingHom).trans ?_
  rw [hcomp, map_differentIdeal_pi_eq_pi_differentIdeal_completionIntegers]

end TauCeti.Place

end
