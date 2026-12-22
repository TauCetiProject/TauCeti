/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Form

import Mathlib.LinearAlgebra.DirectSum.Basis
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Comparison
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# Specialization of the localized half algebra

Let `R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]` and let `f_R` be Lusztig's half algebra over `R`. For a
field `K` under `R`, the generators define a map from `f_R` to the half algebra `f_K` at the image
of `v`, which is the scalar extension along `R → K`.

## Main definitions and results

* `halfSpecialize`: the map `f_R → f_K`.
* `halfSpecialize_injective`: it is injective when `R` embeds in `K`.
* `isBaseChange_halfSpecialize`: it is the scalar extension along `R → K`.
* `f_R` is a free `R`-module.
-/

public section

noncomputable section

namespace TauCeti.SerreCoefficientRing

open TensorProduct

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y) [DecidableEq I]

local notation "𝓡" => SerreCoefficientRing
local notation "χ₀" => braiding D
local notation "h₀" => braiding_symm D

/-- The localized integral form is a free module over the localized coefficient ring. -/
instance : Module.Free 𝓡 (halfIntegralForm D) := by
  have (ν : I →₀ ℕ) : Module.Free 𝓡 (halfIntegralGradedPiece D ν) :=
    .of_equiv (((Submodule.equivMapOfInjective (halfIntegralForm D).val.toLinearMap
      Subtype.val_injective _).trans
        (LinearEquiv.ofEq _ _ (map_halfIntegralGradedPiece D ν))).symm)
  exact .of_equiv (DirectSum.decomposeLinearEquiv (halfIntegralGradedPiece D)).symm

/-- The half algebra over the localized coefficient ring is a free module. -/
instance : Module.Free 𝓡 (Half χ₀ h₀) :=
  .of_equiv (halfIntegralFormEquiv D).symm.toLinearEquiv

variable (K : Type*) [Field K] [Algebra 𝓡 K]

local notation "v" => algebraMap 𝓡 K (parameter : 𝓡)
local notation "χC" => cartanBraiding D v
local notation "hC" => cartanBraiding_symm D v

/-- The map from the half algebra over the localized coefficient ring to the half algebra over a
field, at the image of the parameter. -/
def halfSpecialize : Half χ₀ h₀ →ₐ[𝓡] Half χC hC :=
  ((halfEquivCartanHalf D (algebraMap 𝓡 K)).toAlgHom.restrictScalars 𝓡).comp (halfMap K χ₀ h₀)

@[simp]
theorem halfSpecialize_generator (i : I) :
    halfSpecialize D K (halfGenerator χ₀ h₀ i) = halfGenerator χC hC i := by
  simp [halfSpecialize]

/-- If the localized coefficient ring embeds in `K`, then its half algebra embeds in the half
algebra over `K`. -/
theorem halfSpecialize_injective [FaithfulSMul 𝓡 K] : Function.Injective (halfSpecialize D K) :=
  (halfEquivCartanHalf D (algebraMap 𝓡 K)).injective.comp
    (halfMap_injective K χ₀ h₀ (FaithfulSMul.algebraMap_injective 𝓡 K))

/-- The half algebra over `K` is the scalar extension of the half algebra over the localized
coefficient ring. -/
theorem isBaseChange_halfSpecialize : IsBaseChange K (halfSpecialize D K).toLinearMap := by
  let e : K ⊗[𝓡] Half χ₀ h₀ ≃ₐ[K] Half χC hC :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (halfIntegralFormEquiv D)).trans
      (halfIntegralFormBaseChangeEquiv D)
  have h : (e.toAlgHom.restrictScalars 𝓡).comp Algebra.TensorProduct.includeRight =
      halfSpecialize D K := half_algHom_ext_generators χ₀ h₀ fun i => by simp [e]
  exact IsBaseChange.of_equiv e.toLinearEquiv fun x => DFunLike.congr_fun h x

end TauCeti.SerreCoefficientRing
