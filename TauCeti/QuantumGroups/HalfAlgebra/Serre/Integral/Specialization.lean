/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Integral.Form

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
* `lift_eq_zero_of_mem_halfRadical`: an `R`-algebra map from `f_R` to a `K`-algebra kills the
  radical of Lusztig's form over `K`.
-/

public section

noncomputable section

namespace TauCeti.SerreCoefficientRing

open TensorProduct

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y) [DecidableEq I]

local notation "𝓡" => SerreCoefficientRing
local notation "χ₀" => braiding D
local notation "h₀" => braiding_symm D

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

variable {D K} in
/-- Let `φ` be an `R`-algebra map from the half algebra over `R` to a `K`-algebra, sending the
generators to `x`. Then every element of the radical of Lusztig's form over `K` vanishes at `x`. -/
theorem lift_eq_zero_of_mem_halfRadical {A : Type*} [Ring A] [Algebra 𝓡 A] [Algebra K A]
    [IsScalarTower 𝓡 K A] (φ : Half χ₀ h₀ →ₐ[𝓡] A) {x : I → A}
    (hφ : ∀ i, φ (halfGenerator χ₀ h₀ i) = x i) {r : FreeAlgebra K I} (hr : r ∈ halfRadical χC) :
    FreeAlgebra.lift K x r = 0 := by
  let g : Half χC hC →ₐ[K] A :=
    (AlgHom.liftEquiv 𝓡 K _ _ φ).comp (isBaseChange_halfSpecialize D K).algEquiv.symm.toAlgHom
  have hg : g.comp (halfMk χC hC) = FreeAlgebra.lift K x := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    have hi : (isBaseChange_halfSpecialize D K).algEquiv.symm (halfGenerator χC hC i) =
        1 ⊗ₜ halfGenerator χ₀ h₀ i := by
      rw [← halfSpecialize_generator D K i, IsBaseChange.algEquiv_symm_apply]
    simp [g, hi, hφ]
  rw [← hg, AlgHom.comp_apply, (halfMk_eq_zero_iff _ _ r).2 hr, map_zero]

end TauCeti.SerreCoefficientRing
