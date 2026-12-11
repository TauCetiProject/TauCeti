/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Translation

/-!
# Translated adelic Poisson summation

In the self-dual normalization, translating a Schwartz–Bruhat function in the Poisson formula
multiplies each Fourier sample by the positive character phase of the translation.
-/

public section

noncomputable section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "ιK" => algebraMap K 𝔸[K]

/-- Poisson summation for a translated Schwartz–Bruhat function, with the positive phase
corresponding to translating its argument by `a`. -/
theorem hasSum_adeleSelfDualFourier_mul_adeleAddChar {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (a : 𝔸[K]) :
    HasSum (fun ξ : K ↦ adeleSelfDualFourier K f (ιK ξ) * (adeleAddChar K (a * ιK ξ) : ℂ))
      (∑' ξ : K, f (ιK ξ + a)) := by
  have hg := comp_add_right_mem_adeleSchwartzBruhat hf a
  have hs := summable_algebraMap_of_mem_adeleSchwartzBruhat
    (adeleSelfDualFourier_mem_adeleSchwartzBruhat hg)
  have h : (∑' ξ : K, adeleSelfDualFourier K (fun x ↦ f (x + a)) (ιK ξ)) =
      ∑' ξ : K, f (ιK ξ + a) := by
    simpa only [adeleSelfDualFourier_apply_eq_smul, Complex.real_smul, Complex.ofReal_inv]
      using (tsum_algebraMap_eq_tsum_inv_sqrt_abs_discr_mul_adeleFourier hg).symm
  refine (h ▸ hs.hasSum).congr_fun fun ξ ↦ ?_
  simp only [adeleSelfDualFourier_eq_fourierIntegral]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right (adeleAddChar K)
    (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f a) (ιK ξ)
  simpa only [LinearMap.mul_apply', Circle.smul_def, smul_eq_mul, Function.comp_def, mul_comm]
    using he.symm

end TauCeti.GlobalNumberFields
