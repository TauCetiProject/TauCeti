/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.RingTheory.IntegralOrder.DivisionAlgebra
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.NumberTheory.LocalField.Quaternion.Examples
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Examples of maximal orders in local division algebras

The unique maximal order of a division algebra over a complete discrete valuation ring applies to
finite-dimensional division algebras over a nonarchimedean local field, and to a quaternion algebra
over a number field at a finite place where it is a division algebra.

For Hamilton's quaternions over `ℚ_2` the file checks that the maximal order contains
`(1 + i + j + k) / 2`, of reduced norm `1`, and does not contain `(1 + i) / 2`, of reduced norm
`1 / 2`.
-/

public section

open IsDedekindDomain IsLocalRing NumberField QuaternionAlgebra ValuativeRel

open scoped Quaternion

namespace TauCeti.IntegralOrder.DivisionAlgebraExample

-- A finite-dimensional division algebra over a nonarchimedean local field.
example (K D : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    (Λ : Subalgebra 𝒪[K] D) : IsMaximalOrder K Λ ↔ Λ = integralElements 𝒪[K] K D := by
  have : IsAdicComplete 𝓂[K] 𝒪[K] := by
    simpa only [zero_add, pow_one] using isAdicComplete_maximalIdeal_pow_succ K 0
  exact isMaximalOrder_iff_eq_integralElements K

-- A quaternion algebra at a finite place of a number field where it is a division algebra.
example (F : Type*) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (a b : v.adicCompletion F) (h : (normForm a 0 b).Anisotropic)
    (Λ : Subalgebra (v.adicCompletionIntegers F) ℍ[v.adicCompletion F,a,b]) :
    IsMaximalOrder (v.adicCompletion F) Λ ↔
      ∀ x, x ∈ Λ ↔ normForm a 0 b x ∈
        (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).range := by
  have := QuaternionAlgebra.isDomain_iff_anisotropic_normForm.2 h
  have : IsAdicComplete (maximalIdeal (v.adicCompletionIntegers F)) (v.adicCompletionIntegers F) :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K := F)).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  exact QuaternionAlgebra.isMaximalOrder_iff_forall_mem_iff

/-! ### Hamilton's quaternions over `ℚ_2` -/

/-- Hamilton's quaternions over `ℚ_2` have no zero divisors. -/
instance isDomain_hamilton_padicTwo : IsDomain ℍ[ℚ_[2],-1,-1] := by
  rw [QuaternionAlgebra.isDomain_iff_anisotropic_normForm]
  by_contra h
  have h2 := (QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_normForm
    (-1 : ℚ_[2]ˣ) (-1)).2 (by simpa using h)
  exact (Padic.nonempty_algEquiv_matrix_neg_one_neg_one_iff (p := 2)).1 (by simpa using h2) rfl

-- `(1 + i + j + k) / 2` lies in the maximal order.
example : (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ[ℚ_[2],-1,-1]) ∈
    integralElements ℤ_[2] ℚ_[2] ℍ[ℚ_[2],-1,-1] := by
  rw [mem_integralElements, QuaternionAlgebra.isIntegral_iff_normForm_mem_range]
  exact ⟨1, by rw [map_one, normForm_apply_coordinates]; norm_num⟩

-- `(1 + i) / 2` does not lie in the maximal order.
example : (⟨1 / 2, 1 / 2, 0, 0⟩ : ℍ[ℚ_[2],-1,-1]) ∉
    integralElements ℤ_[2] ℚ_[2] ℍ[ℚ_[2],-1,-1] := by
  rw [mem_integralElements, QuaternionAlgebra.isIntegral_iff_normForm_mem_range]
  rintro ⟨r, hr⟩
  have hr' : (r : ℚ_[2]) = 2⁻¹ := by
    rw [← PadicInt.algebraMap_apply, hr, normForm_apply_coordinates]
    norm_num
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  have h := PadicInt.norm_le_one r
  rw [PadicInt.norm_def, hr', norm_inv, h2] at h
  norm_num at h

end TauCeti.IntegralOrder.DivisionAlgebraExample
