/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.IntegralClosure.Pi
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Split and nonreduced orders over a discrete valuation ring

The split quartic order `D⁴ ⊂ K⁴` is maximal at a uniformizer. In contrast, the order
`D[ε] ⊂ K[ε]`, where `ε² = 0`, is not: the integral element `ε/π` lies outside it.
These checks exercise the comparison with maximal orders on product algebras and on
nonreduced algebras, without a number-field or an étale assumption.
-/

public section

open Submodule QuadraticAlgebra

namespace TauCeti.UniformizerChecks

open IntegralOrder

variable {D K : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [Field K] [Algebra D K] [IsFractionRing D K] {π : D} (hπ : Irreducible π)

-- The split quartic algebra is a product rather than a field.
example : IsMaximalAt π
    (Subalgebra.pi Set.univ fun _ : Fin 4 ↦ (⊥ : Subalgebra D K)) := by
  have : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  have hΛ : IsOrder K (Subalgebra.pi Set.univ fun _ : Fin 4 ↦ (⊥ : Subalgebra D K)) :=
    isOrder_pi_iff.2 fun _ ↦ isOrder_bot
  have hcl : integralClosure D (Fin 4 → K) =
      Subalgebra.pi Set.univ (fun _ : Fin 4 ↦ (⊥ : Subalgebra D K)) := by
    rw [integralClosure_pi]
    simp_rw [IsIntegrallyClosed.integralClosure_eq_bot]
  exact (isMaximalAt_iff_isMaximalOrder hΛ).2
    ((isMaximalOrder_iff_eq_integralClosure (hcl.symm ▸ hΛ)).2 hcl.symm)

-- The nonreduced boundary has a proper finite overorder, despite its zero discriminant.
example : ∃ Λ : Subalgebra D (QuadraticAlgebra K 0 0),
    IsOrder K Λ ∧ ¬ IsMaximalAt π Λ := by
  have : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  let f : QuadraticAlgebra D 0 0 →ₐ[D] QuadraticAlgebra K 0 0 :=
    QuadraticAlgebra.lift ⟨ω, by simp [omega_mul_omega_eq_add]⟩
  have hf (x : QuadraticAlgebra D 0 0) : (f x).im = algebraMap D K x.im := by
    simp [f, Algebra.algebraMap_eq_smul_one]
  have hω : f ω = ω := by simp [f]
  have : Module.Finite D f.range := Module.Finite.of_surjective f.rangeRestrict.toLinearMap
    f.rangeRestrict_surjective
  have hΛ : IsOrder K f.range := by
    refine isOrder_iff.2 ⟨inferInstance, eq_top_iff.2 fun x _ ↦ ?_⟩
    rw [← re_smul_add_im_smul x]
    exact add_mem (smul_mem _ _ (subset_span f.range.one_mem))
      (smul_mem _ _ (subset_span ⟨ω, hω⟩))
  refine ⟨f.range, hΛ, fun h ↦ ?_⟩
  have hy : IsIntegral D (⟨0, (algebraMap D K π)⁻¹⟩ : QuadraticAlgebra K 0 0) := by
    refine ⟨Polynomial.X ^ 2, Polynomial.monic_X_pow 2, ?_⟩
    simp [sq]
  obtain ⟨x, hx⟩ := (isMaximalAt_iff_isMaximalOrder hΛ).1 h |>.mem_of_isIntegral hy
  have him : algebraMap D K x.im = (algebraMap D K π)⁻¹ := by
    simpa [hf] using congrArg QuadraticAlgebra.im hx
  have hπ0 : algebraMap D K π ≠ 0 := by
    simpa using (IsFractionRing.injective D K).ne hπ.ne_zero
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one x.im (IsFractionRing.injective D K (by
    rw [map_mul, him, mul_inv_cancel₀ hπ0, map_one])))

end TauCeti.UniformizerChecks
