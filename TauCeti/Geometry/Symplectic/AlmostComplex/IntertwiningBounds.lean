/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Uniform complex frames for bounded complex structures

A linear complex structure `A` on a finite-dimensional real normed space `E` is intertwined with
multiplication by `i` by an injective real-linear map `T` from `E` to a complex Euclidean space.
This file chooses `T` with upper and lower bounds that depend only on `E` and a bound for `‖A‖`. For
an almost complex structure `J` with variable coefficients, the structures `J x` at the points `x`
of a compact set are thus intertwined with `i` by maps with bounds independent of `x`.

## Main results

* `TauCeti.exists_pos_forall_exists_intertwining_norm_bounds`: complex structures of norm at most
  `R` are intertwined with `i` by maps with uniform bounds.
-/

public section

namespace TauCeti

/-- **Uniform complex frames.** Every linear complex structure `A` on `E` with `‖A‖ ≤ R` is
intertwined with multiplication by `i` by an injective real-linear map into a fixed complex
Euclidean space, with bounds depending only on `E` and `R`. The map is `v ↦ Λ v - i Λ (A v)`, for a
linear isomorphism `Λ` from `E` to a real Euclidean space. -/
theorem exists_pos_forall_exists_intertwining_norm_bounds (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ m > 0, ∃ B > 0, ∀ A : E →L[ℝ] E, A ∘L A = -ContinuousLinearMap.id ℝ E → ‖A‖ ≤ R →
      ∃ T : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℝ E)),
        (∀ v, T (A v) = Complex.I • T v) ∧ ∀ v, m * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ B * ‖v‖ := by
  set Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set Λ' : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := Λ.toContinuousLinearMap
  set e := complexEuclideanEquivRealProd (Fin (Module.finrank ℝ E))
  refine ⟨(‖Λ.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity,
    (‖Λ'‖ + 1) * (1 + |R|), by positivity, fun A hA hAR ↦
    ⟨e.symm.toContinuousLinearMap ∘L Λ'.prod (-(Λ' ∘L A)), fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · have hAv : A (A v) = -v := by simpa using congr($hA v)
    ext i
    simp only [e, hAv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
      map_neg, neg_neg, ContinuousLinearEquiv.coe_coe, PiLp.smul_apply, PiLp.neg_apply,
      complexEuclideanEquivRealProd_symm_apply, smul_eq_mul, Complex.ofReal_neg]
    linear_combination ((Λ' (A v) i) : ℂ) * Complex.I_mul_I
  · have hsq : ‖(e.symm.toContinuousLinearMap ∘L Λ'.prod (-(Λ' ∘L A))) v‖ ^ 2 =
        ‖Λ' v‖ ^ 2 + ‖Λ' (A v)‖ ^ 2 := by
      simpa using norm_complexEuclideanEquivRealProd_symm_sq (Λ' v, -Λ' (A v))
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc ‖v‖ = ‖Λ.symm.toContinuousLinearMap (Λ' v)‖ := by simp [Λ']
        _ ≤ ‖Λ.symm.toContinuousLinearMap‖ * ‖Λ' v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by
          gcongr
          · linarith
          · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsq]; nlinarith)
    · have h1 : ‖Λ' v‖ ≤ (‖Λ'‖ + 1) * ‖v‖ := (Λ'.le_opNorm v).trans (by gcongr; linarith)
      have h2 : ‖Λ' (A v)‖ ≤ (‖Λ'‖ + 1) * (|R| * ‖v‖) := by
        refine (Λ'.le_opNorm _).trans ?_
        gcongr
        · linarith
        · exact (A.le_opNorm v).trans (by gcongr; exact hAR.trans (le_abs_self R))
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [hsq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
        mul_nonneg (sq_nonneg ((‖Λ'‖ + 1) * ‖v‖)) (abs_nonneg R)]

end TauCeti
