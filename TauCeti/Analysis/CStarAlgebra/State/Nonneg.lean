/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.State.Separation
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Analysis.Complex.NormSq

/-!
# States and norms detect positivity

An element of a C⋆-algebra is nonnegative exactly when all states take nonnegative values at it
(`TauCeti.nonneg_iff_forall_mem_stateSpace_apply_nonneg`).

In a unital C⋆-algebra this gives a description of the nonnegative elements of a closed ball by
norms alone: an element `a` with `‖a‖ ≤ 2 * s` is nonnegative exactly when, for every real `t`, it
lies in the closed ball whose centre is the scalar `s + t * I` and whose radius is the distance
from `s + t * I` to `0` (`TauCeti.nonneg_iff_forall_norm_sub_algebraMap_le`). So the nonnegative
elements of a ball form an intersection of balls, and they are closed for every topology in which
closed balls are closed, such as the weak-⋆ topology given by a predual.

## References

* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Academic Press, 1990, for states and positivity.
* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, Lemma 1.7.1, whose proof detects
  self-adjoint elements by the norms of `a + t * I` for `t` real.
-/

public section

open Complex WeakDual
open scoped ComplexOrder

namespace TauCeti

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **States detect positivity.** An element of a C⋆-algebra is nonnegative if and only if every
state takes a nonnegative value at it. -/
theorem nonneg_iff_forall_mem_stateSpace_apply_nonneg {a : A} :
    0 ≤ a ↔ ∀ φ ∈ stateSpace A, 0 ≤ φ a := by
  refine ⟨fun ha φ hφ ↦ map_nonneg_of_mem_stateSpace hφ ha, fun h ↦ ?_⟩
  have hsa : IsSelfAdjoint a := eq_of_forall_mem_stateSpace_apply_eq fun φ hφ ↦ by
    have := map_star (StateSpace.toPositiveLinearMap ⟨φ, hφ⟩) a
    simp only [StateSpace.toPositiveLinearMap_apply] at this
    rw [this, (h φ hφ).isSelfAdjoint.star_eq]
  rw [← Unitization.inr_nonneg_iff ℂ, StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℂ) _
    (hsa.inr ℂ).isStarNormal]
  -- A spectral value is the value at `a` of a state of the unitization. If it is not `0`, then the
  -- restriction of this state to `A` is a positive multiple of a state.
  intro z hz
  obtain ⟨ψ, hψ, rfl⟩ := exists_mem_stateSpace_apply_eq_of_mem_spectrum _ hz
  set χ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ψ
  have hχ : χ a = ψ a := by simp [χ]
  rw [← hχ]
  by_cases h0 : χ a = 0
  · exact h0.ge
  obtain ⟨ω, hω⟩ : ∃ ω : A →P[ℂ] ℂ, (ω : A →L[ℂ] ℂ) = toStrongDual χ :=
    ⟨.mk₀ (toStrongDual χ) fun b hb ↦ map_nonneg_pullbackFunctional_of_mem_stateSpace _ hψ hb,
      PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ _ _⟩
  have hω₀ : (ω : A →L[ℂ] ℂ) ≠ 0 := fun h' ↦ h0 <| by
    simpa using DFunLike.congr_fun (hω.symm.trans h') a
  have := h _ (ω.normalize.toWeakDual_mem_stateSpace_iff.2 (ω.opNorm_normalize hω₀))
  rw [PositiveContinuousLinearMap.toContinuousLinearMap_normalize, hω] at this
  exact (smul_nonneg_iff_nonneg_of_pos_left (inv_pos.2 (norm_pos_iff.2 (hω ▸ hω₀)))).1
    (by simpa using this)

end NonUnital

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Norms detect positivity.** An element `a` of a unital C⋆-algebra with `‖a‖ ≤ 2 * s` is
nonnegative if and only if, for every real `t`, its distance from the scalar `s + t * I` is at most
the absolute value `√(s ^ 2 + t ^ 2)` of this scalar. -/
theorem nonneg_iff_forall_norm_sub_algebraMap_le {a : A} {s : ℝ} (ha : ‖a‖ ≤ 2 * s) :
    0 ≤ a ↔ ∀ t : ℝ, ‖a - algebraMap ℂ A (s + t * I)‖ ≤ √(s ^ 2 + t ^ 2) := by
  have hs : 0 ≤ s := by linarith [norm_nonneg a]
  refine ⟨fun h t ↦ ?_, fun h ↦ nonneg_iff_forall_mem_stateSpace_apply_nonneg.2 fun φ hφ ↦ ?_⟩
  · have := h.isSelfAdjoint.isStarNormal
    have h1 : a - algebraMap ℂ A (s + t * I) = cfc (fun z : ℂ ↦ z - (s + t * I)) a := by
      rw [cfc_sub _ _ a, cfc_id' ℂ a, cfc_const _ a]
    rw [h1]
    refine norm_cfc_le (Real.sqrt_nonneg _) fun z hz ↦ ?_
    have hz0 := spectrum_nonneg_of_nonneg h hz
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨_, (eq_re_of_ofReal_le hz0).symm⟩
    have hr : 0 ≤ r := zero_le_real.1 hz0
    have hr2 := (spectrum.norm_le_norm_of_mem hz).trans ha
    rw [norm_real, Real.norm_of_nonneg hr] at hr2
    refine Real.le_sqrt_of_sq_le ?_
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    nlinarith
  · refine nonneg_of_forall_norm_sub_le hs fun t ↦ ?_
    rw [← map_algebraMap_of_mem_stateSpace hφ (s + t * I), ← map_sub]
    exact (norm_apply_le_of_mem_stateSpace hφ _).trans (h t)

end Unital

end TauCeti
