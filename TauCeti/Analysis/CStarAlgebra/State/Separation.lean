/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Separation of points by states and positivity of unital contractions

Using spectral and norm attainment from `TauCeti.Analysis.CStarAlgebra.State.Spectrum`, states of a
possibly nonunital C⋆-algebra `A` separate points without assuming `[Nontrivial A]`:

* `TauCeti.eq_zero_of_forall_mem_stateSpace_apply_eq_zero`,
  `TauCeti.eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero`,
  `TauCeti.forall_mem_stateSpace_apply_eq_zero_iff`,
  `TauCeti.eq_of_forall_mem_stateSpace_apply_eq`, and `TauCeti.forall_mem_stateSpace_apply_eq_iff`:
  states separate all elements of `A`.

States also detect positivity, of elements and hence of maps, since a functional `f` is positive
when `‖f‖ = f 1`:

* `TauCeti.nonneg_iff_forall_mem_stateSpace_apply_nonneg`: an element is nonnegative exactly when
  every state takes a nonnegative value at it.
* `LinearMap.map_nonneg_of_norm_map_le_of_map_one`: a unital linear contraction between unital
  C⋆-algebras is positive.

## References

* J. Peterson, *Notes on von Neumann algebras* (2013), Proposition 4.1.5, p. 56.
* G. J. Murphy, *C⋆-Algebras and Operator Theory*, Academic Press, 1990, Theorem 3.3.6.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Chapter 2, for the positivity of
  unital contractions.
-/

public section

open WeakDual
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **State separation of zero.** If `φ a = 0` for every state `φ` of `A`, then `a = 0`. -/
theorem eq_zero_of_forall_mem_stateSpace_apply_eq_zero {a : A}
    (h : ∀ φ ∈ stateSpace A, φ a = 0) : a = 0 := by
  have hsa (x : selfAdjoint A) (hx : ∀ φ : stateSpace A, φ.val x = 0) : (x : A) = 0 := by
    have : IsStarNormal (x : A) := x.property.isStarNormal
    exact norm_eq_zero.1 <| by
      simp [norm_eq_iSup_norm_apply_stateSpace_of_isStarNormal (x : A), hx, Real.iSup_const_zero]
  have hre : (realPart a : A) = 0 := hsa (realPart a) fun φ => by
    simpa [h φ.val φ.property] using map_realPart (StateSpace.toPositiveLinearMap φ) a
  have him : (imaginaryPart a : A) = 0 := hsa (imaginaryPart a) fun φ => by
    simpa [h φ.val φ.property] using map_imaginaryPart (StateSpace.toPositiveLinearMap φ) a
  rw [← realPart_add_I_smul_imaginaryPart a]
  simp [hre, him]

/-- If `φ (star a * a) = 0` for every state `φ` of `A`, then `a = 0`. -/
theorem eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero {a : A}
    (h : ∀ φ ∈ stateSpace A, φ (star a * a) = 0) : a = 0 :=
  star_mul_self_eq_zero.1 (eq_zero_of_forall_mem_stateSpace_apply_eq_zero h)

/-- An element `a` of a C⋆-algebra is zero if and only if every state vanishes on `a`. -/
@[simp]
theorem forall_mem_stateSpace_apply_eq_zero_iff {a : A} :
    (∀ φ ∈ stateSpace A, φ a = 0) ↔ a = 0 :=
  ⟨eq_zero_of_forall_mem_stateSpace_apply_eq_zero, by rintro rfl φ _; simp⟩

/-- **States separate points.** Two elements of a C⋆-algebra are equal if every state takes the
same value on them. -/
theorem eq_of_forall_mem_stateSpace_apply_eq {a b : A}
    (h : ∀ φ ∈ stateSpace A, φ a = φ b) : a = b :=
  sub_eq_zero.1 <| eq_zero_of_forall_mem_stateSpace_apply_eq_zero fun φ hφ => by
    rw [map_sub, h φ hφ, sub_self]

/-- Two elements of a C⋆-algebra are equal if and only if every state takes the same value on
them. -/
@[simp]
theorem forall_mem_stateSpace_apply_eq_iff {a b : A} :
    (∀ φ ∈ stateSpace A, φ a = φ b) ↔ a = b :=
  ⟨eq_of_forall_mem_stateSpace_apply_eq, fun h _ _ => h ▸ rfl⟩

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

end TauCeti

/-- **Unital contractions are positive.** A linear map between unital C⋆-algebras which does not
increase norms and preserves the unit maps positive elements to positive elements. -/
theorem LinearMap.map_nonneg_of_norm_map_le_of_map_one {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (T : A →ₗ[ℂ] B) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) (h1 : T 1 = 1) {a : A} (ha : 0 ≤ a) : 0 ≤ T a := by
  -- States detect positivity, and `φ ∘ T` is a state of `A` for every state `φ` of `B`.
  refine TauCeti.nonneg_iff_forall_mem_stateSpace_apply_nonneg.2 fun φ hφ ↦ ?_
  let f : A →L[ℂ] ℂ := (toStrongDual φ).comp (T.mkContinuous 1 fun x ↦ by simpa using hT x)
  have hf (x : A) : f x = φ (T x) := by simp [f]
  have hf1 : f 1 = 1 := by rw [hf, h1, TauCeti.map_one_of_mem_stateSpace hφ]
  have hnorm : ‖f‖ = 1 := by
    refine le_antisymm (f.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
    · rw [hf, one_mul]
      exact (TauCeti.norm_apply_le_of_mem_stateSpace hφ _).trans (hT x)
    · have : Nontrivial B := TauCeti.nontrivial_of_mem_stateSpace hφ
      have : Nontrivial A := ⟨1, 0, fun h ↦ one_ne_zero (h1.symm.trans (by rw [h, map_zero]))⟩
      simpa [hf1] using f.le_opNorm 1
  have hstate : StrongDual.toWeakDual f ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.2 ⟨hnorm, hf1⟩
  simpa [hf] using TauCeti.map_nonneg_of_mem_stateSpace hstate ha
