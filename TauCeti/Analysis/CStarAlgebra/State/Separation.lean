/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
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

States also detect positivity of maps, since a functional `f` is positive when `‖f‖ = f 1`:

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

end TauCeti

/-- **Unital contractions are positive.** A linear map between unital C⋆-algebras which does not
increase norms and preserves the unit maps positive elements to positive elements. -/
theorem LinearMap.map_nonneg_of_norm_map_le_of_map_one {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (T : A →ₗ[ℂ] B) (hT : ∀ a, ‖T a‖ ≤ ‖a‖) (h1 : T 1 = 1) {a : A} (ha : 0 ≤ a) : 0 ≤ T a := by
  -- `T a` is self-adjoint, because `φ ∘ T` is a state of `A` for every state `φ` of `B`.
  have hsa : IsSelfAdjoint (T a) := by
    refine TauCeti.eq_of_forall_mem_stateSpace_apply_eq fun φ hφ ↦ ?_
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
    have hpos : 0 ≤ φ (T a) := by
      simpa [hf] using TauCeti.map_nonneg_of_mem_stateSpace hstate ha
    have hstar := map_star (TauCeti.StateSpace.toPositiveLinearMap ⟨φ, hφ⟩) (T a)
    simp only [TauCeti.StateSpace.toPositiveLinearMap_apply] at hstar
    rw [hstar, (IsSelfAdjoint.of_nonneg hpos).star_eq]
  -- With `t = ‖a‖`, positivity of `a` and of `T a` are `‖t - a‖ ≤ t` and `‖t - T a‖ ≤ t`.
  refine (hsa.nonneg_iff_norm_algebraMap_sub_le (hT a)).2 ?_
  have h := (ha.isSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le le_rfl).1 ha
  refine le_trans (le_of_eq_of_le ?_ (hT _)) h
  rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    LinearMap.map_smul_of_tower, h1]
