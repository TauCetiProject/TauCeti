/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.CStarAlgebra.GNS.Extreme
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# The GNS representation of a pure state is irreducible

Let `φ` be a pure state of a unital C⋆-algebra `A`, that is, an extreme point of the state space.
The GNS representation of `φ` is irreducible
(`TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace`).

The projection `P` onto a closed invariant subspace lies in the commutant of the representation, and
`0 ≤ P ≤ 1`. The normalized vector functionals of `P` and `1 - P` are states, so `P` is a scalar
because `φ` is extreme (`PositiveLinearMap.exists_eq_smul_one_of_mem_extremePoints`). The scalar
projections are `0` and `1`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.8.
-/

public section

open WeakDual
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The normalized vector functional of a positive operator in the commutant of a GNS representation
is a state, unless it is zero. -/
private theorem toWeakDual_smul_gnsVectorFunctional_mem_stateSpace (f : A →ₚ[ℂ] ℂ)
    {T : f.GNS →L[ℂ] f.GNS} (hT : T ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom))
    (hT₀ : T.IsPositive) (h : f.gnsVectorFunctional T ≠ 0) :
    StrongDual.toWeakDual (‖f.gnsVectorFunctional T‖⁻¹ • f.gnsVectorFunctional T) ∈
      stateSpace A := by
  have h' := (f.gnsVectorPositiveFunctional hT hT₀).opNorm_normalize
    (by rwa [f.toContinuousLinearMap_gnsVectorPositiveFunctional])
  rwa [← PositiveContinuousLinearMap.toWeakDual_mem_stateSpace_iff,
    PositiveContinuousLinearMap.toContinuousLinearMap_normalize,
    f.toContinuousLinearMap_gnsVectorPositiveFunctional] at h'

/-- **The GNS representation of a pure state is irreducible** (Blackadar II.6.4.8). -/
theorem isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace {φ : stateSpace A}
    (hφ : (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ) :
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible := by
  set f := StateSpace.toPositiveLinearMap φ with hf
  have hf₁ : f 1 = 1 := by simpa [hf] using map_one_of_mem_stateSpace φ.property
  have hΩ : f.gnsVector ≠ 0 := norm_ne_zero_iff.mp (by simp [f.norm_gnsVector hf₁])
  refine ⟨⟨1, fun h ↦ hΩ ?_⟩, fun S hS hinv ↦ ?_⟩
  · rw [f.gnsVector_def, ← f.gnsNonUnitalStarAlgHom_apply_gnsVector, h, zero_apply]
  · have := hS.completeSpace_coe
    have hcomm : S.starProjection ∈ Set.centralizer (Set.range f.gnsNonUnitalStarAlgHom) := by
      rintro _ ⟨a, rfl⟩
      exact (NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem hinv a).eq.symm
    have hP : IsStarProjection S.starProjection := isStarProjection_starProjection
    have hP₀ := ContinuousLinearMap.nonneg_iff_isPositive.mp hP.nonneg
    have hP₁ := ContinuousLinearMap.nonneg_iff_isPositive.mp hP.one_sub.nonneg
    obtain ⟨t, ht⟩ := f.exists_eq_smul_one_of_mem_extremePoints hf₁ hφ (fun a ↦ by simp [hf])
      hcomm hP₀ hP₁ (toWeakDual_smul_gnsVectorFunctional_mem_stateSpace f hcomm hP₀)
      (toWeakDual_smul_gnsVectorFunctional_mem_stateSpace f
        (fun x hx ↦ by rw [mul_sub, sub_mul, mul_one, one_mul, hcomm x hx]) hP₁)
    -- an idempotent scalar is `0` or `1`
    have hidem : IsIdempotentElem (t : ℂ) := by
      have h := DFunLike.congr_fun hP.isIdempotentElem.eq f.gnsVector
      rw [ht, mul_apply_eq_comp] at h
      simp only [smul_apply, one_apply_eq_self, smul_smul] at h
      exact smul_left_injective ℂ hΩ h
    refine (IsIdempotentElem.iff_eq_zero_or_one.mp hidem).imp (fun h ↦ ?_) fun h ↦ ?_
    · rwa [h, zero_smul, ← Submodule.starProjection_bot, Submodule.starProjection_inj] at ht
    · rwa [h, one_smul, ← Submodule.starProjection_top', Submodule.starProjection_inj] at ht

end TauCeti
