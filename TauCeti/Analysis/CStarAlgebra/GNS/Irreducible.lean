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
import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# A state is pure exactly when its GNS representation is irreducible

Let `φ` be a state of a unital C⋆-algebra `A`. Then `φ` is pure, that is, an extreme point of the
state space, exactly when its GNS representation is irreducible
(`TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace`).

If `φ` is pure, the projection `P` onto a closed invariant subspace lies in the commutant of the
representation, and `0 ≤ P ≤ 1`. The normalized vector functionals of `P` and `1 - P` are states,
so `P` is a scalar because `φ` is extreme
(`PositiveLinearMap.exists_eq_smul_one_of_mem_extremePoints`). The scalar projections are `0` and
`1` (`TauCeti.isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace`).

Conversely, let the GNS representation of `φ` be irreducible and let `φ = s ψ₁ + t ψ₂` with states
`ψ₁, ψ₂` and `s, t > 0`. Then `ψ₁ ≤ s⁻¹ φ` on positive elements, so `ψ₁` is represented by its
GNS Radon–Nikodym operator `T` (`PositiveLinearMap.gnsRadonNikodym`), which lies in the commutant.
By Schur's lemma `T` is a scalar `c`, so `ψ₁ = c φ`, and evaluating at `1` gives `c = 1`
(`TauCeti.mem_extremePoints_stateSpace_of_isIrreducible_gnsNonUnitalStarAlgHom`).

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

/-- **A state with irreducible GNS representation is pure** (Blackadar II.6.4.8). -/
theorem mem_extremePoints_stateSpace_of_isIrreducible_gnsNonUnitalStarAlgHom {φ : stateSpace A}
    (hφ : (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible) :
    (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ := by
  set f := StateSpace.toPositiveLinearMap φ with hf
  refine mem_extremePoints_iff_left.2 ⟨φ.property, ?_⟩
  rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, -, hφψ⟩
  set g := StateSpace.toPositiveLinearMap ⟨ψ₁, hψ₁⟩ with hg
  have hfa (a : A) : f a = s * ψ₁ a + t * ψ₂ a := by
    rw [hf, StateSpace.toPositiveLinearMap_apply, ← hφψ]
    simp only [_root_.add_apply, _root_.smul_apply, Complex.real_smul]
  -- `s ψ₁ ≤ φ` on positive elements, so `ψ₁` is dominated by `s⁻¹ φ`
  have hdom (a : A) (ha : 0 ≤ a) : g a ≤ ((s⁻¹ : ℝ) : ℂ) * f a := by
    have h : ((s⁻¹ : ℝ) : ℂ) * f a - g a = ((s⁻¹ * t : ℝ) : ℂ) * ψ₂ a := by
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      rw [hfa, hg, StateSpace.toPositiveLinearMap_apply]
      push_cast
      field_simp
      ring
    rw [← sub_nonneg, h]
    exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) (map_nonneg_of_mem_stateSpace hψ₂ ha)
  -- by Schur's lemma the Radon–Nikodym operator of `ψ₁` relative to `φ` is a scalar `c`
  obtain ⟨c, hc⟩ := hφ.exists_eq_smul_one (T := f.gnsRadonNikodym g)
    fun a ↦ f.gnsRadonNikodym_mem_centralizer hdom _ ⟨a, rfl⟩
  have hgc (a : A) : g a = c * f a := by
    rw [← f.gnsVectorFunctional_gnsRadonNikodym hdom a, hc, f.gnsVectorFunctional_smul,
      _root_.smul_apply, f.gnsVectorFunctional_one, smul_eq_mul]
  have hf₁ : f 1 = 1 := by simpa [hf] using map_one_of_mem_stateSpace φ.property
  have hc₁ : c = 1 := by
    simpa [hf₁, hg, map_one_of_mem_stateSpace hψ₁] using (hgc 1).symm
  refine DFunLike.ext _ _ fun a ↦ ?_
  simpa [hg, hf, hc₁, StateSpace.toPositiveLinearMap_apply] using hgc a

/-- **A state is pure exactly when its GNS representation is irreducible** (Blackadar II.6.4.8). -/
theorem isIrreducible_gnsNonUnitalStarAlgHom_iff_mem_extremePoints_stateSpace {φ : stateSpace A} :
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom.IsIrreducible ↔
      (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ :=
  ⟨mem_extremePoints_stateSpace_of_isIrreducible_gnsNonUnitalStarAlgHom,
    isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace⟩

end TauCeti
