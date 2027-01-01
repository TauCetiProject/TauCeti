/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Pure
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Algebra.Order.Star.Subalgebra
import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Pure states and the commutant of the GNS representation

Let `τ` be a positive functional on a possibly nonunital C⋆-algebra `A`. A positive operator `T` in
the commutant of the GNS representation of `τ` gives the positive functional determined by
`star a * b ↦ ⟪[a], T [b]⟫`, and every positive functional dominated by `τ` arises in this way. So
the commutant consists of the scalars exactly when every positive functional dominated by `τ` is a
multiple of `τ`. For a state this says that the state is pure, that is, an extreme point of the
state space.

## Main results

* `PositiveContinuousLinearMap.centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff`:
  the GNS commutant is scalar exactly when every positive functional dominated by `τ` is a multiple
  of `τ`.
* `PositiveContinuousLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_centralizer`: a positive
  functional is a pure state exactly when it has norm one and its GNS commutant is scalar.
* `TauCeti.mem_extremePoints_stateSpace_iff_centralizer`: the same criterion for an element of the
  state space.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.8.
* G. J. Murphy, *C⋆-Algebras and Operator Theory*, §5.1.
-/

public section

open ContinuousLinearMap WeakDual
open scoped ComplexOrder InnerProductSpace NNReal

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {τ : A →P[ℂ] ℂ}

/-- **The GNS commutant and dominated functionals.** The commutant of the GNS representation of a
positive functional `τ` consists of the scalars exactly when every positive functional dominated by
`τ` is a multiple of `τ`. -/
theorem centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff :
    Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) =
        Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS)) ↔
      ∀ g : A →P[ℂ] ℂ, (∀ a, 0 ≤ a → g a ≤ τ a) → ∃ c : ℝ≥0, g = c • τ := by
  refine ⟨fun h g hg => ?_, fun h =>
    Set.centralizer_eq_range_algebraMap_of_forall_nonneg_mem ?_ fun T hT hT₀ => ?_⟩
  · have hg' (a : A) (ha : 0 ≤ a) : g a ≤ ((1 : ℝ) : ℂ) * τ a := by simpa using hg a ha
    exact ⟨_, eq_nnNorm_gnsRadonNikodym_smul hg'
      (h ▸ PositiveLinearMap.gnsRadonNikodym_mem_centralizer hg')⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨star a, map_star _ a⟩
  · -- The normalization of `T` is at most one, so its vector functional is dominated by `τ`.
    have hN : NormedSpace.normalize T ∈ Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) := by
      rw [NormedSpace.normalize, ← Complex.coe_smul]
      exact Set.smul_mem_centralizer _ hT
    have hN₀ : 0 ≤ NormedSpace.normalize T := by
      rw [NormedSpace.normalize]
      exact smul_nonneg (inv_nonneg.2 (norm_nonneg T)) hT₀
    have hN₁ : NormedSpace.normalize T ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hN₀).1 (NormedSpace.norm_normalize_le_one T)
    obtain ⟨c, hc⟩ := h (τ.gnsVectorPositiveFunctional hN (nonneg_iff_isPositive.1 hN₀))
      fun a ha => by
        simpa using τ.gnsVectorFunctional_le (C := 1) hN
          (by simpa using nonneg_iff_isPositive.1 (sub_nonneg.2 hN₁)) ha
    have hNc : algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS) (c : ℝ) = NormedSpace.normalize T := by
      refine τ.injOn_gnsVectorFunctional (Set.algebraMap_mem_centralizer _) hN
        (ContinuousLinearMap.ext fun a => ?_)
      rw [← gnsVectorPositiveFunctional_apply τ hN (nonneg_iff_isPositive.1 hN₀), hc,
        Algebra.algebraMap_eq_smul_one, gnsVectorFunctional_smul, smul_apply,
        gnsVectorFunctional_one, smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]
    exact ⟨‖T‖ * (c : ℝ), by rw [map_mul, hNc, ← Algebra.smul_def, Complex.coe_smul,
      NormedSpace.norm_smul_normalize]⟩

/-- **Pure states and the GNS commutant** (Blackadar II.6.4.8). A positive functional is a pure
state exactly when it has norm one and the commutant of its GNS representation consists of the
scalars. -/
theorem toWeakDual_mem_extremePoints_stateSpace_iff_centralizer :
    StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) ∈ (TauCeti.stateSpace A).extremePoints ℝ ↔
      ‖(τ : A →L[ℂ] ℂ)‖ = 1 ∧
        Set.centralizer (Set.range τ.gnsNonUnitalStarAlgHom) =
          Set.range (algebraMap ℂ (τ.GNS →L[ℂ] τ.GNS)) := by
  rw [toWeakDual_mem_extremePoints_stateSpace_iff,
    centralizer_range_gnsNonUnitalStarAlgHom_eq_range_algebraMap_iff]

end PositiveContinuousLinearMap

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Pure states and the GNS commutant** (Blackadar II.6.4.8). A state is an extreme point of the
state space exactly when the commutant of its GNS representation consists of the scalars. -/
theorem mem_extremePoints_stateSpace_iff_centralizer (φ : stateSpace A) :
    (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ ↔
      Set.centralizer (Set.range (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom) =
        Set.range (algebraMap ℂ ((StateSpace.toPositiveLinearMap φ).GNS →L[ℂ]
          (StateSpace.toPositiveLinearMap φ).GNS)) := by
  have h := PositiveContinuousLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_centralizer
    (τ := .ofClass (StateSpace.toPositiveLinearMap φ))
  rw [StateSpace.toContinuousLinearMap_ofClass_toPositiveLinearMap, toWeakDual_toStrongDual,
    norm_toStrongDual_of_mem_stateSpace φ.property, eq_self, true_and] at h
  have heq : (PositiveContinuousLinearMap.ofClass (StateSpace.toPositiveLinearMap φ) :
      A →P[ℂ] ℂ).toPositiveLinearMap = StateSpace.toPositiveLinearMap φ :=
    PositiveLinearMap.ext fun a => by simp
  rwa [heq] at h

end TauCeti
