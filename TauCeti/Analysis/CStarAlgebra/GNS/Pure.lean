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
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym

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
  · -- The Radon–Nikodym operator of `g` is a nonnegative scalar, hence equal to its norm.
    have hg' (a : A) (ha : 0 ≤ a) : g.toPositiveLinearMap a ≤ ((1 : ℝ) : ℂ) * τ a := by
      simpa using hg a ha
    have hT := TauCeti.eq_algebraMap_norm_of_nonneg
      (nonneg_iff_isPositive.2 (τ.isPositive_gnsRadonNikodym g.toPositiveLinearMap))
      (h ▸ PositiveLinearMap.gnsRadonNikodym_mem_centralizer hg')
    refine ⟨‖τ.gnsRadonNikodym g.toPositiveLinearMap‖₊, PositiveContinuousLinearMap.ext fun a => ?_⟩
    have hga := gnsVectorFunctional_gnsRadonNikodym hg' a
    rw [hT, Algebra.algebraMap_eq_smul_one, gnsVectorFunctional_smul, smul_apply,
      gnsVectorFunctional_one] at hga
    simpa [NNReal.smul_def] using hga.symm
  · rintro _ ⟨a, rfl⟩
    exact ⟨star a, map_star _ a⟩
  · -- The vector functional of `T` is dominated by `‖T‖ • τ`, so its multiple by `(‖T‖ + 1)⁻¹` is
    -- dominated by `τ`.
    have hTpos := nonneg_iff_isPositive.1 hT₀
    let d : ℝ≥0 := (‖T‖₊ + 1)⁻¹
    have hd : ((d : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (by positivity) : d ≠ 0)
    have hdT : (d : ℝ) * ‖T‖ ≤ 1 := by
      simp only [d, NNReal.coe_inv, NNReal.coe_add, coe_nnNorm, NNReal.coe_one]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    obtain ⟨c, hc⟩ := h (d • τ.gnsVectorPositiveFunctional hT hTpos) fun a ha => by
      calc (d • τ.gnsVectorPositiveFunctional hT hTpos) a
          = ((d : ℝ) : ℂ) * τ.gnsVectorFunctional T a := by
            rw [smul_apply, gnsVectorPositiveFunctional_apply, NNReal.smul_def, Complex.real_smul]
        _ ≤ ((d : ℝ) : ℂ) * ((‖T‖ : ℂ) * τ a) :=
            mul_le_mul_of_nonneg_left
              (τ.gnsVectorFunctional_le_opNorm_mul hT hTpos.isSelfAdjoint ha)
              (by exact_mod_cast d.coe_nonneg)
        _ = (((d : ℝ) * ‖T‖ : ℝ) : ℂ) * τ a := by rw [Complex.ofReal_mul, mul_assoc]
        _ ≤ 1 * τ a := mul_le_mul_of_nonneg_right (by exact_mod_cast hdT) (τ.map_nonneg ha)
        _ = τ a := one_mul _
    refine ⟨((d : ℝ) : ℂ)⁻¹ * (c : ℝ), τ.eq_of_gnsVectorFunctional_eq
      (Set.algebraMap_mem_centralizer _) hT (ContinuousLinearMap.ext fun a => ?_)⟩
    have hca : ((d : ℝ) : ℂ) * τ.gnsVectorFunctional T a = ((c : ℝ) : ℂ) * τ a := by
      simpa only [smul_apply, gnsVectorPositiveFunctional_apply, NNReal.smul_def,
        Complex.real_smul] using DFunLike.congr_fun hc a
    rw [Algebra.algebraMap_eq_smul_one, gnsVectorFunctional_smul, smul_apply,
      gnsVectorFunctional_one, smul_eq_mul, mul_assoc, ← hca, inv_mul_cancel_left₀ hd]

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
