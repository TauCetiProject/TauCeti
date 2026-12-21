/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Normed.Module.Alternating.AlmostComplexType
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# The type of the Poincaré primitive

The real Poincaré homotopy preserves complex linearity in the remaining arguments: it sends a
form of type `(n + 1, 0)` to one of type `(n, 0)` for a fixed almost complex structure on the
model vector space. Thus its primitive of a closed form retains the required holomorphic type.

Combining type preservation with the real homotopy identity gives pure-type primitives of
closed forms on open star-convex sets. The radial primitive is motivated by
[HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/Analysis/Calculus/DifferentialForm/HolomorphicPoincare.lean).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}

namespace TauCeti

/-- The real radial homotopy lowers pure holomorphic type by one for a fixed almost complex
structure. Only the values of the form along the radial segment are needed. No regularity or
completeness hypothesis is required for this type statement. -/
theorem isOfType_poincareHomotopy (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (x₀ x : E) {form : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hform : ∀ y ∈ segment ℝ x₀ x, (form y).IsOfType J (n + 1) 0) :
    (poincareHomotopy x₀ form x).IsOfType J n 0 := by
  rw [poincareHomotopy_apply, intervalIntegral_eq_integral_unitInterval]
  by_cases hc : CompleteSpace (E [⋀^Fin n]→L[ℝ] F)
  · let : CompleteSpace (E [⋀^Fin n]→L[ℝ] F) := hc
    by_cases hi : Integrable
        (fun t : unitInterval ↦
          (t : ℝ) ^ n • (form (AffineMap.lineMap x₀ x (t : ℝ))).curryLeft (x - x₀))
        volume
    · apply (ContinuousAlternatingMap.convex_setOf_isOfType J n 0 n).integral_mem
          (ContinuousAlternatingMap.isClosed_setOf_isOfType J n 0 n)
          (Filter.Eventually.of_forall ?_) hi
      intro t
      have ht := hform _ (lineMap_mem_segment ℝ x₀ x t.property)
      have htype : ((form (AffineMap.lineMap x₀ x (t : ℝ))).curryLeft (x - x₀)).IsOfType J n 0 := by
        apply ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul
        intro v i
        rw [ContinuousAlternatingMap.curryLeft_apply_apply,
          ContinuousAlternatingMap.curryLeft_apply_apply]
        simp only [Matrix.vecCons, Fin.cons_update]
        exact ht.apply_update_eq_I_smul hJ (Fin.cons (x - x₀) v) i.succ
      -- Normalize set membership and evaluate the displayed integrand.
      change ((t : ℝ) ^ n •
        (form (AffineMap.lineMap x₀ x (t : ℝ))).curryLeft (x - x₀)).IsOfType J n 0
      simpa only [Complex.coe_smul] using htype.smul (((t : ℝ) ^ n : ℝ) : ℂ)
    · rw [integral_undef hi]
      simp
  · rw [integral_of_not_completeSpace hc]
    simp

end TauCeti
