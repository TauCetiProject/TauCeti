/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# The type of the Poincaré primitive

The real Poincaré homotopy preserves complex linearity in the remaining arguments: it sends a
form of type `(n + 1, 0)` to one of type `(n, 0)` for a fixed almost complex structure on the
model vector space. Thus its primitive of a closed form retains the required holomorphic type.

This supplies the type-preservation step of `ComplexComparisonPartII` C5.1's
`holomorphicPoincare` using the existing real homotopy operator. It does not yet assert the
manifold or sheaf comparison. The radial primitive is motivated by
[HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/Analysis/Calculus/DifferentialForm/HolomorphicPoincare.lean).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}

private theorem isClosed_setOf_isOfType (J : E →L[ℝ] E) (p q k : ℕ) :
    IsClosed {η : E [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} := by
  by_cases h : p + q = k
  · have hset : {η : E [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} =
        ⋂ v : Fin k → E, {η | ∑ i, η (Function.update v i (J (v i))) =
          (((p : ℂ) - (q : ℂ)) * Complex.I) • η v} := by
      ext η
      simp only [mem_ofPred_eq, mem_iInter, ContinuousAlternatingMap.isOfType_iff,
        h, true_and, DFunLike.ext_iff, ContinuousLinearMap.alternatingDerivation_apply,
        smul_apply]
    rw [hset]
    exact isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · convert isClosed_empty (X := E [⋀^Fin k]→L[ℝ] F) using 1
    ext η
    simp [ContinuousAlternatingMap.isOfType_iff, h]

private theorem convex_setOf_isOfType (J : E →L[ℝ] E) (p q k : ℕ) :
    Convex ℝ {η : E [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} := by
  intro η hη θ hθ a b _ _ _
  change (a • η + b • θ).IsOfType J p q
  simpa only [Complex.coe_smul] using (hη.smul (a : ℂ)).add (hθ.smul (b : ℂ))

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
    · apply (convex_setOf_isOfType J n 0 n).integral_mem (isClosed_setOf_isOfType J n 0 n)
          (Filter.Eventually.of_forall ?_) hi
      intro t
      have ht := hform _ (lineMap_mem_segment ℝ x₀ x t.property)
      have htype : ((form (AffineMap.lineMap x₀ x (t : ℝ))).curryLeft (x - x₀)).IsOfType J n 0 := by
        apply ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul
        intro v i
        change (form (AffineMap.lineMap x₀ x (t : ℝ)))
          (Fin.cons (x - x₀) (Function.update v i (J (v i)))) =
            Complex.I • (form (AffineMap.lineMap x₀ x (t : ℝ))) (Fin.cons (x - x₀) v)
        rw [Fin.cons_update]
        exact ht.apply_update_eq_I_smul hJ (Fin.cons (x - x₀) v) i.succ
      change ((t : ℝ) ^ n •
        (form (AffineMap.lineMap x₀ x (t : ℝ))).curryLeft (x - x₀)).IsOfType J n 0
      simpa only [Complex.coe_smul] using htype.smul (((t : ℝ) ^ n : ℝ) : ℂ)
    · rw [integral_undef hi]
      simp
  · rw [integral_of_not_completeSpace hc]
    simp

end TauCeti
