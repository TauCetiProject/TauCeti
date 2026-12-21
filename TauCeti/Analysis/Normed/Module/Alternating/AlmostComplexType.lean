/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# Closed convex spaces of alternating maps of fixed type

For a real normed space and a complex normed coefficient space, the continuous alternating maps
of type `(p,q)` for a fixed continuous real-linear endomorphism form a closed convex set. The
closedness follows from the pointwise linear equations defining type; convexity follows from
closure under addition and real scalar multiplication. These facts allow limits and parameter
integrals to preserve the type of forms.
-/

public section

open Set

namespace ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The continuous alternating maps of a fixed type form a closed set in operator norm. -/
theorem isClosed_setOf_isOfType (J : E →L[ℝ] E) (p q k : ℕ) :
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

/-- The continuous alternating maps of a fixed type form a convex set over the reals. -/
theorem convex_setOf_isOfType (J : E →L[ℝ] E) (p q k : ℕ) :
    Convex ℝ {η : E [⋀^Fin k]→L[ℝ] F | η.IsOfType J p q} := by
  intro η hη θ hθ a b _ _ _
  -- Membership in the displayed set is the type predicate for the convex combination.
  change (a • η + b • θ).IsOfType J p q
  simpa only [Complex.coe_smul] using (hη.smul (a : ℂ)).add (hθ.smul (b : ℂ))

end ContinuousAlternatingMap
