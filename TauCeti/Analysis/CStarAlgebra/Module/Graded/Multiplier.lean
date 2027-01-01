/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Module.Graded
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Grading

/-!
# The grading of the module-compact operators

A grading `S` of a Hilbert C⋆-module `E` preserves the module-compact operators, so
`S.operatorGrading` restricts to a grading of `K_A(E)`. The identification
`L_A(E) ≃⋆ₐ[ℂ] 𝓜(ℂ, K_A(E))` of `TauCeti.AdjointableMap.multiplierStarAlgEquiv` carries
`S.operatorGrading` to the multiplier grading of this grading.

## Main declarations

* `TauCeti.CStarModuleGrading.compactOperatorGrading`: the grading of `K_A(E)`, with
  `coe_compactOperatorGrading_apply`.
* `TauCeti.CStarModuleGrading.multiplier_compactOperatorGrading`: compatibility with
  `multiplierStarAlgEquiv`.
-/

public section

open TauCeti.AdjointableMap
open scoped MultiplierAlgebra

namespace TauCeti.CStarModuleGrading

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [CompleteSpace E] (S : CStarModuleGrading γ E)

/-- The grading of the module-compact operators `K_A(E)` induced by a grading of `E`. -/
noncomputable def compactOperatorGrading :
    StarGrading (compactOperatorIdeal A E).toNonUnitalStarSubalgebra :=
  S.operatorGrading.restrict _ fun _ hT ↦ by
    rw [TwoSidedIdeal.mem_toNonUnitalStarSubalgebra, mem_compactOperatorIdeal] at hT ⊢
    exact S.operatorGrading_mem_compactOperator hT

@[simp] theorem coe_compactOperatorGrading_apply
    (T : (compactOperatorIdeal A E).toNonUnitalStarSubalgebra) :
    (S.compactOperatorGrading T : AdjointableMap A E E) = S.operatorGrading T :=
  S.operatorGrading.coe_restrict_apply _ _ T

/-- `L_A(E) ≃⋆ₐ[ℂ] 𝓜(ℂ, K_A(E))` carries the grading of the adjointable operators to the
multiplier grading of the grading of `K_A(E)`. -/
@[simp]
theorem multiplier_compactOperatorGrading (T : AdjointableMap A E E) :
    S.compactOperatorGrading.multiplier (multiplierStarAlgEquiv A E T) =
      multiplierStarAlgEquiv A E (S.operatorGrading T) := by
  refine DoubleCentralizer.ext_fst fun k ↦ ?_
  refine (StarGrading.multiplier_apply_fst _ _ _).trans (Subtype.ext ?_)
  rw [coe_compactOperatorGrading_apply, coe_multiplierStarAlgEquiv_fst_apply,
    coe_multiplierStarAlgEquiv_fst_apply, map_mul, coe_compactOperatorGrading_apply,
    StarGrading.apply_apply]

end TauCeti.CStarModuleGrading
