/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Ranges of adjointable isometries are orthogonally complemented

A closed submodule of a Hilbert C⋆-module need not be orthogonally complemented, but the range of an
adjointable isometry `V` (`V* ∘ V = id`) is, with orthogonal projection `V ∘ V*`
(`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule`).

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

namespace TauCeti.AdjointableMap

/-- The range of an adjointable isometry `V` (`V* ∘ V = id`) is orthogonally complemented, with
orthogonal projection `V ∘ V*`. -/
theorem isOrthogonallyComplemented_rangeSubmodule {B E F : Type*}
    [NonUnitalCStarAlgebra B] [PartialOrder B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
    {V : AdjointableMap B E F} (hV : V.adjoint.comp V = .id B E) :
    V.rangeSubmodule.IsOrthogonallyComplemented := by
  refine CStarSubmodule.isOrthogonallyComplemented_iff_exists_selfAdjoint_idempotent.mpr
    ⟨V.comp V.adjoint, ?_, fun x ↦ ?_, ?_⟩
  · refine CStarModule.isAdjointPair_inner_iff.mpr fun x y ↦ ?_
    rw [← adjoint_inner_right, adjoint_comp, adjoint_adjoint]
  · have h := DFunLike.congr_fun hV (V.adjoint x)
    rw [comp_apply, id_apply] at h
    simp [h]
  · rw [range_self_comp_adjoint_of_adjoint_comp_self_eq_id hV, coe_rangeSubmodule]

end TauCeti.AdjointableMap
