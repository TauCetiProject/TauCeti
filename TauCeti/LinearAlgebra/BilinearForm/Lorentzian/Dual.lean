/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic

/-!
# The dual Lorentzian form

The principal symbol of a normally hyperbolic operator uses the inverse metric on
covectors. `LinearMap.BilinForm.IsLorentzian.dualForm` lets one apply the Lorentzian
theory of causal vectors directly to this space of covectors.
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {b : LinearMap.BilinForm ℝ V}

/-- The inverse metric of a Lorentzian form is Lorentzian. -/
theorem IsLorentzian.dualForm (hb : b.IsLorentzian) :
    (b.dualForm hb.nondegenerate).IsLorentzian := by
  have he : QuadraticMap.Equivalent b.toQuadraticMap
      (b.dualForm hb.nondegenerate).toQuadraticMap := by
    refine ⟨{ toLinearEquiv := b.toDual hb.nondegenerate, map_app' := fun v ↦ ?_ }⟩
    simp only [LinearMap.BilinMap.toQuadraticMap_apply]
    exact dualForm_toDual_toDual hb.nondegenerate v v
  exact ⟨hb.isSymm.dualForm hb.nondegenerate, nondegenerate_dualForm hb.nondegenerate,
    he.sigNeg_eq.symm.trans hb.sigNeg_eq_one⟩

end LinearMap.BilinForm
