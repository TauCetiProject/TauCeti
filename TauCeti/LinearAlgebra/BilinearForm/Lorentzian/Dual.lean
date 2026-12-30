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
  have h : b.dualForm hb.nondegenerate = b.comp (b.toDual hb.nondegenerate).symm.toLinearMap
      (b.toDual hb.nondegenerate).symm.toLinearMap := ext₂ (dualForm_apply hb.nondegenerate)
  rw [h]
  exact (b.isometryEquivOfCompLinearEquiv _).isLorentzian_iff.mpr hb

end LinearMap.BilinForm
