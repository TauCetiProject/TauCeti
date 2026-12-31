/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.InnerProductSpace.Covector
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap

/-!
# Locally integrable covector fields

Evaluating a locally integrable Gram-normed covector field on a fixed tuple gives a locally
integrable scalar coefficient. This lets scalar test functions act on individual coefficients.
Forgetting the Gram norm gives a locally integrable field of continuous alternating forms, to which
continuous linear operations on alternating forms, such as wedge products, apply. In particular,
wedging a locally integrable covector field with a constant form keeps it locally integrable.
-/

public section

open TauCeti

namespace MeasureTheory

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {f : X → Covector V k}
  {s : Set X} {μ : Measure X}

/-- The coefficients obtained by evaluating a locally integrable covector field on a fixed
tuple are locally integrable on the same set. -/
theorem LocallyIntegrableOn.covector_coefficient (hf : LocallyIntegrableOn f s μ)
    (v : Fin k → V) : LocallyIntegrableOn (fun x ↦ (f x).ofCovector v) s μ := by
  simpa only [Function.comp_def, Covector.coefficientCLM_apply] using
    (Covector.coefficientCLM v).locallyIntegrableOn_comp hf

/-- The underlying continuous alternating forms of a locally integrable covector field are
locally integrable on the same set. -/
theorem LocallyIntegrableOn.covector_ofCovector (hf : LocallyIntegrableOn f s μ) :
    LocallyIntegrableOn (fun x ↦ (f x).ofCovector) s μ := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Covector.ofCovectorL_apply] using
    (Covector.ofCovectorL V k).toContinuousLinearMap.locallyIntegrableOn_comp hf

/-- Wedging a locally integrable covector field on the left with a constant form keeps it locally
integrable on the same set. -/
theorem LocallyIntegrableOn.covector_const_wedge {j : ℕ} (hf : LocallyIntegrableOn f s μ)
    (α : V [⋀^Fin j]→L[ℝ] ℝ) :
    LocallyIntegrableOn (fun x ↦ Covector.toCovector
      (ContinuousAlternatingMap.wedge α (f x).ofCovector)) s μ := by
  open ContinuousAlternatingMap in
  simpa [Function.comp_def, wedge_def] using
    ((Covector.ofCovectorL V (j + k)).symm.toContinuousLinearMap.comp
      (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) α)).locallyIntegrableOn_comp
      hf.covector_ofCovector

end MeasureTheory
