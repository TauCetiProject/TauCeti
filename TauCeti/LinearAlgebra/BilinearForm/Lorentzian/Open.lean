/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Lorentzian forms are open among symmetric forms

On a normed real space, the continuous bilinear forms whose bilinear form is Lorentzian form an
open subset of the symmetric ones: nondegeneracy is an open condition, and near a symmetric
nondegenerate form the negative index of inertia is constant. In the family form, a continuous
family of continuous bilinear forms that is Lorentzian at a parameter stays Lorentzian at nearby
parameters where it is symmetric. This is the stability of the Lorentzian signature under small
perturbations of a metric.

## Main results

* `ContinuousAt.eventually_toBilinForm_isLorentzian`: a continuous family of continuous bilinear
  forms, Lorentzian at `x`, is Lorentzian near `x` wherever it is symmetric.
* `ContinuousLinearMap.isOpen_setOf_isLorentzian_toBilinForm`: the Lorentzian forms are open in
  the space of symmetric continuous bilinear forms.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous family of continuous bilinear forms which is Lorentzian at `x` is Lorentzian at
every parameter near `x` where it is symmetric. -/
theorem ContinuousAt.eventually_toBilinForm_isLorentzian {X : Type*} [TopologicalSpace X]
    {g : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hg : ContinuousAt g x)
    (hx : (g x).toBilinForm.IsLorentzian) :
    ∀ᶠ y in 𝓝 x, (g y).toBilinForm.IsSymm → (g y).toBilinForm.IsLorentzian := by
  have := hx.finiteDimensional
  filter_upwards [hg.eventually_toBilinForm_nondegenerate hx.nondegenerate,
    ContinuousLinearMap.eventually_sigNeg_toBilinForm_eq_of_continuousAt hx.isSymm hg
      hx.nondegenerate] with y hnd hneg hsymm
  exact ⟨hsymm, hnd, hneg.trans hx.sigNeg_eq_one⟩

/-- **The Lorentzian forms are open among the symmetric forms.** In the space of symmetric
continuous bilinear forms on a normed real space, the Lorentzian ones form an open set. -/
theorem ContinuousLinearMap.isOpen_setOf_isLorentzian_toBilinForm :
    IsOpen {B : {B : E →L[ℝ] E →L[ℝ] ℝ // B.toBilinForm.IsSymm} |
      B.val.toBilinForm.IsLorentzian} := by
  refine isOpen_iff_mem_nhds.mpr fun B hB ↦ ?_
  filter_upwards [continuous_subtypeVal.continuousAt.eventually_toBilinForm_isLorentzian hB]
    with B' hB'
  exact hB' B'.property
