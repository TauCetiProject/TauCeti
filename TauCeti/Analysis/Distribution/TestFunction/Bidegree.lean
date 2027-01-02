/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Topology.Algebra.Module.Alternating.Bidegree

/-!
# The bidegree of test functions with values in alternating forms on a product

Let `Ω` be an open subset of a real normed space `E`. A test function on `Ω` with values in the
alternating `m`-forms on a product `E₁ × E₂` is the sum of its components of bidegree `(a, m - a)`,
taken pointwise. Here the arguments of the forms are indexed by any finite type with `m` elements.
For `a + b = m` the test functions with values in the forms of bidegree `(a, b)` are a direct
summand of all of them: the inclusion has a continuous linear left inverse, the projection to the
component. For `E₁ = E₂ = E` these are the test superforms of bidegree `(a, b)`.

## Main definitions

* `TestFunction.bidegreeInclusionCLM`: the inclusion of the test functions with values in the forms
  of bidegree `(a, b)`.
* `TestFunction.bidegreeProjectionCLM`: the projection onto them, where `a + b` is the
  degree of the forms.

## Main results

* `TestFunction.sum_postcompCLM_bidegreeComponentCLM`: a test function is the sum of its components.
* `TestFunction.bidegreeProjectionCLM_bidegreeInclusionCLM`: the projection is a left inverse of the
  inclusion.
* `TestFunction.bidegreeInclusionCLM_bidegreeProjectionCLM`: in the other order the composite is the
  pointwise projection to the component of bidegree `(a, b)`.
-/

public section

noncomputable section

open ContinuousAlternatingMap TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E E₁ E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ}

/-- A test function with values in the alternating forms on `E₁ × E₂` is the sum of its components
of bidegree `(a, m - a)`, where `m` is the number of arguments of the forms. -/
theorem sum_postcompCLM_bidegreeComponentCLM (η : 𝓓^{n}(Ω, (E₁ × E₂) [⋀^ι]→L[ℝ] F)) :
    ∑ a ∈ Finset.range (Fintype.card ι + 1),
      postcompCLM (𝕜 := ℝ) (bidegreeComponentCLM a) η = η := by
  ext1 x
  simpa [sum_apply] using sum_bidegreeComponent (η x)

/-- The inclusion of the test functions with values in the forms of bidegree `(a, b)` on `E₁ × E₂`
into those with values in all alternating forms. -/
def bidegreeInclusionCLM :
    𝓓^{n}(Ω, bidegree ℝ E₁ E₂ F ι a b) →L[ℝ] 𝓓^{n}(Ω, (E₁ × E₂) [⋀^ι]→L[ℝ] F) :=
  postcompCLM (𝕜 := ℝ) (F := bidegree ℝ E₁ E₂ F ι a b)
    (F' := (E₁ × E₂) [⋀^ι]→L[ℝ] F) (bidegree ℝ E₁ E₂ F ι a b).subtypeL

@[simp]
theorem bidegreeInclusionCLM_apply (η : 𝓓^{n}(Ω, bidegree ℝ E₁ E₂ F ι a b)) (x : E) :
    bidegreeInclusionCLM η x = η x := by
  simp [bidegreeInclusionCLM]

/-- The projection of the test functions with values in the forms of degree `a + b` on `E₁ × E₂`
onto those with values in the forms of bidegree `(a, b)`. -/
def bidegreeProjectionCLM (hm : a + b = Fintype.card ι) :
    𝓓^{n}(Ω, (E₁ × E₂) [⋀^ι]→L[ℝ] F) →L[ℝ] 𝓓^{n}(Ω, bidegree ℝ E₁ E₂ F ι a b) :=
  postcompCLM (𝕜 := ℝ) (F := (E₁ × E₂) [⋀^ι]→L[ℝ] F)
    (F' := bidegree ℝ E₁ E₂ F ι a b)
    ((bidegreeComponentCLM a).codRestrict (bidegree ℝ E₁ E₂ F ι a b) fun φ ↦ by
      simpa using bidegreeComponent_mem_bidegree hm φ)

@[simp]
theorem coe_bidegreeProjectionCLM_apply (hm : a + b = Fintype.card ι)
    (η : 𝓓^{n}(Ω, (E₁ × E₂) [⋀^ι]→L[ℝ] F)) (x : E) :
    (bidegreeProjectionCLM hm η x : (E₁ × E₂) [⋀^ι]→L[ℝ] F) = bidegreeComponent a (η x) := by
  simp [bidegreeProjectionCLM]

/-- The projection to the test functions of bidegree `(a, b)` is a left inverse of the inclusion. -/
@[simp]
theorem bidegreeProjectionCLM_bidegreeInclusionCLM (hm : a + b = Fintype.card ι)
    (η : 𝓓^{n}(Ω, bidegree ℝ E₁ E₂ F ι a b)) :
    bidegreeProjectionCLM hm (bidegreeInclusionCLM η) = η := by
  ext1 x
  exact Subtype.ext (by simpa using bidegreeComponent_of_mem_bidegree (η x).property)

/-- The inclusion after the projection to the test functions of bidegree `(a, b)` is the pointwise
projection to the component of bidegree `(a, b)`. -/
theorem bidegreeInclusionCLM_bidegreeProjectionCLM (hm : a + b = Fintype.card ι)
    (η : 𝓓^{n}(Ω, (E₁ × E₂) [⋀^ι]→L[ℝ] F)) :
    bidegreeInclusionCLM (bidegreeProjectionCLM hm η) =
      postcompCLM (bidegreeComponentCLM a) η := by
  ext1 x
  simp

end TestFunction
