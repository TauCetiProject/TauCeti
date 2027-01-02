/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivatives of list sums

A list sum `z ↦ ∑ f i z` of functions with derivatives `f' i` at a point has the derivative
`∑ f' i` there, allowing repetitions in the list (`HasDerivAt.list_sum`, the counterpart of
`TauCeti.differentiableAt_list_sum`). Lists with repetitions occur as the lists of sublists in the
Leibniz rule for iterated derivatives.
-/

public section

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A list sum of functions with derivatives `f' i` at `r` has the derivative `∑ f' i` at `r`,
allowing repetitions. -/
theorem HasDerivAt.list_sum {ι : Type*} {l : List ι} {f : ι → 𝕜 → F} {f' : ι → F} {r : 𝕜}
    (h : ∀ i ∈ l, HasDerivAt (f i) (f' i) r) :
    HasDerivAt (fun z ↦ (l.map fun i ↦ f i z).sum) (l.map f').sum r := by
  induction l with
  | nil => simpa using hasDerivAt_const r (0 : F)
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))
