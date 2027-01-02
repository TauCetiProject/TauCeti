/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The synthesis seminorm of a finite tuple

A finite tuple `x` of vectors in a seminormed space defines the seminorm `z ↦ ‖∑ i, z i • x i‖` on
the coefficient space `ι → 𝕜`. Its moments under a product measure are random norms of the tuple,
see `TauCeti.Probability.RandomSums.Norm.Seminorm`.

## Main definitions

* `TauCeti.synthesisSeminorm`: the seminorm `z ↦ ‖∑ i, z i • x i‖`.

## Main results

* `TauCeti.continuous_synthesisSeminorm`: it is continuous, over every normed field.
-/

public noncomputable section

namespace TauCeti

variable {𝕜 ι E : Type*} [NormedField 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The *synthesis seminorm* `z ↦ ‖∑ i, z i • x i‖` of a finite tuple `x` of vectors, on the space
of coefficient families. -/
def synthesisSeminorm (x : ι → E) : Seminorm 𝕜 (ι → 𝕜) :=
  (normSeminorm 𝕜 E).comp (Fintype.linearCombination 𝕜 x)

/-- The synthesis seminorm is the pullback of the norm along the linear combination map. -/
theorem synthesisSeminorm_def (x : ι → E) :
    synthesisSeminorm 𝕜 x = (normSeminorm 𝕜 E).comp (Fintype.linearCombination 𝕜 x) := (rfl)

@[simp]
theorem synthesisSeminorm_apply (x : ι → E) (z : ι → 𝕜) :
    synthesisSeminorm 𝕜 x z = ‖∑ i, z i • x i‖ := by
  rw [synthesisSeminorm_def, Seminorm.comp_apply, coe_normSeminorm, Fintype.linearCombination_apply]

/-- The synthesis seminorm is continuous. The field may be any normed field, whereas
`Seminorm.continuous_of_finiteDimensional` needs it to be complete and nontrivially normed. -/
theorem continuous_synthesisSeminorm (x : ι → E) : Continuous (synthesisSeminorm 𝕜 x) := by
  simp only [funext (synthesisSeminorm_apply x)]
  fun_prop

end TauCeti
