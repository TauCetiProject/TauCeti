/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Algebra.MonoidAlgebra.CharEval.TorusCharacter

/-!
# Analyticity of Laurent polynomials along the split torus

Let `f w : ι → 𝕝ˣ` be a point of the split torus that depends on `w`. If every coordinate of `f`
is analytic at `z`, then so is the value at `f w` of every Laurent polynomial `P` in the variables
indexed by `ι`, that is `w ↦ (Pi.basisFun ℤ ι).addMonoidAlgebraLift (f w) P`: it is a finite sum
of constant multiples of products of integer powers of the coordinates, which do not vanish.

## Main results

* `Module.Basis.analyticAt_addMonoidAlgebraLift_basisFun`: the value of a Laurent polynomial along
  a map to the torus with analytic coordinates is analytic.

## Provenance

The special case of the points `ε a * exp (w * t a)` is part of the proof of
`New.Orbital.eq_mul_offOrbitIntegral_of_pos` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace Module.Basis

variable {ι 𝕜 𝕝 E : Type*} [Finite ι] [NontriviallyNormedField 𝕜] [NormedField 𝕝]
  [NormedAlgebra 𝕜 𝕝] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Laurent polynomials are analytic along analytic maps to the torus.** If every coordinate of
`f : E → ι → 𝕝ˣ` is analytic at `z`, then for every Laurent polynomial `P` the value
`w ↦ P(f w)` is analytic at `z`. -/
theorem analyticAt_addMonoidAlgebraLift_basisFun {f : E → ι → 𝕝ˣ} {z : E}
    (hf : ∀ a, AnalyticAt 𝕜 (fun w ↦ (f w a : 𝕝)) z) (P : AddMonoidAlgebra 𝕝 (ι → ℤ)) :
    AnalyticAt 𝕜 (fun w ↦ (Pi.basisFun ℤ ι).addMonoidAlgebraLift (f w) P) z := by
  have := Fintype.ofFinite ι
  simp only [addMonoidAlgebraLift_basisFun_apply, Finsupp.sum, TauCeti.torusCharacter_def,
    Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact Finset.analyticAt_fun_sum _ fun γ _ ↦ analyticAt_const.mul <|
    Finset.analyticAt_fun_prod _ fun a _ ↦ (hf a).fun_zpow (Units.ne_zero _)

end Module.Basis
