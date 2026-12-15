/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Neuromanifold.Transport

import Mathlib.Tactic.NormNum

/-!
# Examples: transport of parameter equivalence need not be reflected

Changing the outputs or inputs of a model always preserves parameter equivalence
(`TauCeti.Neuromanifold.parameterSetoid_le_postcomp`,
`TauCeti.Neuromanifold.parameterSetoid_le_precomp`). It reflects equivalence for an injective
output map or a surjective input map. These examples, for the scalar linear model
`w ↦ (x ↦ w * x)` over `ℝ`, show that the inclusions can be strict without those hypotheses.

* `parameterSetoid_lt_postcomp_sq`: after squaring the outputs, the parameters `1` and `-1`
  become equivalent, although `x ↦ x` and `x ↦ -x` differ.
* `parameterSetoid_precomp_zero_eq_top` and `parameterSetoid_lt_precomp_zero`: after restricting
  the inputs to the one-point set `{0}`, every parameter realizes the zero function, so all
  parameters become equivalent.
-/

public section

namespace TauCeti.Neuromanifold

/-- Squaring the outputs of the scalar linear model over `ℝ` strictly coarsens parameter
equivalence: the parameters `1` and `-1` become equivalent. Postcomposition with a non-injective
map need not reflect parameter equivalence. -/
theorem parameterSetoid_lt_postcomp_sq :
    parameterSetoid (fun (w x : ℝ) => w * x) <
      parameterSetoid (fun w : ℝ => (fun y : ℝ => y ^ 2) ∘ fun x : ℝ => w * x) := by
  refine lt_of_le_not_ge (parameterSetoid_le_postcomp _ _) fun hle => ?_
  have hpost : parameterSetoid (fun w : ℝ => (fun y : ℝ => y ^ 2) ∘ fun x : ℝ => w * x) 1 (-1) := by
    rw [parameterSetoid_iff]
    funext x
    simp
  have h := congrFun ((parameterSetoid_iff _ _ _).1 (hle hpost)) 1
  norm_num at h

/-- Restricting the inputs of the scalar linear model over `ℝ` to the one-point set `{0}` makes
all parameters equivalent: each realizes the zero function. -/
theorem parameterSetoid_precomp_zero_eq_top :
    parameterSetoid (fun w : ℝ => (fun x : ℝ => w * x) ∘ ((↑) : ({0} : Set ℝ) → ℝ)) = ⊤ := by
  rw [Setoid.eq_top_iff]
  intro w v
  rw [parameterSetoid_iff]
  funext ⟨x, hx⟩
  simp [Set.mem_singleton_iff.1 hx]

/-- Restricting the inputs of the scalar linear model over `ℝ` to the one-point set `{0}`
strictly coarsens parameter equivalence. Precomposition with a non-surjective map need not
reflect parameter equivalence. -/
theorem parameterSetoid_lt_precomp_zero :
    parameterSetoid (fun (w x : ℝ) => w * x) <
      parameterSetoid (fun w : ℝ => (fun x : ℝ => w * x) ∘ ((↑) : ({0} : Set ℝ) → ℝ)) := by
  rw [parameterSetoid_precomp_zero_eq_top, lt_top_iff_ne_top, Ne, Setoid.eq_top_iff]
  intro h
  have h01 := congrFun ((parameterSetoid_iff _ _ _).1 (h 0 1)) 1
  norm_num at h01

end TauCeti.Neuromanifold
