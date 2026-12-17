/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Fernique
import TauCeti.Analysis.Normed.Operator.Rotation.Basic

/-!
# The stabilization map of `V × V`

The linear map `TauCeti.stabilizationMap θ : V × V → V × V`,
`(u, v) ↦ (cos² θ • u + sin² θ • v, (sin θ * cos θ) • (v - u))`, is the scaling
`(u, v) ↦ (cos θ • u, sin θ • v)` followed by Mathlib's rotation `ContinuousLinearMap.rotation θ`.
Applied to `(e₀ x, e₁ x)` it gives the stabilization track between two embeddings
(`TauCeti.Geometry.Manifold.Immersion.Stabilization`).

## Main definitions

* `TauCeti.stabilizationMap θ`: the stabilization map.

## Main results

* `TauCeti.stabilizationMap_apply`: the map in coordinates.
* `TauCeti.fst_eq_or_snd_eq_of_stabilizationMap_apply_eq`: two pairs with the same image agree in
  one component.
-/

public section

noncomputable section

open Real

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The linear map -/

/-- The linear map `(u, v) ↦ (cos² θ • u + sin² θ • v, (sin θ * cos θ) • (v - u))` of `V × V`:
the map `(u, v) ↦ (cos θ • u, sin θ • v)` followed by Mathlib's rotation
`ContinuousLinearMap.rotation θ`, `(u, v) ↦ (cos θ • u + sin θ • v, -sin θ • u + cos θ • v)`. -/
def stabilizationMap (θ : ℝ) : (V × V) →L[ℝ] (V × V) :=
  (ContinuousLinearMap.rotation θ).comp
    ((cos θ • ContinuousLinearMap.id ℝ V).prodMap (sin θ • ContinuousLinearMap.id ℝ V))

theorem stabilizationMap_def (θ : ℝ) :
    stabilizationMap (V := V) θ = (ContinuousLinearMap.rotation θ).comp
      ((cos θ • ContinuousLinearMap.id ℝ V).prodMap (sin θ • ContinuousLinearMap.id ℝ V)) :=
  (rfl)

/-- The stabilization map in coordinates. -/
@[simp]
theorem stabilizationMap_apply (θ : ℝ) (p : V × V) :
    stabilizationMap θ p = (cos θ ^ 2 • p.1 + sin θ ^ 2 • p.2, (sin θ * cos θ) • (p.2 - p.1)) := by
  ext <;> simp [stabilizationMap_def, ContinuousLinearMap.rotation_apply, smul_smul] <;> module

/-- The stabilization map determines at least one input component: two pairs with the same image
agree in their first or in their second component (the first when `cos θ ≠ 0`, the second when
`sin θ ≠ 0`). -/
theorem fst_eq_or_snd_eq_of_stabilizationMap_apply_eq {θ : ℝ} {p q : V × V}
    (h : stabilizationMap θ p = stabilizationMap θ q) : p.1 = q.1 ∨ p.2 = q.2 := by
  -- Undo the rotation: what remains is `(cos θ • u, sin θ • v)`.
  have h' := congrArg (ContinuousLinearMap.rotation (-θ)) h
  simp only [stabilizationMap_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.rotation_neg_rotation_cancel_apply, ContinuousLinearMap.coe_prodMap',
    Prod.ext_iff, Prod.map_fst, Prod.map_snd, smul_apply, ContinuousLinearMap.id_apply] at h'
  by_cases hc : cos θ = 0
  · have hs : sin θ ≠ 0 := fun hs ↦ by simpa [hs, hc] using sin_sq_add_cos_sq θ
    exact Or.inr (smul_right_injective V hs h'.2)
  · exact Or.inl (smul_right_injective V hc h'.1)

end TauCeti
