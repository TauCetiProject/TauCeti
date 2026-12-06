/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Continuity of the images of symbols under maps of the coefficients

For a continuous real-linear map `Φ : (V →L[ℂ] W) → (V' →L[ℂ] W')`, the image `a ↦ a.map Φ`
of symbols of order `m` (`TauCeti.Symbol.map`) applies `Φ` to every mixed derivative of the
coefficient, so it multiplies each seminorm `p_{K,α,β}` by at most `‖Φ‖`
(`TauCeti.Symbol.seminorm_map_le`) and is continuous for the topology of the symbol class
(`TauCeti.Symbol.continuous_map`). The main instance is the scalar entry `ℓ ∘ a(x, ξ) ∘ v` of a
matrix-valued symbol (`TauCeti.Symbol.entryMap`), through which matrix-valued symbols are
quantized componentwise.
-/

public section

noncomputable section

open Filter TopologicalSpace
open scoped Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] {m : ℝ}

/-- The image of a symbol under a continuous linear map `Φ` of the coefficients has seminorms
`p_{K,α,β}` at most `‖Φ‖` times those of the symbol. -/
theorem seminorm_map_le (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (a.map Φ) ≤ ‖Φ‖ * Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β _ (by positivity) fun x hx ξ ↦ ?_
  rw [mixedDeriv_map, mul_assoc]
  exact Φ.le_opNorm_of_le (le_seminorm K α β a hx ξ)

/-- The image `a ↦ a.map Φ` of symbols under a continuous linear map of the coefficients is
continuous for the topology of the symbol class. -/
theorem continuous_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) :
    Continuous (map (n := n) (m := m) Φ) := by
  refine continuous_iff_continuousAt.2 fun a₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds _ _]
  rintro ⟨K, α, β⟩ ε hε
  have h := (withSeminorms.tendsto_nhds id a₀).1 tendsto_id (K, α, β) (ε / (‖Φ‖ + 1))
    (by positivity)
  filter_upwards [h] with a ha
  simp only [seminormFamily_apply, id] at ha ⊢
  rw [← Symbol.map_sub]
  calc Symbol.seminorm K α β ((a - a₀).map Φ) ≤ ‖Φ‖ * Symbol.seminorm K α β (a - a₀) :=
        seminorm_map_le Φ K α β _
    _ ≤ (‖Φ‖ + 1) * Symbol.seminorm K α β (a - a₀) := by
        gcongr
        linarith
    _ < ε := by
        rwa [lt_div_iff₀' (by positivity)] at ha

end Symbol

end TauCeti
