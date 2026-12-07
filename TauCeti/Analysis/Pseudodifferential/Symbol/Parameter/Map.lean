/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Images of parameter-dependent symbols under linear maps of the coefficients

The image `((x, ξ), z) ↦ Φ (a((x, ξ), z))` of a parameter-dependent symbol `a` of order `m` under a
continuous linear map `Φ` of the coefficient spaces is a parameter-dependent symbol of the same
order (`TauCeti.ParameterSymbol.map`), the counterpart of `TauCeti.Symbol.map`. The main example is
the scalar entry `a.map (Symbol.entryMap ℓ e)`, whose coefficient is `ℓ ∘ a((x, ξ), z) ∘ e` for a
vector `e` and a functional `ℓ`: chart quantizations between vector bundles act entry by entry
(`TauCeti.sectionChartSobolevQuantization`), so a parameter-dependent symbol with values in
`V →L[ℂ] W` enters them through its entries.

At each spectral parameter, the image is the image of the symbol at that parameter
(`TauCeti.ParameterSymbol.toSymbol_map`).

## Main definitions

* `TauCeti.ParameterSymbol.map`: the image of a parameter-dependent symbol under a continuous
  linear map of the coefficient spaces.

## Main results

* `TauCeti.ParameterSymbol.coefficient_map`: its coefficient, which vanishes wherever that of the
  symbol does (`TauCeti.ParameterSymbol.coefficient_map_eq_zero_of_coefficient_eq_zero`).
* `TauCeti.ParameterSymbol.map_inclusion`: the image commutes with raising the order.
* `TauCeti.ParameterSymbol.toSymbol_map`: taking the symbol at a spectral parameter commutes with
  the image.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace TauCeti

variable {n : ℕ}

namespace ParameterSymbol

variable {Λ : TopologicalSpace.Opens ℂ} {V W V' W' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {m : ℝ}

/-- The image `((x, ξ), z) ↦ Φ (a((x, ξ), z))` of a parameter-dependent symbol under a continuous
linear map `Φ` of the coefficient spaces is a parameter-dependent symbol of the same order: its
dilated derivatives are the images under `Φ` of those of `a`. For instance
`a.map (Symbol.entryMap ℓ e)` is the scalar entry `ℓ ∘ a((x, ξ), z) ∘ e`. -/
def map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m) :
    ParameterSymbol n Λ V' W' m where
  coefficient := Φ ∘ a.coefficient
  contDiffOn_coefficient := Φ.contDiff.comp_contDiffOn a.contDiffOn_coefficient
  coefficient_of_notMem p hp := by simp [a.coefficient_of_notMem p hp]
  exists_bound K hK k := by
    obtain ⟨C, hC, ha⟩ := a.exists_bound K hK k
    refine ⟨‖Φ‖ * C, by positivity, fun x hx ξ z hz ↦ ?_⟩
    -- Read the dilated derivatives as ordinary derivatives at `0` of the pullback along the
    -- dilation, where `a` is smooth near `0`.
    obtain ⟨hU, h0, haU⟩ := contDiffOn_comp_parameterDilation Λ.isOpen a.contDiffOn_coefficient
      (p := ((x, ξ), z)) hz (parameterWeight ξ z)
    have hk := ha x hx ξ z hz
    rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp] at hk ⊢
    refine (Φ.norm_iteratedFDeriv_comp_left ((haU 0 h0).contDiffAt (hU.mem_nhds h0))
      (by exact_mod_cast le_top)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg Φ)

@[simp]
theorem coefficient_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

/-- The image under a continuous linear map of a parameter-dependent symbol vanishes wherever the
symbol does. -/
theorem coefficient_map_eq_zero_of_coefficient_eq_zero (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))
    {a : ParameterSymbol n Λ V W m} {p : (CoordinateSpace n × CoordinateSpace n) × ℂ}
    (ha : a.coefficient p = 0) : (a.map Φ).coefficient p = 0 := by
  rw [coefficient_map, ha, map_zero]

/-- Taking the image under a continuous linear map commutes with raising the order. -/
@[simp]
theorem map_inclusion (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) {m' : ℝ} (h : m ≤ m')
    (a : ParameterSymbol n Λ V W m) : (inclusion h a).map Φ = inclusion h (a.map Φ) :=
  ParameterSymbol.ext (funext fun p ↦ by simp)

/-- The symbol of the image at a spectral parameter is the image of the symbol at that
parameter. -/
@[simp]
theorem toSymbol_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m)
    (z : ℂ) : (a.map Φ).toSymbol z = (a.toSymbol z).map Φ :=
  Symbol.ext <| funext fun q ↦ by simp

end ParameterSymbol

end TauCeti
