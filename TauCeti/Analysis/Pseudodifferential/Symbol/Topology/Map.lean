/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Continuity of the maps of coefficient spaces of symbols

The image `a.map Φ` of a symbol under a continuous linear map `Φ` of the coefficient spaces
(`TauCeti.Symbol.map`), such as the passage to a scalar entry `ℓ ∘ a ∘ e`
(`TauCeti.Symbol.entryMap`), has seminorms at most `C` times those of `a` when `‖Φ T‖ ≤ C ‖T‖`
(`TauCeti.Symbol.seminorm_map_le`); for an entry, `C = ‖ℓ‖ ‖e‖`
(`TauCeti.Symbol.norm_entryMap_apply_le`). Hence `a ↦ a.map Φ` is continuous for the topology of the
symbols of order `m` (`TauCeti.Symbol.continuous_map`), and it commutes with raising the order
(`TauCeti.Symbol.inclusion_map`). These are the facts needed to pass bounds and continuity of a
family of matrix-valued symbols to the families of its scalar entries.
-/

public section

noncomputable section

open TopologicalSpace (Compacts)

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] {m : ℝ}

/-- If a continuous linear map `Φ` of the coefficient spaces satisfies `‖Φ T‖ ≤ C ‖T‖`, the
seminorms of the image `a.map Φ` of a symbol are at most `C` times those of `a`. -/
theorem seminorm_map_le {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ T, ‖Φ T‖ ≤ C * ‖T‖) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) :
    Symbol.seminorm K α β (a.map Φ) ≤ C * Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β _ (mul_nonneg hC (apply_nonneg _ _)) fun x hx ξ ↦ ?_
  rw [mixedDeriv_map, mul_assoc]
  exact (hΦ _).trans (mul_le_mul_of_nonneg_left (le_seminorm K α β a hx ξ) hC)

/-- The scalar entry `ℓ ∘ T ∘ e` of an operator `T` has norm at most `‖ℓ‖ ‖e‖ ‖T‖`. -/
theorem norm_entryMap_apply_le (ℓ : W →L[ℂ] ℂ) (e : V) (T : V →L[ℂ] W) :
    ‖entryMap ℓ e T‖ ≤ ‖ℓ‖ * ‖e‖ * ‖T‖ := by
  rw [entryMap_apply]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc, mul_comm ‖e‖]
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]

/-- The image `a ↦ a.map Φ` of symbols under a continuous linear map `Φ` of the coefficient spaces
is continuous. -/
@[fun_prop]
theorem continuous_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) :
    Continuous (map Φ : Symbol n V W m → Symbol n V' W' m) := by
  refine continuous_iff_continuousAt.2 fun a₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  -- `p (a.map Φ - a₀.map Φ) ≤ ‖Φ‖ p (a - a₀)`, and `p (a - a₀)` tends to `0` as `a → a₀`.
  have hc : Continuous fun a ↦ Symbol.seminorm K α β (a - a₀) := by
    simpa only [Function.comp_def, seminormFamily_apply] using
      (withSeminorms.continuous_seminorm (K, α, β)).comp (continuous_sub_right a₀)
  have h : Filter.Tendsto (fun a ↦ ‖Φ‖ * Symbol.seminorm K α β (a - a₀)) (nhds a₀)
      (nhds (‖Φ‖ * 0)) :=
    (hc.tendsto' a₀ 0 (by simp)).const_mul _
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with a ha
  rw [seminormFamily_apply, ← Symbol.map_sub]
  exact (seminorm_map_le (norm_nonneg Φ) Φ.le_opNorm K α β _).trans_lt ha

/-- Raising the order of a symbol commutes with its image under a continuous linear map of the
coefficient spaces. -/
theorem inclusion_map {m' : ℝ} (h : m ≤ m') (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))
    (a : Symbol n V W m) : inclusion h (a.map Φ) = (inclusion h a).map Φ := by
  ext1
  funext p
  simp [coefficient_inclusion]

end Symbol

end TauCeti
