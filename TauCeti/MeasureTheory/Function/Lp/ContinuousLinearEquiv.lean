/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Postcomposition on `Lᵖ` by continuous linear equivalences

Mathlib's `ContinuousLinearMap.compLpL` postcomposes `Lp E p μ` classes with a continuous linear
map. For a continuous linear equivalence `e : E ≃L[𝕜] F`, postcomposition with `e` and with
`e.symm` are mutually inverse, which gives the continuous linear equivalence
`ContinuousLinearEquiv.compLpL e p μ : Lp E p μ ≃L[𝕜] Lp F p μ`. It is the counterpart for
continuous linear equivalences of `LinearIsometryEquiv.compLpₗᵢ`; at the level of
`ContinuousLinearMap.compLp` the inverse laws are `ContinuousLinearEquiv.symm_compLp_compLp` and
`ContinuousLinearEquiv.compLp_symm_compLp`. In particular, postcomposition
with an invertible continuous linear map is invertible
(`ContinuousLinearMap.IsInvertible.compLpL`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearEquiv

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (e : E ≃L[𝕜] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- Postcomposing `Lᵖ` classes with a continuous linear equivalence `e : E ≃L[𝕜] F`, bundled as a
continuous linear equivalence `Lp E p μ ≃L[𝕜] Lp F p μ` with inverse postcomposition with
`e.symm`. -/
def compLpL : Lp E p μ ≃L[𝕜] Lp F p μ :=
  .ofContinuousLinearMap ((e : E →L[𝕜] F).compLpL p μ) ((e.symm : F →L[𝕜] E).compLpL p μ)
    (by rw [ContinuousLinearMap.compLpL_comp_compLpL, e.coe_comp_coe_symm,
      ContinuousLinearMap.id_compLpL])
    (by rw [ContinuousLinearMap.compLpL_comp_compLpL, e.coe_symm_comp_coe,
      ContinuousLinearMap.id_compLpL])

/-- As a continuous linear map, `e.compLpL p μ` is `ContinuousLinearMap.compLpL` of `e`. -/
@[simp]
theorem coe_compLpL : (e.compLpL p μ : Lp E p μ →L[𝕜] Lp F p μ) = (e : E →L[𝕜] F).compLpL p μ :=
  (rfl)

/-- Applied to `u`, `e.compLpL p μ` is `ContinuousLinearMap.compLpL` of `e` applied to `u`. -/
@[simp]
theorem compLpL_apply (u : Lp E p μ) : e.compLpL p μ u = (e : E →L[𝕜] F).compLpL p μ u :=
  (rfl)

/-- The inverse of `e.compLpL p μ` is postcomposition with `e.symm`. -/
@[simp]
theorem symm_compLpL : (e.compLpL p μ).symm = e.symm.compLpL p μ :=
  (rfl)

variable {e p μ}

/-- `e.compLpL p μ u` is almost everywhere `e ∘ u`. -/
theorem coeFn_compLpL (u : Lp E p μ) : e.compLpL p μ u =ᵐ[μ] fun a ↦ e (u a) :=
  (e : E →L[𝕜] F).coeFn_compLpL u

omit [Fact (1 ≤ p)] in
/-- Postcomposing an `Lᵖ` class with `e` and then with `e.symm` gives it back. -/
theorem symm_compLp_compLp (u : Lp E p μ) :
    (e.symm : F →L[𝕜] E).compLp ((e : E →L[𝕜] F).compLp u) = u := by
  rw [ContinuousLinearMap.compLp_compLp, e.coe_symm_comp_coe, ContinuousLinearMap.id_compLp]

omit [Fact (1 ≤ p)] in
/-- Postcomposing an `Lᵖ` class with `e.symm` and then with `e` gives it back. -/
theorem compLp_symm_compLp (u : Lp F p μ) :
    (e : E →L[𝕜] F).compLp ((e.symm : F →L[𝕜] E).compLp u) = u :=
  e.symm.symm_compLp_compLp u

omit [Fact (1 ≤ p)] in
/-- Applying `e` pointwise to the postcomposition of `u` with `e.symm` recovers `u` almost
everywhere. -/
theorem apply_symm_compLp_ae_eq (u : Lp F p μ) :
    (fun a ↦ e ((e.symm : F →L[𝕜] E).compLp u a)) =ᵐ[μ] u := by
  filter_upwards [(e.symm : F →L[𝕜] E).coeFn_compLp u] with a ha
  rw [ha, coe_coe, apply_symm_apply]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Postcomposing `Lᵖ` classes with an invertible continuous linear map is invertible. -/
theorem IsInvertible.compLpL {L : E →L[𝕜] F} (hL : L.IsInvertible) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure α) : (L.compLpL p μ).IsInvertible := by
  obtain ⟨e, rfl⟩ := hL
  exact ⟨e.compLpL p μ, e.coe_compLpL p μ⟩

end ContinuousLinearMap
