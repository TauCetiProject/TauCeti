/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables

/-!
# Rigid motions and dilations of solenoidal fields

The incompressibility constraint `div u = 0` does not depend on the choice of Cartesian
coordinates or of the unit of length. An affine isometry `g` of `E` with linear part `L` moves a
vector field `u` to the field `x ↦ L (u (g⁻¹ x))`, which rotates both the points and the values,
and a dilation moves `u` to a multiple of `x ↦ u (r⁻¹ x)`. Both operations are linear isometric
equivalences of `Lᵖ(μ; E)` (`MeasureTheory.Lp.rigidMotionₗᵢ` and
`MeasureTheory.Measure.dilateLp`), for an additive Haar measure `μ`, and this file shows that they
preserve and reflect membership in the solenoidal subspace `Lᵖ_σ`. In general, rotating only the
points or only the values does not preserve it. The corresponding statement for
`MeasureTheory.Measure.translateLp` is `TauCeti.translateLp_mem_solenoidalLp_iff`.

## Main declarations

* `TauCeti.rigidMotionₗᵢ_mem_solenoidalLp_iff`: the action of an affine isometry preserves and
  reflects `Lᵖ_σ`.
* `TauCeti.dilateLp_mem_solenoidalLp_iff`: so does the normalized dilation by `r > 0`.
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Rigid motions preserve and reflect solenoidality.** For an affine isometry `g` of `E` with
linear part `L`, the field `x ↦ L (u (g⁻¹ x))` is solenoidal exactly when `u` is. -/
theorem rigidMotionₗᵢ_mem_solenoidalLp_iff {g : E ≃ᵃⁱ[ℝ] E} {u : Lp E p μ} :
    Lp.rigidMotionₗᵢ μ p g.linearIsometryEquiv g.symm u ∈ solenoidalLp E p μ ↔
      u ∈ solenoidalLp E p μ := by
  suffices h : ∀ (f : E ≃ᵃⁱ[ℝ] E) (v : Lp E p μ), v ∈ solenoidalLp E p μ →
      Lp.rigidMotionₗᵢ μ p f.linearIsometryEquiv f.symm v ∈ solenoidalLp E p μ by
    refine ⟨fun hu ↦ ?_, h g u⟩
    have h' := h g.symm _ hu
    rwa [AffineIsometryEquiv.linearIsometryEquiv_symm, ← Lp.rigidMotionₗᵢ_symm,
      LinearIsometryEquiv.symm_apply_apply] at h'
  intro f v hv
  rw [mem_solenoidalLp_iff] at hv ⊢
  -- Write `f⁻¹ x = L⁻¹ x + f⁻¹ 0`: translate by `f⁻¹ 0`, then rotate by `L`.
  refine ((hv.comp_add_right (V := ⊤) (a := f.symm 0) (mapsTo_univ _ _)
    ).pushforward_linearIsometryEquiv f.linearIsometryEquiv (V := ⊤) (mapsTo_univ _ _)).congr_ae
      (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_rigidMotionₗᵢ f.linearIsometryEquiv f.symm v] with x hx
  have h : f.symm x = f.linearIsometryEquiv.symm x + f.symm 0 := by
    simpa [AffineIsometryEquiv.linearIsometryEquiv_symm] using f.symm.map_vadd 0 x
  rw [hx, h]

/-- **Dilations preserve and reflect solenoidality.** -/
theorem dilateLp_mem_solenoidalLp_iff {r : ℝ} (hr : 0 < r) {u : Lp E p μ} :
    μ.dilateLp ℝ p r hr u ∈ solenoidalLp E p μ ↔ u ∈ solenoidalLp E p μ := by
  suffices h : ∀ (s : ℝ) (hs : 0 < s) (v : Lp E p μ), v ∈ solenoidalLp E p μ →
      μ.dilateLp ℝ p s hs v ∈ solenoidalLp E p μ by
    refine ⟨fun hu ↦ ?_, h r hr u⟩
    have h' := h r⁻¹ (inv_pos.2 hr) _ hu
    rwa [← Measure.dilateLp_symm hr, LinearIsometryEquiv.symm_apply_apply] at h'
  intro s hs v hv
  rw [mem_solenoidalLp_iff] at hv ⊢
  exact ((hv.comp_smul (V := ⊤) (inv_ne_zero hs.ne') (mapsTo_univ _ _)).const_smul _).congr_ae
    (ae_restrict_of_ae (Measure.coeFn_dilateLp hs v).symm)

end TauCeti
