/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Absolute moments of a linear functional over the unit sphere

Let `σ` be the surface measure of the unit sphere `S` of a finite-dimensional real inner product
space, and let `p` be a real number. The integral `∫_S |⟪w, v⟫|^p dσ(v)` depends only on `‖w‖`,
because `σ` is invariant under linear isometries. So it is `‖w‖^p A` for `p ≥ 0`, where `A` is its
value at any unit vector, and `0 < A < ∞`. Averaging over directions in this way recovers the length
of a vector from its components, and bounds for a function on `E` from bounds along lines.

## Main results

* `TauCeti.lintegral_toSphere_eNorm_inner_rpow_congr`: the integral depends only on `‖w‖`.
* `TauCeti.lintegral_toSphere_eNorm_inner_rpow`: it is `‖w‖^p` times its value at a unit vector;
  `TauCeti.lintegral_toSphere_eNorm_apply_rpow` is the form for a continuous linear functional.
* `TauCeti.lintegral_toSphere_eNorm_inner_rpow_ne_zero`,
  `TauCeti.lintegral_toSphere_eNorm_inner_rpow_ne_top`: the value at a unit vector is positive and
  finite.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} {e : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_eNorm_inner_rpow (p : ℝ) (w : E) :
    Continuous fun v : sphere (0 : E) 1 ↦ ‖⟪w, (v : E)⟫‖ₑ ^ p := by
  fun_prop

/-- The integral of `|⟪w, v⟫|^p` over the unit sphere depends only on the norm of `w`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_congr (p : ℝ) {w w' : E} (h : ‖w‖ = ‖w'‖) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere =
      ∫⁻ v : sphere (0 : E) 1, ‖⟪w', (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere := by
  -- The reflection `R` with `R w = w'` preserves the surface measure.
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (w - w'))ᗮ.reflection
  have hR : R w = w' := Submodule.reflection_sub h
  have hσ := R.map_toSphere volume
  rw [R.measurePreserving.map_eq] at hσ
  conv_rhs => rw [← hσ]
  rw [lintegral_map (continuous_eNorm_inner_rpow p w').measurable
    (R.continuous.measurable.subtype_map _)]
  refine lintegral_congr fun v ↦ ?_
  rw [← hR, Subtype.map_coe, R.inner_map_map]

/-- The integral of `|⟪w, v⟫|^p` over the unit sphere, for `p ≥ 0`, is `‖w‖^p` times its value at
any unit vector `e`. -/
theorem lintegral_toSphere_eNorm_inner_rpow (hp : 0 ≤ p) (he : ‖e‖ = 1) (w : E) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪w, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere =
      ‖w‖ₑ ^ p *
        ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere := by
  rw [lintegral_toSphere_eNorm_inner_rpow_congr p (w' := ‖w‖ • e) (by simp [norm_smul, he]),
    ← lintegral_const_mul _ (continuous_eNorm_inner_rpow p e).measurable]
  simp only [real_inner_smul_left, eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hp]

/-- The integral of `|L v|^p` over the unit sphere, for a continuous linear functional `L` and
`p ≥ 0`, is `‖L‖^p` times the integral of `|⟪e, v⟫|^p`, for any unit vector `e`. -/
theorem lintegral_toSphere_eNorm_apply_rpow (hp : 0 ≤ p) (he : ‖e‖ = 1) (L : E →L[ℝ] ℝ) :
    ∫⁻ v : sphere (0 : E) 1, ‖L v‖ₑ ^ p ∂(volume : Measure E).toSphere =
      ‖L‖ₑ ^ p *
        ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere := by
  simpa only [InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.eNorm_map] using
    lintegral_toSphere_eNorm_inner_rpow hp he ((InnerProductSpace.toDual ℝ E).symm L)

/-- The integral of `|⟪e, v⟫|^p` over the unit sphere is positive for a unit vector `e`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_ne_zero (p : ℝ) (he : ‖e‖ = 1) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere ≠ 0 := by
  have hc := continuous_eNorm_inner_rpow p e
  rw [Ne, lintegral_eq_zero_iff hc.measurable, hc.ae_eq_iff_eq _ continuous_zero]
  intro h
  simpa [he] using congrFun h ⟨e, by simpa using he⟩

/-- The integral of `|⟪e, v⟫|^p` over the unit sphere is finite for a unit vector `e` and
`p ≥ 0`. -/
theorem lintegral_toSphere_eNorm_inner_rpow_ne_top (hp : 0 ≤ p) (he : ‖e‖ = 1) :
    ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂(volume : Measure E).toSphere ≠ ⊤ := by
  refine (lt_of_le_of_lt (lintegral_mono (g := 1) fun v ↦ ENNReal.rpow_le_one ?_ hp) ?_).ne
  · have hv : ‖(v : E)‖ = 1 := by simp
    simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe, he, hv] using abs_real_inner_le_norm e (v : E)
  · rw [Pi.one_def, lintegral_one]
    exact measure_lt_top _ _

end TauCeti
