/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Statistics.Bayes.HamiltonianFlow
public import TauCeti.Statistics.Bayes.Liouville
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Examples: Liouville's theorem

* The flow of the harmonic oscillator, a rotation of the phase plane, preserves area.
* With friction, `q' = p`, `p' = -c p` for `c ≠ 0`, the flow for a time `t ≠ 0` does not preserve
  area: it multiplies areas by `exp (-c t)`. The force depends on the momentum, so this field is not
  of the form `(p, -g q)`.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.Liouville

/-- The rotation `TauCeti.oscillatorEvolution t` preserves area, as the flow of the harmonic
oscillator. -/
theorem measurePreserving_oscillatorEvolution (t : ℝ) :
    MeasurePreserving (oscillatorEvolution t) (volume : Measure (ℝ × ℝ)) volume := by
  have hv : LipschitzWith (max 1 1) (separableHamiltonianField fun q : ℝ ↦ q) :=
    LipschitzWith.id.separableHamiltonianField
  have h := hv.measurePreserving_globalSolution_separableHamiltonianField (μ := volume) t
  rwa [funext fun z ↦ HamiltonianFlow.globalSolution_harmonicOscillator hv z t] at h

/-- The flow of the equations `q' = p`, `p' = -c p` with friction, for `c ≠ 0`. For `c = 0` the
formula has the value `(q, p)` in Lean, which is not the flow. -/
noncomputable def dampedFlow (c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + (1 - Real.exp (-c * t)) / c * z.2, Real.exp (-c * t) * z.2)

/-- The coordinates of `TauCeti.Examples.Liouville.dampedFlow`. -/
theorem dampedFlow_apply (c t : ℝ) (z : ℝ × ℝ) :
    dampedFlow c t z = (z.1 + (1 - Real.exp (-c * t)) / c * z.2, Real.exp (-c * t) * z.2) :=
  (rfl)

/-- `TauCeti.Examples.Liouville.dampedFlow` starts at the given state. -/
@[simp]
theorem dampedFlow_zero (c : ℝ) (z : ℝ × ℝ) : dampedFlow c 0 z = z := by simp [dampedFlow]

/-- For `c ≠ 0`, `TauCeti.Examples.Liouville.dampedFlow` solves `q' = p`, `p' = -c p`. -/
theorem hasDerivAt_dampedFlow {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ dampedFlow c s z)
      ((dampedFlow c t z).2, -c * (dampedFlow c t z).2) t := by
  have he : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * -c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-c)).exp
  refine (HasDerivAt.prodMk ((((he.const_sub 1).div_const c).mul_const z.2).const_add z.1)
    (he.mul_const z.2)).congr_deriv ?_
  ext
  · simp only [dampedFlow]
    field
  · simp only [dampedFlow]
    ring

/-- With friction the flow does not preserve area. -/
theorem not_measurePreserving_dampedFlow {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    ¬ MeasurePreserving (dampedFlow c t) (volume : Measure (ℝ × ℝ)) volume := fun h ↦ by
  -- The flow is linear with determinant `exp (-c t)`.
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![1, (1 - Real.exp (-c * t)) / c; 0, Real.exp (-c * t)]
  have hf : dampedFlow c t = f := by
    ext z <;> simp [f, dampedFlow, Matrix.toLin_finTwoProd_apply]
  have hdet : LinearMap.det f = Real.exp (-c * t) := by
    simp [f, LinearMap.det_toLin, Matrix.det_fin_two]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h1 := (ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one volume
    (LinearMap.toContinuousLinearMap f).toContinuousAffineMap).1 (by simpa [hf] using h)
  replace h1 : |LinearMap.det f| = 1 := by simpa using h1
  rw [hdet, Real.abs_exp, Real.exp_eq_one_iff] at h1
  exact mul_ne_zero hc ht (by linarith)

end TauCeti.Examples.Liouville
