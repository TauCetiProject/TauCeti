/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Geometric.Splitting
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Examples: the Strang splitting

* The Strang splitting of the pendulum `q' = p`, `p' = -sin q` into the kick `(0, -sin q)` and the
  drift `(p, 0)`, which is the leapfrog method, has local error `O(t³)` everywhere.
* The exponent `3` in `TauCeti.strangStep_sub_flow_isBigO` cannot be improved. For the kick `(0, q)`
  and the drift `(p, 0)`, whose sum generates `q'' = q`, the Strang step from `(0, 1)` has first
  component `t`, while the flow has first component `sinh t`. The two differ by at least `t³ / 6`
  for `t ≥ 0`, so the local error is not `o(t³)`.
-/

public section

open Asymptotics Filter Topology
open scoped NNReal

namespace TauCeti.Examples.Splitting

/-- The drift `(q, p) ↦ (p, 0)`. -/
def drift (z : ℝ × ℝ) : ℝ × ℝ := (z.2, 0)

/-- The drift is `1`-Lipschitz. -/
theorem lipschitzWith_drift : LipschitzWith 1 drift :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by simp [drift, Prod.dist_eq]

/-- The kick `(q, p) ↦ (0, F q)` of a force `F`. -/
def kick (F : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (0, F z.1)

/-- The kick of a `K`-Lipschitz force is `K`-Lipschitz. -/
theorem lipschitzWith_kick {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    LipschitzWith K (kick F) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    simpa [kick, Prod.dist_eq] using (hF.dist_le_mul z.1 w.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ (dist z.2 w.2)) K.coe_nonneg)

/-- The drift is smooth. -/
theorem contDiff_drift : ContDiff ℝ 2 drift := by
  unfold drift; fun_prop

/-- The kick of a `C²` force is `C²`. -/
theorem contDiff_kick {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (kick F) := by
  unfold kick; fun_prop

-- The leapfrog method for the pendulum has local error `O(t³)` at every point.
example (z : ℝ × ℝ) :
    (fun t ↦ strangStep (lipschitzWith_kick Real.lipschitzWith_sin.neg) lipschitzWith_drift t z -
        flowOfLipschitz (fun x ↦ kick (-Real.sin) x + drift x)
          ((lipschitzWith_kick Real.lipschitzWith_sin.neg).add lipschitzWith_drift) t z)
      =O[𝓝 0] fun t ↦ t ^ 3 :=
  strangStep_sub_flow_isBigO _ _ (contDiff_kick Real.contDiff_sin.neg).contDiffAt
    contDiff_drift.contDiffAt

/-! ### The order is exactly two -/

/-- The drift moves the position with constant momentum. -/
theorem flowOfLipschitz_drift (t : ℝ) (z : ℝ × ℝ) :
    flowOfLipschitz drift lipschitzWith_drift t z = (z.1 + t * z.2, z.2) := by
  have h := eq_flowOfLipschitz lipschitzWith_drift (γ := fun t ↦ (z.1 + t * z.2, z.2))
    (fun s ↦ by
      simpa [drift] using
        (((hasDerivAt_id' s).mul_const z.2).const_add z.1).prodMk (hasDerivAt_const s z.2)) t
  simpa using h.symm

/-- The kick changes the momentum at constant position. -/
theorem flowOfLipschitz_kick {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (t : ℝ) (z : ℝ × ℝ) :
    flowOfLipschitz (kick F) (lipschitzWith_kick hF) t z = (z.1, z.2 + t * F z.1) := by
  have h := eq_flowOfLipschitz (lipschitzWith_kick hF) (γ := fun t ↦ (z.1, z.2 + t * F z.1))
    (fun s ↦ by
      simpa [kick] using
        (hasDerivAt_const s z.1).prodMk (((hasDerivAt_id' s).mul_const (F z.1)).const_add z.2)) t
  simpa using h.symm

/-- The flow of `q' = p`, `p' = q` from `(0, 1)` is `(sinh t, cosh t)`. -/
theorem flowOfLipschitz_kick_id_add_drift (t : ℝ) :
    flowOfLipschitz (fun x ↦ kick id x + drift x)
        ((lipschitzWith_kick LipschitzWith.id).add lipschitzWith_drift) t (0, 1) =
      (Real.sinh t, Real.cosh t) := by
  have h := eq_flowOfLipschitz ((lipschitzWith_kick LipschitzWith.id).add lipschitzWith_drift)
    (γ := fun t ↦ (Real.sinh t, Real.cosh t)) (fun s ↦ by
      simpa [kick, drift] using (Real.hasDerivAt_sinh s).prodMk (Real.hasDerivAt_cosh s)) t
  simpa using h.symm

-- The local error of the Strang splitting is not `o(t³)`.
example : ¬ (fun t ↦ strangStep (lipschitzWith_kick LipschitzWith.id) lipschitzWith_drift t (0, 1) -
        flowOfLipschitz (fun x ↦ kick id x + drift x)
          ((lipschitzWith_kick LipschitzWith.id).add lipschitzWith_drift) t (0, 1))
      =o[𝓝 0] fun t ↦ t ^ 3 := by
  intro h
  have h' := ((h.bound (by norm_num : (0 : ℝ) < 1 / 7)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, ht0 : 0 < t⟩ := h'.exists
  have hsinh : t + t ^ 3 / 6 ≤ Real.sinh t := by
    have := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by positivity) (Real.hasSum_sinh t)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    exact this
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  have hS : strangStep (lipschitzWith_kick LipschitzWith.id) lipschitzWith_drift t (0, 1) =
      (t, 1 + t / 2 * t) := by
    rw [strangStep_def, flowOfLipschitz_kick .id, flowOfLipschitz_drift, flowOfLipschitz_kick .id]
    simp
  rw [hS, flowOfLipschitz_kick_id_add_drift, Real.norm_of_nonneg ht3.le] at ht
  have h1 := (norm_fst_le _).trans ht
  rw [Prod.fst_sub, Real.norm_eq_abs, abs_le] at h1
  linarith [h1.1]

end TauCeti.Examples.Splitting
