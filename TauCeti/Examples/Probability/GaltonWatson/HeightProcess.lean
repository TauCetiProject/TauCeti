/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.HeightProcess
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Examples: the height of a critical Bienaymé–Galton–Watson forest at a fixed time

* For the geometric offspring law with parameter `½`, of variance `2`, the constant `2 / σ²` is `1`:
  the height of the vertex `n` is the height of the walk above its running minimum, up to `o(√n)`.
* For the point mass at `1`, which has mean `1` and variance `0`, the walk is constant and the
  vertex `n` has height `n`: the estimate fails, so the hypothesis on the variance cannot be
  dropped.
-/

public section

open MeasureTheory ProbabilityTheory Measure Filter TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.HeightProcess

/-- For geometric offspring with parameter `½`, the height of the vertex `n` and the height of the
walk above its running minimum differ by `o(√n)` in probability. -/
example : TendstoInMeasure (infinitePi fun _ : ℕ ↦ geometricMeasure unitInterval.half)
    (fun n x ↦ ((forestHeight x n : ℝ) - (forestWalk x n - forestWalkInf x n)) / √n) atTop 0 := by
  have hmean : (geometricMeasure unitInterval.half).offspringMean = 1 := by
    rw [offspringMean_def, lintegral_cast_geometricMeasure]
    norm_num
  have hvar : Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure unitInterval.half] = 2 := by
    rw [variance_natCast_geometricMeasure]
    norm_num
  have h := tendstoInMeasure_forestHeight_sub hmean (by rw [hvar]; exact two_pos)
    (Asymptotics.isBigO_refl _ atTop)
  simpa [hvar] using h

/-- For the offspring law `δ₁`, critical but of variance `0`, the walk is `0` and the vertex `n` has
height `n`, so the estimate fails for every constant in place of `2 / σ²`. -/
example (c : ℝ) : ¬ TendstoInMeasure (infinitePi fun _ : ℕ ↦ dirac 1)
    (fun n x ↦ ((forestHeight x n : ℝ) - c * (forestWalk x n - forestWalkInf x n)) / √n)
    atTop 0 := by
  intro h
  have hwalk (k : ℕ) : forestWalk (fun _ ↦ 1) k = 0 := by simp [forestWalk_eq_sum]
  have hheight (n : ℕ) : forestHeight (fun _ ↦ 1) n = n := by simp [forestHeight_def, hwalk]
  have hinf (n : ℕ) : forestWalkInf (fun _ ↦ 1) n = 0 := by simp [forestWalkInf_def, hwalk]
  -- The difference divided by `√n` is `√n`, which is at least `1` for `n ≥ 1`.
  have h1 := tendstoInMeasure_iff_norm.1 h 1 one_pos
  rw [infinitePi_dirac] at h1
  refine zero_ne_one (tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  refine dirac_apply_of_mem ?_
  simpa [hwalk, hheight, hinf, Real.div_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt

end TauCeti.Examples.HeightProcess
