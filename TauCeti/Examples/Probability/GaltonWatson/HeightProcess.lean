/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.HeightProcess
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Examples: the height of a critical Bienaymé–Galton–Watson forest at fixed times

* For the geometric offspring law with parameter `½`, of variance `2`, the constant `2 / σ²` is `1`:
  the height of the vertex `n` is the height of the walk above its running minimum, up to `o(√n)`.
  Divided by `√n`, it converges in distribution to `√2 |Z|` for a standard normal variable `Z`.
* For the Poisson offspring law of mean `1`, of variance `1`, the constant `2 / σ` is `2`: at
  finitely many times, the walk and the height process divided by `√n` converge in distribution to a
  Brownian motion `B` and to `2 (B t - inf_{s ≤ t} B s)`, jointly.
* For the point mass at `1`, which has mean `1` and variance `0`, the walk is constant and the
  vertex `n` has height `n`: the estimate fails, so the hypothesis on the variance cannot be
  dropped.
-/

public section

open MeasureTheory ProbabilityTheory Measure Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.HeightProcess

open GaltonWatsonLocalLimit (offspringMean_geometricMeasure_half variance_geometricMeasure_half)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- For geometric offspring with parameter `½`, the height of the vertex `n` and the height of the
walk above its running minimum differ by `o(√n)` in probability. -/
example : TendstoInMeasure (infinitePi fun _ : ℕ ↦ geometricMeasure unitInterval.half)
    (fun n x ↦ ((forestHeight x n : ℝ) - (forestWalk x n - forestWalkInf x n)) / √n) atTop 0 := by
  have h := tendstoInMeasure_forestHeight_sub offspringMean_geometricMeasure_half
    (by simp [variance_geometricMeasure_half]) (Asymptotics.isBigO_refl _ atTop)
  simpa [variance_geometricMeasure_half] using h

/-- For geometric offspring with parameter `½`, the height of the vertex `n` divided by `√n`
converges in distribution to `√2 |Z|`, where `Z` is a standard normal variable. -/
example {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    TendstoInDistribution (fun (n : ℕ) x ↦ (forestHeight x n : ℝ) / √n) atTop
      (fun ω ↦ √2 * |Z ω|) (fun _ ↦ infinitePi fun _ : ℕ ↦ geometricMeasure unitInterval.half)
      P := by
  simpa [variance_geometricMeasure_half] using tendstoInDistribution_forestHeight_div_sqrt
    offspringMean_geometricMeasure_half (by simp [variance_geometricMeasure_half]) hZ

/-- For Poisson offspring of mean `1`, the walk and the height process divided by `√n` converge
jointly in distribution, at finitely many times, to a Brownian motion and to twice its height above
its running minimum. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (J : Finset ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) x (t : J) ↦
        ((forestWalk x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / √n,
          (forestHeight x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / √n)) atTop
      (fun ω (t : J) ↦ (B t ω, 2 * (B t ω - ⨅ s : Set.Iic (t : ℝ≥0), B s ω)))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ poissonMeasure 1) P := by
  simpa [variance_natCast_poissonMeasure] using
    tendstoInDistribution_forestWalk_prodMk_forestHeight (ν := poissonMeasure 1)
      (by simp [offspringMean_poissonMeasure]) (by simp [variance_natCast_poissonMeasure]) hB J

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
