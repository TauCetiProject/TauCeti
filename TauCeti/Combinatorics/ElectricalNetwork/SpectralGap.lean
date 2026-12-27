/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
public import TauCeti.Combinatorics.ElectricalNetwork.Dirichlet.Eigenvalue
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.Data.ENNReal.Operations
import TauCeti.Probability.MarkovChain.MeanHittingTime.SpectralGap
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré inequality of a network from hitting times

Let `N` be a finite electrical network with weights `c x`, total weight `c_G` and Dirichlet energy
`D(f) = ½ ∑ x, ∑ y, c x y * (f x - f y) ^ 2`. The random walk of `N` is reversible with respect to
`π {x} = c x / c_G`, its Dirichlet form is `D(f) / c_G`, and the variance of `f` under `π` is
`(∑ x, c x * (f x - m) ^ 2) / c_G`, where `m = (∑ x, c x * f x) / c_G`. This file bounds weighted
sums of squares by the energy, with the largest mean hitting time `max_y E_y τ_B` as the constant,
and deduces a lower bound for the spectral gap `γ` of the walk.

If every vertex can reach `B`, then `∑ x, c x * f x ^ 2 ≤ (max_y E_y τ_B) * D(f)` for every `f`
vanishing on `B`. On a preconnected network and for a single vertex `z` this gives the Poincaré
inequality `∑ x, c x * (f x - m) ^ 2 ≤ (max_y E_y τ_z) * D(f)`, and hence
`1 ≤ γ * max_y E_y τ_z` when there are at least two vertices. With one vertex the walk does not
move, `γ` is the junk value `0` and the bound fails.

In the other direction `γ * π(B) * ∑ x, c x * f x ^ 2 ≤ D(f)` for every `f` vanishing on `B`.
Applied to an eigenfunction of the principal Dirichlet eigenvalue `λ_B`, the least energy of such
an `f` with `∑ x, c x * f x ^ 2 = 1`, this gives `γ * π(B) ≤ λ_B`, that is, `γ ≤ λ_B / π(B)` for
nonempty `B`, whenever some vertex of positive weight lies outside `B`. On a preconnected network
it is enough that some vertex lies outside `B`. Connectivity cannot be dropped: if `B` is a
component that carries all the weight and the vertices outside `B` are isolated without loops,
then `π(B) = 1`, the gap can be positive, and `λ_B` is the junk value `0`.

## Main results

* `TauCeti.ElectricalNetwork.dirichletForm_walk`: the Dirichlet form of the walk is `D(f) / c_G`.
* `TauCeti.ElectricalNetwork.variance_stationaryMeasure`: the variance under `π`.
* `TauCeti.ElectricalNetwork.sum_weight_mul_sq_le_iSup_meanHittingTime_mul`:
  `∑ x, c x * f x ^ 2 ≤ (max_y E_y τ_B) * D(f)` for `f` vanishing on `B`.
* `TauCeti.ElectricalNetwork.sum_weight_mul_sq_le_meanHittingTime_mul`: the Poincaré inequality
  with the constant `max_y E_y τ_z`.
* `TauCeti.ElectricalNetwork.one_le_spectralGap_mul_iSup_meanHittingTime`:
  `1 ≤ γ * max_y E_y τ_z`.
* `TauCeti.ElectricalNetwork.spectralGap_mul_measureReal_mul_sum_weight_mul_sq_le_dirichletEnergy`:
  `γ * π(B) * ∑ x, c x * f x ^ 2 ≤ D(f)` for `f` vanishing on `B`.
* `TauCeti.ElectricalNetwork.spectralGap_mul_measureReal_le_dirichletEigenvalue` and
  `TauCeti.ElectricalNetwork.spectralGap_mul_measureReal_le_dirichletEigenvalue_of_preconnected`:
  `γ * π(B) ≤ λ_B`.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Communications in Mathematical Physics 228 (2002), 219–255,
  Lemma 4.2.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V) {f : V → ℝ} {B : Set V}

/-! ### The Dirichlet form and the variance of the walk -/

/-- The variance of `f` under the stationary measure is `(∑ x, c x * (f x - m) ^ 2) / c_G`, where
`m = (∑ x, c x * f x) / c_G`. -/
theorem variance_stationaryMeasure (f : V → ℝ) :
    Var[f; N.stationaryMeasure] =
      (∑ x, N.weight x * (f x - (∑ y, N.weight y * f y) / N.totalWeight) ^ 2) /
        N.totalWeight := by
  simp [variance_fintype, integral_stationaryMeasure, sum_div, div_mul_eq_mul_div]

/-- **The Dirichlet form of the walk** under its stationary measure is the Dirichlet energy divided
by the total weight. -/
theorem dirichletForm_walk (f : V → ℝ) :
    N.walk.dirichletForm N.stationaryMeasure f = N.dirichletEnergy f / N.totalWeight := by
  have h (x y : V) : N.stationaryMeasure.real {x} * (N.walk x).real {y} =
      N.cond x y / N.totalWeight := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
      stationaryMeasure_singleton_mul_walk_apply_singleton,
      ENNReal.toReal_ofReal (div_nonneg (N.nonneg x y) N.totalWeight_nonneg)]
  simp_rw [Kernel.dirichletForm_def, dirichletEnergy_def, mul_assoc, h, div_right_comm _ (2 : ℝ),
    sum_div]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-! ### Weighted sums of squares and the energy -/

/-- If the mean hitting time of `B` is at most `T` from every vertex outside `B`, then
`∑ x, c x * f x ^ 2 ≤ T * D(f)` for every `f` vanishing on `B`. -/
theorem sum_weight_mul_sq_le_mul_dirichletEnergy {T : ℝ}
    (hT : ∀ x ∉ B, N.walk.meanHittingTime (Measure.dirac x) B ≤ ENNReal.ofReal T)
    (hf : ∀ x ∈ B, f x = 0) :
    ∑ x, N.weight x * f x ^ 2 ≤ T * N.dirichletEnergy f := by
  rcases N.totalWeight_nonneg.eq_or_lt with h0 | hpos
  · -- Without weights both sides vanish.
    have hw := N.totalWeight_eq_zero_iff.1 h0.symm
    simp [hw, dirichletEnergy_def, fun x => N.weight_eq_zero_iff.1 (hw x)]
  have h := N.isReversible_walk.integral_sq_le_mul_dirichletForm hT hf
  rwa [integral_stationaryMeasure, dirichletForm_walk, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hpos] at h

/-- **Barta's bound for a network.** On a finite network in which every vertex can reach `B`,
`∑ x, c x * f x ^ 2 ≤ (max_y E_y τ_B) * D(f)` for every `f` vanishing on `B`. When a single vertex
lies outside `B` this is an equality. -/
theorem sum_weight_mul_sq_le_iSup_meanHittingTime_mul
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (hf : ∀ x ∈ B, f x = 0) :
    ENNReal.ofReal (∑ x, N.weight x * f x ^ 2) ≤
      (⨆ y, N.walk.meanHittingTime (Measure.dirac y) B) *
        ENNReal.ofReal (N.dirichletEnergy f) := by
  obtain ⟨T, hT0, hT, hle⟩ := ENNReal.exists_iSup_eq_ofReal <| iSup_ne_top fun y =>
    N.meanHittingTime_walk_ne_top_of_forall_reachable hB y
  rw [hT, ← ENNReal.ofReal_mul hT0]
  exact ENNReal.ofReal_le_ofReal
    (N.sum_weight_mul_sq_le_mul_dirichletEnergy (fun x _ => hle x) hf)

/-- **The Poincaré inequality of a network from hitting times.** On a finite preconnected network,
for every vertex `z` and every `f`, with `m = (∑ x, c x * f x) / c_G` the weighted average of `f`,
`∑ x, c x * (f x - m) ^ 2 ≤ (max_y E_y τ_z) * D(f)`. -/
theorem sum_weight_mul_sq_le_meanHittingTime_mul (hN : N.graph.Preconnected) (z : V) (f : V → ℝ) :
    ENNReal.ofReal (∑ x, N.weight x * (f x - (∑ y, N.weight y * f y) / N.totalWeight) ^ 2) ≤
      (⨆ y, N.walk.meanHittingTime (Measure.dirac y) {z}) *
        ENNReal.ofReal (N.dirichletEnergy f) := by
  rcases N.totalWeight_nonneg.eq_or_lt with h0 | hpos
  · simp [N.totalWeight_eq_zero_iff.1 h0.symm]
  have := N.isProbabilityMeasure_stationaryMeasure hpos
  obtain ⟨T, hT0, hT, hle⟩ := ENNReal.exists_iSup_eq_ofReal <| iSup_ne_top fun y =>
    N.meanHittingTime_walk_ne_top hN y z
  rw [hT, ← ENNReal.ofReal_mul hT0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := N.isReversible_walk.variance_le_mul_dirichletForm (fun x _ => hle x) f
  rwa [variance_stationaryMeasure, dirichletForm_walk, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hpos] at h

/-! ### The spectral gap -/

/-- **The spectral gap of a network from hitting times.** On a finite preconnected network with at
least two vertices, the spectral gap `γ` of the walk satisfies `1 ≤ γ * max_y E_y τ_z` for every
vertex `z`. -/
theorem one_le_spectralGap_mul_iSup_meanHittingTime [Nontrivial V] (hN : N.graph.Preconnected)
    (z : V) :
    1 ≤ ENNReal.ofReal (N.walk.spectralGap N.stationaryMeasure) *
      ⨆ y, N.walk.meanHittingTime (Measure.dirac y) {z} := by
  have hpos : 0 < N.totalWeight :=
    (N.weight_pos_of_preconnected hN z).trans_le (N.weight_le_totalWeight z)
  have := N.isProbabilityMeasure_stationaryMeasure hpos
  obtain ⟨T, -, hT, hle⟩ := ENNReal.exists_iSup_eq_ofReal <| iSup_ne_top fun y =>
    N.meanHittingTime_walk_ne_top hN y z
  rw [hT, ← ENNReal.ofReal_mul Kernel.spectralGap_nonneg, ENNReal.one_le_ofReal]
  -- No vertex carries the whole weight, so some function has nonzero variance.
  have hlt (x : V) : N.stationaryMeasure.real {x} < 1 := by
    obtain ⟨y, hy⟩ := exists_ne x
    rw [measureReal_stationaryMeasure_singleton, div_lt_one hpos, totalWeight_def]
    exact single_lt_sum hy (mem_univ x) (mem_univ y) (N.weight_pos_of_preconnected hN y)
      fun w _ _ => N.weight_nonneg w
  exact N.isReversible_walk.one_le_spectralGap_mul
    (exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one _ hlt) fun x _ => hle x

/-- **An energy bound from the spectral gap.** On every finite network, for the spectral gap `γ` of
the walk and its stationary measure `π`, `γ * π(B) * ∑ x, c x * f x ^ 2 ≤ D(f)` for every `f`
vanishing on `B`. -/
theorem spectralGap_mul_measureReal_mul_sum_weight_mul_sq_le_dirichletEnergy
    (hf : ∀ x ∈ B, f x = 0) :
    N.walk.spectralGap N.stationaryMeasure * N.stationaryMeasure.real B *
      ∑ x, N.weight x * f x ^ 2 ≤ N.dirichletEnergy f := by
  rcases N.totalWeight_nonneg.eq_or_lt with h0 | hpos
  · simpa [N.totalWeight_eq_zero_iff.1 h0.symm] using N.dirichletEnergy_nonneg f
  have := N.isProbabilityMeasure_stationaryMeasure hpos
  have h := Kernel.spectralGap_mul_measureReal_mul_integral_sq_le_dirichletForm (κ := N.walk)
    (π := N.stationaryMeasure) hf
  rwa [integral_stationaryMeasure, dirichletForm_walk, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hpos] at h

/-- **The spectral gap and the principal Dirichlet eigenvalue.** If some vertex outside `B` has
positive weight, then the spectral gap `γ` of the walk and its stationary measure `π` satisfy
`γ * π(B) ≤ λ_B`, where `λ_B` is the principal Dirichlet eigenvalue. -/
theorem spectralGap_mul_measureReal_le_dirichletEigenvalue {B : Finset V}
    (hB : ∃ x ∉ B, 0 < N.weight x) :
    N.walk.spectralGap N.stationaryMeasure * N.stationaryMeasure.real B ≤
      N.dirichletEigenvalue B := by
  obtain ⟨f, hf, h1, hE⟩ := exists_dirichletEnergy_eq_dirichletEigenvalue hB
  have h := N.spectralGap_mul_measureReal_mul_sum_weight_mul_sq_le_dirichletEnergy
    (B := (B : Set V)) hf
  rwa [h1, hE, mul_one] at h

/-- **The spectral gap and the principal Dirichlet eigenvalue on a preconnected network.** If some
vertex lies outside `B`, then the spectral gap `γ` of the walk and its stationary measure `π`
satisfy `γ * π(B) ≤ λ_B`, that is, `γ ≤ λ_B / π(B)` when `B` is also nonempty. -/
theorem spectralGap_mul_measureReal_le_dirichletEigenvalue_of_preconnected
    (hN : N.graph.Preconnected) {B : Finset V} (hBc : ∃ x, x ∉ B) :
    N.walk.spectralGap N.stationaryMeasure * N.stationaryMeasure.real B ≤
      N.dirichletEigenvalue B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  obtain ⟨x, hx⟩ := hBc
  have : Nontrivial V := ⟨b, x, ne_of_mem_of_not_mem hb hx⟩
  exact N.spectralGap_mul_measureReal_le_dirichletEigenvalue
    ⟨x, hx, N.weight_pos_of_preconnected hN x⟩

end TauCeti.ElectricalNetwork
