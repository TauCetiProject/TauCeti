/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Low-pass truncations in homogeneous Besov spaces below the critical order

Let `u ∈ \dot B^s_{p,q}` lie in the space `𝓢'_h` of the bump function `φ`
(`TemperedDistribution.vanishingAtLowFrequencies`), and let `s < n/p`, where `n` is the dimension of
`E` and `n/∞ = 0`. The low-pass truncation `Sₐ u` of `u` at frequency `2^a` is the sum of the blocks
`Pⱼ u`, `j ≤ a`, and Bernstein's inequality bounds these in `L^∞` by `C 2^{j (n/p - s)} ‖u‖`. So
`Sₐ u` is a bounded function, with `‖Sₐ u‖_∞ ≤ C 2^{a (n/p - s)} ‖u‖`. Hence `Sₐ u → 0` uniformly as
`a → -∞`, and `u` lies in the space `𝓢'_h` of every bump function.

## Main declarations

* `TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le`: the low-pass
  truncations are bounded, by `C 2^{a (n/p - s)} ‖u‖`, with `C` independent of `q`.
* `TemperedDistribution.MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_lt`: `u` vanishes at
  low frequencies for every bump function once it does for one.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
-/

public section

open Filter Topology MeasureTheory Distribution Module TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Low-pass truncations below the critical order.** Let `s < n/p`, where `n` is the dimension
of `E` and `n/∞ = 0`. There is `C` such that for every `q`, every `u ∈ \dot B^s_{p,q}` in `𝓢'_h` and
every `a ∈ ℤ` the low-pass truncation of `u` at frequency `2^a` is a bounded function, of `L^∞` norm
at most `C 2^{a (n/p - s)} ‖u‖`. In particular the truncations tend to `0` uniformly as
`a → -∞`. -/
theorem TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le
    (φ : ContDiffBump (0 : E)) (hs : s < finrank ℝ E * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : HomogeneousBesovSpace F φ s p q),
      u.toDistr ∈ vanishingAtLowFrequencies F φ → ∀ a : ℤ,
        ∃ w : Lp F ∞ (volume : Measure E),
          fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u.toDistr = w ∧
            ‖w‖ ≤ C * 2 ^ ((finrank ℝ E * p.toReal⁻¹ - s) * a) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inclusionOfExponentLE_le F φ (le_top : p ≤ ∞)
  set θ : ℝ := finrank ℝ E * p.toReal⁻¹ - s
  have hθ : 0 < θ := sub_pos.2 hs
  have hr1 : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hθ)
  refine ⟨C * (1 - 2 ^ (-θ))⁻¹, mul_nonneg hC0 (inv_nonneg.2 (sub_nonneg.2 hr1.le)),
    fun {q} _ u hu a ↦ ?_⟩
  -- The blocks of `u ∈ \dot B^{-θ}_{∞,q}` of index `a - m` decay geometrically in `m`.
  obtain ⟨v, hv, hvn⟩ : ∃ v : HomogeneousBesovSpace F φ
      (s - finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹)) ∞ q,
      v.toDistr = u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ :=
    ⟨_, toDistr_inclusionOfExponentLE le_top u, hC u⟩
  have hbound (m : ℕ) : ‖v.block (a - m)‖ ≤ C * 2 ^ (θ * a) * ‖u‖ * (2 ^ (-θ)) ^ m := by
    have h := (v.rpow_mul_norm_block_le (a - m)).trans hvn
    rw [← le_div_iff₀' (by positivity), div_eq_mul_inv, ← Real.rpow_neg zero_le_two] at h
    refine h.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, show
      -((s - finrank ℝ E * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹)) * ((a - m : ℤ) : ℝ)) =
        θ * a + -θ * m by simp [θ]; ring, Real.rpow_add two_pos]
    ring
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hr1).mul_left
    (C * 2 ^ (θ * a) * ‖u‖)
  have hsum : Summable fun m : ℕ ↦ v.block (a - m) := .of_norm_bounded hgeom.summable hbound
  refine ⟨∑' m : ℕ, v.block (a - m), ?_, (tsum_of_norm_bounded hgeom hbound).trans_eq (by ring)⟩
  -- The partial sums `∑_{b < j ≤ a} Pⱼ u` telescope to `Sₐ u - S_b u`, and `S_b u → 0`.
  have hlow : HasSum (fun m : ℕ ↦ homogeneousLittlewoodPaleyBlock F φ (a - m) u.toDistr)
      ((∑' m : ℕ, v.block (a - m) : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
    simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply, coe_block, hv] using
      hsum.hasSum.map (Lp.toTemperedDistributionCLM F volume ∞) (ContinuousLinearMap.continuous _)
  have hlim := HasSum.tendsto_sum_Ioc_atBot
    (f := fun j : ℤ ↦ homogeneousLittlewoodPaleyBlock F φ j u.toDistr) hlow
  have h := ((mem_vanishingAtLowFrequencies_iff φ).1 hu).const_sub
    (fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u.toDistr)
  rw [sub_zero] at h
  refine tendsto_nhds_unique (h.congr' ?_) hlim
  filter_upwards [eventually_le_atBot a] with b hb
  rw [← sum_apply, sum_homogeneousLittlewoodPaleyBlock_Ioc φ hb, sub_apply]

/-- **Below the critical order, membership of a Besov distribution in `𝓢'_h` does not depend on the
bump function.** Let `s < n/p`, where `n` is the dimension of `E` and `n/∞ = 0`. If
`u ∈ \dot B^s_{p,q}` lies in the space `𝓢'_h` of the bump function `φ`, then it lies in the space
`𝓢'_h` of every bump function `φ'`. -/
theorem TemperedDistribution.MemHomogeneousBesov.mem_vanishingAtLowFrequencies_of_lt
    {φ : ContDiffBump (0 : E)} {q : ℝ≥0∞} {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < finrank ℝ E * p.toReal⁻¹) (hφ : u ∈ vanishingAtLowFrequencies F φ)
    (φ' : ContDiffBump (0 : E)) : u ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨C, -, hC⟩ :=
    TauCeti.HomogeneousBesovSpace.exists_fourierMultiplierCLM_toDistr_eq_and_norm_le (F := F) φ hs
  have hv := (hu.mono (le_top : q ≤ ∞)).toDistr_toHomogeneousBesovSpace
  choose w hw hwn using hC (hu.mono (le_top : q ≤ ∞)).toHomogeneousBesovSpace (hv.symm ▸ hφ)
  rw [hv] at hw
  refine mem_vanishingAtLowFrequencies_of_tendsto_Lp hw (squeeze_zero_norm hwn ?_) φ'
  have h : Tendsto (fun a : ℤ ↦ (2 : ℝ) ^ ((finrank ℝ E * p.toReal⁻¹ - s) * a)) atBot (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (Tendsto.const_mul_atBot (sub_pos.2 hs)
        (tendsto_intCast_atBot_iff.2 tendsto_id))
  simpa using (h.const_mul C).mul_const _
