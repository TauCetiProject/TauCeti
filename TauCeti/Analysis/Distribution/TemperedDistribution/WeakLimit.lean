/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Distributional limits of `Lᵖ` functions

A sequence of functions bounded by `B` in `L²(E; H)`, with `H` a complex Hilbert space, that
converges in the tempered distributions has as its limit an `L²` function of norm at most `B`
(`MeasureTheory.Lp.exists_eq_toTemperedDistribution_and_norm_le_of_tendsto`). So an estimate which
is uniform along an approximation passes to its distributional limit, without strong convergence.

A bounded sequence in a Hilbert space has a weakly convergent subsequence, weak convergence in `L²`
implies convergence in the tempered distributions, and the norm is weakly lower semicontinuous.

Functions `uᵢ ∈ Lᵖ` with `‖U - uᵢ‖_r → 0` for some `U ∈ Lʳ`, where `r` may differ from `p`, converge
to `U` in the tempered distributions, by Hölder's inequality
(`MeasureTheory.Lp.tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub`).
-/

public section

open Filter Topology
open scoped ENNReal SchwartzMap InnerProductSpace

namespace MeasureTheory.Lp

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure E} [μ.HasTemperateGrowth]

/-- **Distributional limits of bounded sequences in `L²`.** If the functions `u n ∈ L²` have norm
at most `B` and converge to `T` in the tempered distributions, then `T` is an `L²` function of
norm at most `B`. -/
theorem exists_eq_toTemperedDistribution_and_norm_le_of_tendsto {u : ℕ → Lp H 2 μ} {B : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ B) {T : 𝓢'(E, H)}
    (hT : Tendsto (fun n ↦ (u n : 𝓢'(E, H))) atTop (𝓝 T)) :
    ∃ v : Lp H 2 μ, T = v ∧ ‖v‖ ≤ B := by
  have hbdd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨n, rfl⟩; exact hu n⟩
  have : UniformConvexSpace (Lp H 2 μ) :=
    let _ : InnerProductSpace ℝ (Lp H 2 μ) := InnerProductSpace.rclikeToReal ℂ _
    inferInstance
  obtain ⟨v, k, hk, hweak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isBounded (𝕜 := ℂ)
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℂ)) hbdd
  have hL := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto).1 hweak
  refine ⟨v, ?_, ?_⟩
  · ext φ
    refine ext_inner_left ℂ fun h ↦ ?_
    -- Pairing with `φ` and then with `h` is continuous on `L²` and on tempered distributions.
    set ℓ : 𝓢'(E, H) →L[ℂ] ℂ := innerSL ℂ h ∘L PointwiseConvergenceCLM.evalCLM (.id ℂ) H φ
    have h₁ := (ℓ.continuous.tendsto T).comp (hT.comp hk.tendsto_atTop)
    exact tendsto_nhds_unique h₁ (hL (ℓ ∘L Lp.toTemperedDistributionCLM H μ 2))
  · -- Weak lower semicontinuity of the norm.
    have h₁ : ‖innerSL ℂ v v‖ ≤ ‖v‖ * B :=
      le_of_tendsto' (hL (innerSL ℂ v)).norm fun n ↦
        (norm_inner_le_norm (𝕜 := ℂ) v _).trans (by gcongr; exact hu _)
    have h₂ : ‖innerSL ℂ v v‖ = ‖v‖ * ‖v‖ := by simp [inner_self_eq_norm_sq_to_K, sq]
    rcases (norm_nonneg v).eq_or_lt with h0 | hpos
    · exact h0 ▸ (norm_nonneg _).trans (hu 0)
    · exact le_of_mul_le_mul_left (h₂ ▸ h₁) hpos

/-- **Limits in `Lʳ` of functions of `Lᵖ` are limits of distributions.** If `uᵢ ∈ Lᵖ` and `U ∈ Lʳ`
with `‖U - uᵢ‖_r → 0`, then `uᵢ → U` in the tempered distributions. -/
theorem tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub {F ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {l : Filter ι} {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] {u : ι → Lp F p μ} {U : Lp F r μ}
    (h : Tendsto (fun i ↦ eLpNorm (⇑U - ⇑(u i)) r μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (u i : 𝓢'(E, F))) l (𝓝 (U : 𝓢'(E, F))) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ ?_
  have := (ENNReal.HolderConjugate.conjExponent (Fact.out : (1 : ℝ≥0∞) ≤ r)).symm
  have hψ := ψ.memLp (ENNReal.conjExponent r) (ENNReal.HolderConjugate.ne_zero _ r) μ
  have hlim := ENNReal.Tendsto.const_mul h (.inr hψ.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [edist_comm, eDist_eq_eNorm_sub, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, ← integral_sub (Lp.integrable_schwartzMap_smul ψ U)
      (Lp.integrable_schwartzMap_smul ψ (u i))]
  simp_rw [← smul_sub]
  exact TauCeti.enorm_integral_smul_le (p := ENNReal.conjExponent r) (q := r)

end MeasureTheory.Lp
