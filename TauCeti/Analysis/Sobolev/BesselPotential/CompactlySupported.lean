/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding

/-!
# Changing the exponent of `H^{s,p}` for a common compact support

Let `E` be a finite-dimensional real inner product space of dimension `n` and `H^{s,p}` Mathlib's
Bessel-potential spaces on `E`. On all of `E` the spaces `H^{s,p}` for different exponents are not
nested, but for Schwartz functions supported in a fixed compact set `K` every exponent controls
every other one, at a cost in the order fixed by scaling: for `1 < p, q < ∞` and real orders `t ≤ s`
with `t + n (1 / p - 1 / q) ≤ s` there is a constant `C` with

`‖u‖_{H^{t,q}} ≤ C ‖u‖_{H^{s,p}}`

for every Schwartz function `u` supported in `K`
(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`).

* For `q ≤ p` the constraint is `t ≤ s`. A Schwartz cutoff `χ` equal to `1` on `K` fixes `u`, and
  multiplication by `χ` maps `H^{t,p}` boundedly into `H^{t,q}`
  (`BesselPotentialSpace.smulLeftCLMOfLE`): this is where the compact support is used.
* For `p < q` in positive dimension the constraint is `t + δ ≤ s` with `δ = n (1 / p - 1 / q)`,
  and the estimate is the Sobolev embedding `H^{t + δ, p} ⊆ H^{t, q}`
  (`BesselPotentialSpace.sobolevEmbedding`), which needs no support condition.
* In dimension `0` the space `E` is a point, the Bessel potentials are the identity, and every
  `H^{s,p}` norm of `u` is `‖u 0‖` times a power of the measure of the point.

This is how estimates on the `L²` Sobolev scale, such as those coming from the Hilbert space
structure of `H^s`, are transferred to the `Lᵖ` scale for localized functions, for instance for
the chart readings of a function on a compact manifold.

## Main results

* `SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`: for Schwartz
  functions supported in a compact set, `‖u‖_{H^{t,q}} ≤ C ‖u‖_{H^{s,p}}` whenever `t ≤ s` and
  `t + n (1 / p - 1 / q) ≤ s`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  `H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on `ℝⁿ`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- On a point, the `H^{s,p}` norm of a Schwartz function `u` is `‖u 0‖` times the `1 / p`-th power
of the measure of the point, whatever the order `s`: the Bessel potentials are the identity. -/
private theorem norm_toBesselPotentialSpaceCLM_of_subsingleton [Subsingleton E] (s : ℝ)
    (hp : 1 ≤ p) (u : 𝓢(E, F)) :
    ‖toBesselPotentialSpaceCLM s p u‖ =
      ‖u 0‖ * ((volume : Measure E) Set.univ ^ (1 / p.toReal)).toReal := by
  have hJ : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) = fun _ ↦ 1 := by
    ext x
    simp [Subsingleton.elim x 0]
  have hu : (u : E → F) = fun _ ↦ u 0 := funext fun x ↦ by rw [Subsingleton.elim x 0]
  rw [norm_toBesselPotentialSpaceCLM_eq_eLpNorm, hJ, fourierMultiplierCLM_const, one_smul,
    ContinuousLinearMap.id_apply, hu,
    eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne volume), ENNReal.toReal_mul,
    toReal_eNorm]

/-- For `q ≤ p`, a Schwartz cutoff `χ` equal to `1` on `K` fixes every `u` supported in `K`, and
multiplication by `χ` lowers the exponent from `p` to `q`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset_of_le {K : Set E}
    (hK : IsCompact K) (hp_top : p ≠ ∞) (hq : 1 < q) (hqp : q ≤ p) {s t : ℝ} (hts : t ≤ s) :
    ∃ C, ∀ u : 𝓢(E, F), Function.support u ⊆ K →
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨χ, -, -, hχ⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ K)
  set L : H^{s, p}(E, F) →L[ℂ] H^{t, q}(E, F) :=
    BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp χ ∘L BesselPotentialSpace.inclusion hts
  refine ⟨‖L‖, fun u hu ↦ ?_⟩
  have hχu : SchwartzMap.smulLeftCLM F (χ : E → ℂ) u = u := by
    ext x
    rw [smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    by_cases hx : x ∈ Function.support u
    · rw [hχ.self_of_nhdsSet x (hu hx), one_smul]
    · rw [Function.notMem_support.1 hx, smul_zero]
  have hL : L (toBesselPotentialSpaceCLM s p u) = toBesselPotentialSpaceCLM t q u := by
    refine BesselPotentialSpace.ext ?_
    simp only [L, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLMOfLE,
      BesselPotentialSpace.toDistr_inclusion, toDistr_toBesselPotentialSpaceCLM]
    rw [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq, hχu]
  rw [← hL]
  exact L.le_opNorm _

/-- In dimension `0` all the norms `‖u‖_{H^{s,p}}` are multiples of `‖u 0‖`, so each controls every
other one. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_le_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (hp : 1 ≤ p) (hq : 1 ≤ q) (s t : ℝ) :
    ∃ C, ∀ u : 𝓢(E, F),
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hn
  have : IsFiniteMeasure (volume : Measure E) :=
    ⟨by simp [(isCompact_univ (X := E)).measure_lt_top (μ := volume)]⟩
  have ha : 0 < ((volume : Measure E) Set.univ ^ (1 / p.toReal)).toReal := ENNReal.toReal_pos
    (ENNReal.rpow_pos (Measure.measure_univ_pos.2 (NeZero.ne volume))
      (measure_ne_top _ _)).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  refine ⟨((volume : Measure E) Set.univ ^ (1 / q.toReal)).toReal /
    ((volume : Measure E) Set.univ ^ (1 / p.toReal)).toReal, fun u ↦ le_of_eq ?_⟩
  rw [norm_toBesselPotentialSpaceCLM_of_subsingleton t hq,
    norm_toBesselPotentialSpaceCLM_of_subsingleton s hp]
  field_simp

/-- For `p < q` in positive dimension `n`, the Sobolev embedding `H^{t + δ, p} ⊆ H^{t, q}`,
`δ = n (1 / p - 1 / q)`, bounds `‖u‖_{H^{t,q}}` by `‖u‖_{H^{s,p}}` when `t + δ ≤ s`, with no support
condition. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_le_of_lt
    (hn : 0 < Module.finrank ℝ E) (hp : 1 < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hpq : p < q)
    {s t : ℝ} (hδ : t + Module.finrank ℝ E * (p.toReal⁻¹ - q.toReal⁻¹) ≤ s) :
    ∃ C, ∀ u : 𝓢(E, F),
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  lift p to ℝ≥0 using hp_top
  lift q to ℝ≥0 using hq_top
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal] at hδ
  have hp' : 1 < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp'
  set δ : ℝ := Module.finrank ℝ E * ((p : ℝ)⁻¹ - (q : ℝ)⁻¹)
  have hδ0 : 0 < δ := mul_pos (by exact_mod_cast hn)
    (sub_pos.2 (inv_strictAnti₀ hp0 (by exact_mod_cast hpq)))
  have hpq' : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / Module.finrank ℝ E := by
    have : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [δ]
    field_simp
    ring
  set L : H^{s, p}(E, F) →L[ℂ] H^{t, q}(E, F) :=
    BesselPotentialSpace.sobolevEmbedding E F t hδ0 hp' hpq' ∘L BesselPotentialSpace.inclusion hδ
  refine ⟨‖L‖, fun u ↦ ?_⟩
  have hL : L (toBesselPotentialSpaceCLM s p u) = toBesselPotentialSpaceCLM t q u :=
    BesselPotentialSpace.ext (by simp [L])
  rw [← hL]
  exact L.le_opNorm _

/-- **Changing the exponent of `H^{s,p}` for a common compact support.** Let `K` be a compact set,
`1 < p, q < ∞`, and `t ≤ s` real orders with `t + n (1 / p - 1 / q) ≤ s`, where `n` is the
dimension of `E`. There is a constant `C` such that every Schwartz function `u` supported in `K`
satisfies `‖u‖_{H^{t,q}} ≤ C ‖u‖_{H^{s,p}}`. For `q ≤ p` the condition is `t ≤ s`; for `p < q` it is
the Sobolev embedding condition `t + δ ≤ s`, `δ = n (1 / p - 1 / q)`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset {K : Set E} (hK : IsCompact K)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ} (hts : t ≤ s)
    (hδ : t + Module.finrank ℝ E * (p.toReal⁻¹ - q.toReal⁻¹) ≤ s) :
    ∃ C, ∀ u : 𝓢(E, F), Function.support u ⊆ K →
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  rcases le_or_gt q p with hqp | hpq
  · exact exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset_of_le hK hp_top hq hqp hts
  rcases (Module.finrank ℝ E).eq_zero_or_pos with hn | hn
  · obtain ⟨C, hC⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_le_of_finrank_eq_zero (F := F) hn hp.le hq.le s t
    exact ⟨C, fun u _ ↦ hC u⟩
  · obtain ⟨C, hC⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_le_of_lt (F := F) hn hp hp_top hq_top hpq hδ
    exact ⟨C, fun u _ ↦ hC u⟩

end SchwartzMap
