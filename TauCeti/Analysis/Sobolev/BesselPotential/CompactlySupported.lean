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
* For `p < q` the constraint is `t + δ ≤ s` with `δ = n (1 / p - 1 / q)`, and the estimate is the
  Sobolev embedding `H^{t + δ, p} ⊆ H^{t, q}` for Schwartz functions
  (`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_lt`), which needs no support condition.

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
  · obtain ⟨C, hC⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_le_of_lt (F := F) hp hp_top hq_top hpq hδ
    exact ⟨C, fun u _ ↦ hC u⟩

end SchwartzMap
