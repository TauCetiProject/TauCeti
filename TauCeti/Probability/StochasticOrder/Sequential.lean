/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.UpperSets
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import TauCeti.Probability.Kernel.Randomization
import TauCeti.Probability.Quantile
import TauCeti.Probability.StochasticOrder.Coupling

/-!
# Sequential construction and products in the usual stochastic order

Two constructions of stochastically ordered multivariate laws.

* **Sequential construction.** If the first coordinates are ordered, `μ₁ ≤st ν₁`, on a Polish
  space with a closed partial order, and the conditional laws `κ x`, `η y` of a real second
  coordinate satisfy `κ x ≤st η y` whenever `x ≤ y`, then the joint laws `μ₁ ⊗ₘ κ` and `ν₁ ⊗ₘ η`
  are ordered for the product order on `α × ℝ`.
* **Products.** Coordinatewise ordered real laws have ordered product laws on `ι → ℝ`, for
  every finite index type `ι`.

Both follow by realizing the laws on one probability space with almost surely ordered random
variables. A real law `ρ` is the image of the uniform law on `(0, 1)` under its quantile
function, and quantiles of ordered laws are ordered
(`MeasureTheory.Measure.cdf_le_iff_quantile_le`). For the sequential construction, an ordered
coupling `π` of `μ₁` and `ν₁` (Strassen's theorem, `TauCeti.stochasticLE_iff_exists_isCoupling`)
is paired with one uniform level `u`, and `(x, y, u)` is sent to `(x, (κ x).quantile u)` and
`(y, (η y).quantile u)`; the quantile is jointly measurable in the condition and the level
(`MeasureTheory.Measure.measurable_quantile_cdf_family`). For products, independent uniform
levels are sent to the coordinatewise quantiles. Images of ordered laws under measurable monotone
maps, such as nondecreasing functions of independent variables, are then ordered by
`TauCeti.StochasticLE.map`.

## Main results

* `TauCeti.StochasticLE.compProd`: the sequential construction.
* `TauCeti.StochasticLE.pi`: products of ordered real laws.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 6.B.3, p. 268,
  and Theorem 1.A.3(b), p. 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- **Sequential construction of ordered joint laws.** On a Polish space `α` with a closed partial
order, let `μ₁ ≤st ν₁`, and let the Markov kernels `κ`, `η` into `ℝ` have ordered conditional
laws along ordered conditions: `cdf (η y) ≤ cdf (κ x)` whenever `x ≤ y`. Then the joint laws are
ordered: `μ₁ ⊗ₘ κ ≤st ν₁ ⊗ₘ η` for the product order on `α × ℝ`. -/
theorem StochasticLE.compProd {α : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [PartialOrder α] [OrderClosedTopology α]
    {μ₁ ν₁ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    (κ η : Kernel α ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] (h₁ : StochasticLE μ₁ ν₁)
    (h : ∀ x y : α, x ≤ y → ∀ t, cdf (η y) t ≤ cdf (κ x) t) :
    StochasticLE (μ₁ ⊗ₘ κ) (ν₁ ⊗ₘ η) := by
  obtain ⟨π, hπ, hle⟩ := (stochasticLE_iff_exists_isCoupling μ₁ ν₁).1 h₁
  have := hπ.isProbabilityMeasure
  set ρ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  have hκm := Measure.measurable_quantile_cdf_family (fun x ↦ κ x) κ.measurable
    fun _ ↦ inferInstance
  have hηm := Measure.measurable_quantile_cdf_family (fun y ↦ η y) η.measurable
    fun _ ↦ inferInstance
  -- Each joint law is the image of `π × ρ` under one coordinate and its conditional quantile.
  have hjoint (ζ : Measure α) (j : α × α → α) (hj : Measurable j) (hζ : π.map j = ζ)
      (θ : Kernel α ℝ) [IsMarkovKernel θ]
      (hθm : Measurable fun q : α × ℝ ↦ (θ q.1).quantile q.2) :
      (π.prod ρ).map (fun p ↦ (j p.1, (θ (j p.1)).quantile p.2)) = ζ ⊗ₘ θ := by
    have : SFinite ζ := hζ ▸ inferInstance
    rw [← θ.map_prod_eq_compProd_of_map ρ (fun x u ↦ (θ x).quantile u) hθm
      fun x ↦ Measure.map_quantile_volume_Ioo (θ x), ← hζ, ← Measure.map_id (μ := ρ),
      Measure.map_prod_map _ _ hj measurable_id,
      Measure.map_map (measurable_fst.prodMk hθm) (hj.prodMap measurable_id),
      Measure.map_id]
    rfl
  rw [← hjoint μ₁ Prod.fst measurable_fst hπ.fst_eq κ hκm,
    ← hjoint ν₁ Prod.snd measurable_snd hπ.snd_eq η hηm]
  have hm (j : α × α → α) (hj : Measurable j) (θ : Kernel α ℝ)
      (hθm : Measurable fun q : α × ℝ ↦ (θ q.1).quantile q.2) :
      Measurable fun p : (α × α) × ℝ ↦ (j p.1, (θ (j p.1)).quantile p.2) :=
    (hj.comp measurable_fst).prodMk (hθm.comp ((hj.comp measurable_fst).prodMk measurable_snd))
  refine stochasticLE_map_of_ae_le (hm _ measurable_fst κ hκm).aemeasurable
    (hm _ measurable_snd η hηm).aemeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hle,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p h₁ h₂
  exact ⟨h₁, (Measure.cdf_le_iff_quantile_le _ _).1 (h _ _ h₁) _ h₂.1 h₂.2⟩

/-- **Products of ordered real laws.** If `μ i ≤st ν i` for every index `i` of a finite type,
in the form `cdf (ν i) ≤ cdf (μ i)`, then the product laws are ordered on `ι → ℝ`:
`Measure.pi μ ≤st Measure.pi ν`. -/
theorem StochasticLE.pi {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i x, cdf (ν i) x ≤ cdf (μ i) x) :
    StochasticLE (Measure.pi μ) (Measure.pi ν) := by
  set ρ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  -- Each product law is the image of the uniform law on the cube under coordinatewise quantiles.
  have hpi (τ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (τ i)] :
      (Measure.pi fun _ : ι ↦ ρ).map (fun u i ↦ (τ i).quantile (u i)) = Measure.pi τ := by
    rw [Measure.pi_map_pi fun i ↦ (Measure.measurable_quantile (τ i)).aemeasurable]
    simp_rw [ρ, Measure.map_quantile_volume_Ioo]
  rw [← hpi μ, ← hpi ν]
  have hm (τ : ι → Measure ℝ) : Measurable fun (u : ι → ℝ) (i : ι) ↦ (τ i).quantile (u i) :=
    Measurable.of_eval fun i ↦ (Measure.measurable_quantile (τ i)).comp (measurable_pi_apply i)
  refine stochasticLE_map_of_ae_le (hm μ).aemeasurable (hm ν).aemeasurable ?_
  have hu : ∀ᵐ u ∂Measure.pi fun _ : ι ↦ ρ, ∀ i, u i ∈ Ioo 0 1 := ae_all_iff.2 fun i ↦
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  filter_upwards [hu] with u hu i
  exact (Measure.cdf_le_iff_quantile_le _ _).1 (h i) _ (hu i).1 (hu i).2

end TauCeti
