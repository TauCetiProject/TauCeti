/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Weak convergence of finite mixtures

Finite mixtures preserve weak convergence when their simplex weights converge and each
component with positive limiting weight converges weakly. Components whose limiting weights
vanish need not converge: their weighted total masses tend to zero.

The results use `ProbabilityMeasure` and its weak topology, and apply to arbitrary topological
measurable spaces with measurable open sets. In particular, no metrizability or sequential
convergence assumption is needed. Joint continuity follows when all component laws vary
continuously, including at the boundary of the simplex of weights.

The components need not be probability measures everywhere. In
`TauCeti.Probability.continuous_finiteMixtureMeasure_of_pos` each component is only required to
be a probability measure, and to vary continuously, on the open set where its weight is positive.
This covers totalized families whose components leave their valid parameter range, or become
zero, where their weights vanish.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Topology
open scoped NNReal

namespace TauCeti.Probability

variable {I B D : Type*} [Fintype I] [MeasurableSpace B]

variable [TopologicalSpace B] [OpensMeasurableSpace B]

/-- Finite mixtures converge weakly if their weights converge and every component with
positive limiting weight converges weakly. No convergence of a disappearing component is
required. -/
theorem tendsto_finiteMixtureMeasure {F : Filter D} {p : D → StdSimplex ℝ≥0 I}
    {p₀ : StdSimplex ℝ≥0 I} {K : D → I → ProbabilityMeasure B}
    {K₀ : I → ProbabilityMeasure B} (hp : Tendsto p F (𝓝 p₀))
    (hK : ∀ i, 0 < p₀.weights i → Tendsto (fun d ↦ K d i) F (𝓝 (K₀ i))) :
    Tendsto (fun d ↦
      (finiteMixtureMeasure (p d) (fun i ↦ (K d i : Measure B))).toProbabilityMeasure)
      F (𝓝 (finiteMixtureMeasure p₀ (fun i ↦ (K₀ i : Measure B))).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  simp only [Function.comp_def, toFiniteMeasure_finiteMixtureMeasure]
  apply tendsto_finsetSum
  intro i _
  have hw := ((StdSimplex.continuous_weights_apply_nnreal i).tendsto p₀).comp hp
  by_cases hi : p₀.weights i = 0
  · simp only [hi, zero_smul]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa [FiniteMeasure.mass, hi, Function.comp_def] using hw
  · exact hw.smul (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto
      (K₀ i) |>.comp (hK i (pos_iff_ne_zero.mpr hi)))

variable [TopologicalSpace D]

/-- Continuous weights and weakly continuous probability components give a weakly continuous
finite mixture, also where some weights vanish. -/
theorem continuous_finiteMixtureMeasure {p : D → StdSimplex ℝ≥0 I}
    {K : D → I → ProbabilityMeasure B} (hp : Continuous p)
    (hK : ∀ i, Continuous fun d ↦ K d i) :
    Continuous (fun d ↦
      (finiteMixtureMeasure (p d) (fun i ↦ (K d i : Measure B))).toProbabilityMeasure) := by
  rw [continuous_iff_continuousAt]
  intro d
  exact tendsto_finiteMixtureMeasure hp.continuousAt fun i _ ↦ (hK i).continuousAt

/-- Finite mixtures with continuous simplex weights vary weakly continuously when every
component is a probability measure, and varies weakly continuously, on the open set where its
weight is positive. Nothing is assumed of a component where its weight vanishes: it may, for
instance, leave the valid parameter range of its family there. -/
theorem continuous_finiteMixtureMeasure_of_pos {p : D → StdSimplex ℝ≥0 I}
    {K : D → I → Measure B} (hp : Continuous p)
    (hprob : ∀ d i, 0 < (p d).weights i → IsProbabilityMeasure (K d i))
    (hK : ∀ i, Continuous (Y := ProbabilityMeasure B) fun d : {d // 0 < (p d).weights i} ↦
      (⟨K d i, hprob d i d.property⟩ : ProbabilityMeasure B)) :
    Continuous (Y := ProbabilityMeasure B) fun d ↦ (⟨finiteMixtureMeasure (p d) (K d),
      isProbabilityMeasure_finiteMixtureMeasure_of_pos (hprob d)⟩ : ProbabilityMeasure B) := by
  refine continuous_iff_continuousAt.2 fun d₀ ↦ ?_
  -- Replace the zero-weight components by a fixed probability measure; this changes no mixture.
  let ν : ProbabilityMeasure B := ⟨finiteMixtureMeasure (p d₀) (K d₀),
    isProbabilityMeasure_finiteMixtureMeasure_of_pos (hprob d₀)⟩
  let K' (d : D) (i : I) : ProbabilityMeasure B :=
    if h : 0 < (p d).weights i then ⟨K d i, hprob d i h⟩ else ν
  have hmix (d : D) :
      finiteMixtureMeasure (p d) (fun i ↦ (K' d i : Measure B)) =
        finiteMixtureMeasure (p d) (K d) :=
    finiteMixtureMeasure_congr fun i hi ↦ by simp [K', hi]
  -- Each modified component is continuous at `d₀` once its weight there is positive.
  have hK' (i : I) (hi : 0 < (p d₀).weights i) :
      Tendsto (fun d ↦ K' d i) (𝓝 d₀) (𝓝 (K' d₀ i)) := by
    have hU : IsOpen {d | 0 < (p d).weights i} :=
      isOpen_lt continuous_const ((StdSimplex.continuous_weights_apply_nnreal i).comp hp)
    have hcont : ContinuousOn (fun d ↦ K' d i) {d | 0 < (p d).weights i} :=
      continuousOn_iff_continuous_domRestrict.2
        ((hK i).congr fun d ↦ ProbabilityMeasure.toMeasure_injective (by simp [K', d.property]))
    exact hcont.continuousAt (hU.mem_nhds hi)
  have heq (d : D) :
      (finiteMixtureMeasure (p d) fun i ↦ (K' d i : Measure B)).toProbabilityMeasure =
        ⟨finiteMixtureMeasure (p d) (K d),
          isProbabilityMeasure_finiteMixtureMeasure_of_pos (hprob d)⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simpa using hmix d)
  simpa only [ContinuousAt, heq] using tendsto_finiteMixtureMeasure hp.continuousAt hK'

end TauCeti.Probability
