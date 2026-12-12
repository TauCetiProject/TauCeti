/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.MeasureTheory.Function.L0.Complete
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Local convergence in measure on σ-finite measure spaces

A family of functions converges *locally in measure* for `μ` if it converges in measure for
`μ.restrict A` for every measurable set `A` of finite `μ`-measure. This is the natural mode of
convergence for a.e. classes on an infinite measure space, where convergence in `μ`-measure
itself is too strong.

On a σ-finite measure space, local convergence in measure is ordinary convergence in measure
for any finite measure `κ` equivalent to `μ`, for instance Mathlib's `μ.toFinite`. Convergence
in `κ`-measure restricts to every set of finite `μ`-measure since `μ.restrict A ≪ κ`; for the
converse, exhaust the space by sets of finite `μ`-measure and use that `κ` gives their
complements vanishing mass. Consequently the bounded integral pseudometric of `TauCeti.L0 E κ`
induces local convergence in measure (it is a metric when `E` is a `T0Space`), and for a complete
target `E` a sequence that is Cauchy in measure on every set of finite measure converges locally
in measure to a strongly measurable limit.

## Main results

* `MeasureTheory.tendstoInMeasure_of_forall_restrict`: local convergence in `μ`-measure gives
  convergence in `κ`-measure for every finite `κ ≪ μ`.
* `MeasureTheory.tendstoInMeasure_iff_forall_restrict`: for an equivalent finite measure `κ`,
  convergence in `κ`-measure is local convergence in `μ`-measure.
* `MeasureTheory.tendstoInMeasure_restrict_of_tendsto_ae`: almost everywhere convergence of a
  sequence gives local convergence in measure.
* `MeasureTheory.exists_seq_tendsto_ae_of_forall_restrict`: local convergence in measure along a
  nontrivial countably generated filter gives almost everywhere convergence along a sequence
  tending to that filter.
* `TauCeti.L0.tendsto_iff_forall_tendstoInMeasure_restrict`: the pseudometric of `L0 E κ`
  induces local convergence in `μ`-measure.
* `TauCeti.L0.cauchySeq_of_forall_restrict`: local Cauchy sequences in measure are Cauchy in
  `L0 E κ`.
* `MeasureTheory.exists_tendstoInMeasure_restrict_of_cauchy`: completeness of local
  convergence in measure for functions with values in a complete pseudometric space.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ κ : Measure α} {l : Filter ι} [EDist E]
  {f : ι → α → E} {g : α → E}

/-- On a σ-finite measure space, local convergence in `μ`-measure implies convergence in measure
for every finite measure `κ ≪ μ`. -/
theorem tendstoInMeasure_of_forall_restrict [IsFiniteMeasure κ] [SigmaFinite μ] (hκμ : κ ≪ μ)
    (h : ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) f l g) :
    TendstoInMeasure κ f l g :=
  fun ε hε ↦ hκμ.tendsto_measure_zero_of_forall_restrict fun A hA hμA ↦ h A hA hμA ε hε

/-- On a σ-finite measure space, convergence in measure for a finite measure `κ` equivalent to
`μ` is local convergence in `μ`-measure: convergence in measure on every measurable set of
finite `μ`-measure. -/
theorem tendstoInMeasure_iff_forall_restrict [IsFiniteMeasure κ] [SigmaFinite μ] (hμκ : μ ≪ κ)
    (hκμ : κ ≪ μ) :
    TendstoInMeasure κ f l g ↔
      ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) f l g := by
  refine ⟨fun h A _ hμA ↦ ?_, tendstoInMeasure_of_forall_restrict hκμ⟩
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA.ne
  exact TendstoInMeasure.mono_ac h
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hμκ)

end MeasureTheory

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} [PseudoEMetricSpace E]
  {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {f : ι → α → E} {g : α → E}

/-- A sequence of a.e. strongly measurable functions converging almost everywhere converges in
measure on every set of finite measure. No σ-finiteness is needed. -/
theorem tendstoInMeasure_restrict_of_tendsto_ae {u : ℕ → α → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hug : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x))) {A : Set α} (hA : μ A < ∞) :
    TendstoInMeasure (μ.restrict A) u atTop g :=
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  tendstoInMeasure_of_tendsto_ae (fun n ↦ (hu n).restrict) (ae_restrict_of_ae hug)

/-- On a σ-finite measure space, a family converging locally in measure along a nontrivial
countably generated filter converges almost everywhere along some sequence tending to that
filter. -/
theorem exists_seq_tendsto_ae_of_forall_restrict [SigmaFinite μ]
    (h : ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) f l g) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (ns n) x) atTop (𝓝 (g x)) := by
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_forall_restrict (toFinite_absolutelyContinuous μ) h).exists_seq_tendsto_ae'
  exact ⟨ns, hns, by rwa [ae_toFinite] at hae⟩

end MeasureTheory

namespace TauCeti.L0

open MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ κ : Measure α} {l : Filter ι}
  [PseudoMetricSpace E] [IsFiniteMeasure κ] [SigmaFinite μ]

/-- For a finite measure `κ` equivalent to a σ-finite measure `μ`, convergence for the bounded
integral pseudometric of `L0 E κ` is local convergence in `μ`-measure. -/
theorem tendsto_iff_forall_tendstoInMeasure_restrict (hμκ : μ ≪ κ) (hκμ : κ ≪ μ)
    {f : ι → L0 E κ} {g : L0 E κ} :
    Tendsto f l (𝓝 g) ↔ ∀ A, MeasurableSet A → μ A < ∞ →
      TendstoInMeasure (μ.restrict A) (fun i ↦ (f i : α → E)) l g := by
  rw [tendsto_iff_tendstoInMeasure, tendstoInMeasure_iff_forall_restrict hμκ hκμ]

/-- For a finite measure `κ ≪ μ`, with `μ` σ-finite, a family of random variables in `L0 E κ`
is Cauchy as soon as its representatives are Cauchy in measure on every measurable set of
finite `μ`-measure. -/
theorem cauchySeq_of_forall_restrict [Nonempty ι] [SemilatticeSup ι] (hκμ : κ ≪ μ)
    {f : ι → L0 E κ}
    (h : ∀ A, MeasurableSet A → μ A < ∞ → ∀ ε, 0 < ε →
      Tendsto (fun n : ι × ι ↦ μ.restrict A {x | ε ≤ dist (f n.1 x) (f n.2 x)}) atTop (𝓝 0)) :
    CauchySeq f :=
  cauchySeq_iff_tendsto_measure.2 fun ε hε ↦
    hκμ.tendsto_measure_zero_of_forall_restrict fun A hA hμA ↦ h A hA hμA ε hε

end TauCeti.L0

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [PseudoMetricSpace E]
  [CompleteSpace E] [SigmaFinite μ]

/-- Completeness of local convergence in measure: on a σ-finite measure space, a sequence of
a.e. strongly measurable functions with values in a complete pseudometric space that is Cauchy
in measure on every measurable set of finite measure converges in measure on every such set to
a single strongly measurable function. -/
theorem exists_tendstoInMeasure_restrict_of_cauchy {u : ℕ → α → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (h : ∀ A, MeasurableSet A → μ A < ∞ → ∀ ε, 0 < ε →
      Tendsto (fun n : ℕ × ℕ ↦ μ.restrict A {x | ε ≤ dist (u n.1 x) (u n.2 x)}) atTop (𝓝 0)) :
    ∃ g : α → E, StronglyMeasurable g ∧
      ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) u atTop g := by
  -- Work in the complete pseudometric space `L0 E μ.toFinite`, whose pseudometric induces
  -- local convergence in `μ`-measure.
  have hκμ : μ.toFinite ≪ μ := toFinite_absolutelyContinuous μ
  have hμκ : μ ≪ μ.toFinite := absolutelyContinuous_toFinite μ
  let F : ℕ → TauCeti.L0 E μ.toFinite := fun n ↦ TauCeti.L0.ofFun (u n) ((hu n).mono_ac hκμ)
  -- The representatives of `F n` agree with `u n` almost everywhere for `μ`.
  have hF : ∀ n, (F n : α → E) =ᵐ[μ] u n := fun n ↦
    hμκ.ae_le (TauCeti.L0.coeFn_ofFun (u n) ((hu n).mono_ac hκμ))
  have hcauchy : CauchySeq F := by
    refine TauCeti.L0.cauchySeq_of_forall_restrict hκμ fun A hA hμA ε hε ↦ ?_
    refine (h A hA hμA ε hε).congr fun n ↦ measure_congr ?_
    filter_upwards [ae_restrict_of_ae (hF n.1), ae_restrict_of_ae (hF n.2)] with x h₁ h₂
    simp only [h₁, h₂]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨G, G.stronglyMeasurable, fun A hA hμA ↦ ?_⟩
  exact ((TauCeti.L0.tendsto_iff_forall_tendstoInMeasure_restrict hμκ hκμ).1 hG A hA
    hμA).congr_left fun n ↦ ae_restrict_of_ae (hF n)

end MeasureTheory
