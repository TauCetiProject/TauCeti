/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Topology.Instances.EReal

/-!
# Logarithmic potentials, principle of descent, and equilibrium measures

For a probability measure `μ` on a pseudo-extended metric space, the extended-real logarithmic
potential is `U^μ(x) = ∫ log (1 / d(x, y)) dμ(y)`, with the kernel equal to `+∞` at distance zero.
Matching `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, the potential is defined as the
infimum over real levels `a` of the lower-truncated integrals
`↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺) + a`.
Note the sign convention: on `ℂ`, when `log ‖x - ·‖` is integrable and `μ {x} = 0`,
`μ.logPotential x` equals `-(μ : Measure ℂ).logarithmicPotential x`.
When the kernel is almost surely bounded below (for instance when `μ` is carried by a bounded set),
this reduces to a single shifted lower integral, and when `log d(x, ·)` is integrable with
`dist x y ≠ 0` for `μ`-almost every `y`, it equals `-∫ log d(x, y) dμ(y)`.

On a second-countable pseudometric space with its Borel σ-algebra, both the logarithmic potential
`(μ, x) ↦ U^μ(x)` and the logarithmic energy `μ ↦ I(μ)` are lower semicontinuous for weak
convergence of probability measures carried by a common bounded set. This yields the **principle of
descent** for potentials and for energies along any weakly convergent filter, as well as lower
semicontinuity of `x ↦ U^μ(x)`.

On a second-countable metric space, Prokhorov's theorem shows that the probability measures carried
by a compact set `K` form a compact set in the weak topology. Combining this with lower
semicontinuity of the logarithmic energy yields the existence of an **equilibrium measure**
(`IsEquilibriumMeasure K μ`) — a probability measure carried by `K` that minimizes
`logarithmicEnergy`, so that `exp (-I(μ)) = TauCeti.logarithmicCapacity K` — for every nonempty
compact set `K`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logPotential μ x`: the extended-real logarithmic potential
  `∫ log (1 / d(x, y)) dμ(y)` of a probability measure `μ` at `x`.
* `MeasureTheory.ProbabilityMeasure.IsEquilibriumMeasure K μ`: predicate that `μ` is carried by `K`
  and minimizes `logarithmicEnergy` among probability measures carried by `K`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logPotential_def`: defining equation of the potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_lintegral_sub_add`: shifted lower integral
  representation under an almost sure lower bound.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_lintegral_logPotential_sub_add`: energy as
  the shifted lower integral of the potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_integral`: Bochner integral formula when
  `log d(x, ·)` is integrable and `dist x y ≠ 0` for `μ`-almost every `y`.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_neg_measure_logarithmicPotential`: sign
  relation with `MeasureTheory.Measure.logarithmicPotential` on `ℂ`.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logPotential` and
  `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_logPotential`: joint and spatial lower
  semicontinuity of the logarithmic potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_le_liminf`: principle of descent for logarithmic
  potentials.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logarithmicEnergy` and
  `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_le_liminf`: lower semicontinuity and
  principle of descent for logarithmic energies.
* `MeasureTheory.ProbabilityMeasure.exists_isEquilibriumMeasure`: every nonempty compact set carries
  an equilibrium measure.
* `IsEquilibriumMeasure.exp_neg_logarithmicEnergy_eq_logarithmicCapacity`: any equilibrium measure
  of a compact set `K` satisfies `exp (-I(μ)) = logarithmicCapacity K`.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, §4.1,
  Proposition 4.1.1, Theorem 4.1.2, and Lemma 4.1.3.
* J. B. Conway, *Functions of One Complex Variable II*, Chapter 21, Theorem 7.9.
* H. Stahl and V. Totik, *General Orthogonal Polynomials*, Appendix A.III (principle of descent).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- Continuity of the shifted nonnegative logarithmic kernel `(x, y) ↦ (-log (edist x y) - a)⁺`. -/
theorem continuous_neg_log_edist_sub_toENNReal {α : Type*} [PseudoEMetricSpace α] (a : ℝ) :
    Continuous fun p : α × α ↦ (-ENNReal.log (edist p.1 p.2) - (a : EReal)).toENNReal := by
  have h1 : Continuous fun p : α × α ↦ -ENNReal.log (edist p.1 p.2) :=
    (ENNReal.continuous_log.comp continuous_edist).neg
  have h2 : Continuous fun p : α × α ↦ -ENNReal.log (edist p.1 p.2) - (a : EReal) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact continuous_iff_continuousAt.mpr fun p ↦
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
        ((h1.prodMk continuous_const).continuousAt (x := p))
  exact EReal.continuous_toENNReal.comp h2

end TauCeti

namespace MeasureTheory.ProbabilityMeasure

section PseudoEMetric

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The extended-real logarithmic potential `∫ log (1 / d(x, y)) dμ(y)` of a probability measure
`μ` at `x`, with the kernel equal to `+∞` at distance zero. Defined via the infimum over real
lower-truncation levels `a` of `↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺ dμ(y)) + a`, matching
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. On `ℂ`, this is the negative of
`MeasureTheory.Measure.logarithmicPotential` when the latter is integrable and `μ {x} = 0`. -/
def logPotential (μ : ProbabilityMeasure α) (x : α) : EReal :=
  ⨅ a : ℝ, ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
    ℝ≥0∞) : EReal) + a

/-- Defining formula for `MeasureTheory.ProbabilityMeasure.logPotential`. -/
theorem logPotential_def (μ : ProbabilityMeasure α) (x : α) :
    μ.logPotential x =
      ⨅ a : ℝ, ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
        ℝ≥0∞) : EReal) + a := by
  rw [logPotential]

/-- When the kernel `-log (edist x y)` is almost surely at least `a`, the logarithmic potential
is the lower integral of the part above `a`, plus `a`. -/
theorem logPotential_eq_lintegral_sub_add (μ : ProbabilityMeasure α) (x : α) {a : ℝ}
    (ha : ∀ᵐ y ∂(μ : Measure α), (a : EReal) ≤ -ENNReal.log (edist x y)) :
    μ.logPotential x =
      ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
        ℝ≥0∞) : EReal) + a :=
  iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le ha

/-- An almost sure lower bound of the kernel bounds the logarithmic potential from below. -/
theorem le_logPotential_of_ae_le (μ : ProbabilityMeasure α) (x : α) {c : EReal}
    (hc : ∀ᵐ y ∂(μ : Measure α), c ≤ -ENNReal.log (edist x y)) :
    c ≤ μ.logPotential x :=
  le_iInf_coe_lintegral_toENNReal_sub_add_of_ae_le hc

/-- At an atom of `μ`, the logarithmic potential is `+∞`. -/
theorem logPotential_eq_top_of_atom [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) {x : α} (hx : (μ : Measure α) {x} ≠ 0) :
    μ.logPotential x = ⊤ :=
  iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_singleton hx (by simp)

omit [PseudoEMetricSpace α] in
/-- The underlying measure of `diracProba x` is `Measure.dirac x`. -/
private theorem diracProba_toMeasure (x : α) : (diracProba x : Measure α) = Measure.dirac x := rfl

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- When `y ↦ log (dist x y)` is integrable for `μ` and `dist x y ≠ 0` almost surely, the
logarithmic potential is `∫ -log (dist x y) dμ(y)`. -/
theorem logPotential_eq_integral (μ : ProbabilityMeasure X) (x : X)
    (hint : Integrable (fun y ↦ Real.log (dist x y)) (μ : Measure X))
    (hne : ∀ᵐ y ∂(μ : Measure X), dist x y ≠ 0) :
    μ.logPotential x = ((∫ y, -Real.log (dist x y) ∂(μ : Measure X) : ℝ) : EReal) := by
  rw [logPotential_def]
  refine iInf_coe_lintegral_toENNReal_sub_add_eq_integral hint.neg (hne.mono fun y hy ↦ ?_)
  rw [edist_dist, ENNReal.log_ofReal_of_pos (lt_of_le_of_ne dist_nonneg hy.symm), EReal.coe_neg]

/-- On `ℂ`, when `y ↦ log ‖x - y‖` is integrable and `μ` has no atom at `x`, `μ.logPotential x`
equals `-(μ : Measure ℂ).logarithmicPotential x`. -/
theorem logPotential_eq_neg_measure_logarithmicPotential (μ : ProbabilityMeasure ℂ) (x : ℂ)
    (hint : Integrable (fun y ↦ Real.log ‖x - y‖) (μ : Measure ℂ))
    (hx : (μ : Measure ℂ) {x} = 0) :
    μ.logPotential x = ((-(μ : Measure ℂ).logarithmicPotential x : ℝ) : EReal) := by
  have hne : ∀ᵐ y ∂(μ : Measure ℂ), dist x y ≠ 0 := by
    have hne' : ∀ᵐ y ∂(μ : Measure ℂ), y ≠ x := ae_iff.mpr (by simpa using hx)
    filter_upwards [hne'] with y hy
    exact dist_ne_zero.mpr (Ne.symm hy)
  have hint' : Integrable (fun y ↦ Real.log (dist x y)) (μ : Measure ℂ) := by
    simpa only [Complex.dist_eq] using hint
  rw [μ.logPotential_eq_integral x hint' hne, Measure.logarithmicPotential_def, integral_neg]
  simp only [Complex.dist_eq]

/-- When `μ` is carried by a bounded set `K` and `a ≤ -log (edist x y)` on `K × K`, the
logarithmic energy is the shifted lower integral of `μ.logPotential`. -/
theorem logarithmicEnergy_eq_lintegral_logPotential_sub_add [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {K : Set X}
    (hK : (μ : Measure X) Kᶜ = 0) {a : ℝ}
    (ha : ∀ x ∈ K, ∀ y ∈ K, (a : EReal) ≤ -ENNReal.log (edist x y)) :
    μ.logarithmicEnergy =
      ((∫⁻ x, (μ.logPotential x - a).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) + a := by
  have h1 : ∀ᵐ x ∂(μ : Measure X), x ∈ K := ae_iff.mpr hK
  have ha_prod : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ -ENNReal.log (edist z.1 z.2) := by
    rw [toMeasure_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with z h1' h2'
    exact ha z.1 h1' z.2 h2'
  rw [μ.logarithmicEnergy_eq_lintegral_sub_add ha_prod, toMeasure_prod,
    MeasureTheory.lintegral_prod _
      (TauCeti.continuous_neg_log_edist_sub_toENNReal (α := X) a).measurable.aemeasurable]
  congr 2
  refine lintegral_congr_ae (h1.mono fun x hx ↦ ?_)
  have hax : ∀ᵐ y ∂(μ : Measure X), (a : EReal) ≤ -ENNReal.log (edist x y) :=
    h1.mono fun y hy ↦ ha x hx y hy
  dsimp only
  rw [μ.logPotential_eq_lintegral_sub_add x hax, EReal.add_sub_cancel_right,
    EReal.toENNReal_coe]

end PseudoMetric

section Descent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Lower semicontinuity of the shifted logarithmic-kernel integral composed with a continuous
family of product probability measures. -/
private theorem lowerSemicontinuous_coe_lintegral_neg_log_edist_sub_add
    {β : Type*} [TopologicalSpace β] (a : ℝ) {Φ : β → ProbabilityMeasure (X × X)}
    (hΦ : Continuous Φ) :
    LowerSemicontinuous fun p : β ↦
      ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
        ∂(Φ p : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
  have hlin := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
    (TauCeti.continuous_neg_log_edist_sub_toENNReal (α := X) a).lowerSemicontinuous).comp hΦ
  exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
    EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const

/-- If `f` agrees with a lower semicontinuous function `g` on `S ∩ U` where `U ∈ 𝓝 x`, then `f`
is lower semicontinuous on `S` at `x`. -/
private theorem lowerSemicontinuousWithinAt_of_eventuallyEq {β : Type*} [TopologicalSpace β]
    {f g : β → EReal} {S : Set β} {x : β} (hx : x ∈ S) (hg : LowerSemicontinuous g)
    (heq : ∀ᶠ p in 𝓝[S] x, f p = g p) :
    LowerSemicontinuousWithinAt f S x := by
  intro y hy
  have hy' : y < g x := by rwa [← heq.self_of_nhdsWithin hx]
  filter_upwards [nhdsWithin_le_nhds (hg x y hy'), heq] with p hp hpeq
  rwa [hpeq]

omit [SecondCountableTopology X] in
/-- Weak convergence of probability measures eventually carried by `K` yields convergence within
the closed set of probability measures carried by `closure K`. -/
private theorem tendsto_nhdsWithin_closure_of_eventually_compl_eq_zero {γ : Type*} {L : Filter γ}
    [L.NeBot] {K : Set X} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    (μ : Measure X) (closure K)ᶜ = 0 ∧
      Tendsto μs L (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) (closure K)ᶜ = 0}] μ) := by
  have hμs_cl : ∀ᶠ i in L, (μs i : Measure X) (closure K)ᶜ = 0 :=
    hμs.mono fun i hi ↦ measure_mono_null (compl_subset_compl.mpr subset_closure) hi
  exact ⟨measure_compl_eq_zero_of_tendsto isClosed_closure hμs_cl hlim,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hμs_cl⟩

/-- **Lower semicontinuity of the logarithmic potential** jointly in `(μ, x)` over probability
measures carried by a bounded set `K`. -/
theorem lowerSemicontinuousOn_logPotential {K : Set X} (hK : Bornology.IsBounded K) :
    LowerSemicontinuousOn
      (fun p : ProbabilityMeasure X × X ↦ p.1.logPotential p.2)
      ({μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} ×ˢ univ) := by
  intro ⟨μ₀, x₀⟩ h₀
  set B := K ∪ Metric.ball x₀ 1
  have hB : Bornology.IsBounded B := hK.union (Metric.isBounded_ball (x := x₀) (r := 1))
  set a : ℝ := -Metric.diam B
  let Φ : ProbabilityMeasure X × X → ProbabilityMeasure (X × X) :=
    fun p ↦ (diracProba p.2).prod p.1
  have hΦ : Continuous Φ :=
    ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_snd).prodMk continuous_fst)
  refine lowerSemicontinuousWithinAt_of_eventuallyEq h₀
    (lowerSemicontinuous_coe_lintegral_neg_log_edist_sub_add a hΦ) ?_
  have hball : ∀ᶠ p : ProbabilityMeasure X × X in 𝓝 (μ₀, x₀), p.2 ∈ Metric.ball x₀ 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ⟨μ, x⟩ hx hpS
  have hae : ∀ᵐ w ∂(μ : Measure X), (a : EReal) ≤ -ENNReal.log (edist x w) :=
    (ae_iff.mpr hpS.1).mono fun w hw ↦ TauCeti.neg_diam_le_neg_log_edist hB (Or.inr hx) (Or.inl hw)
  rw [μ.logPotential_eq_lintegral_sub_add x hae]
  congr 2
  have hm := (TauCeti.continuous_neg_log_edist_sub_toENNReal (α := X) a).measurable
  rw [ProbabilityMeasure.toMeasure_prod, diracProba_toMeasure,
    MeasureTheory.lintegral_prod _ hm.aemeasurable,
    MeasureTheory.lintegral_dirac' _ hm.lintegral_prod_right']

/-- For a probability measure carried by a bounded set `K`, its logarithmic potential
`x ↦ U^μ(x)` is lower semicontinuous on the whole space. -/
theorem lowerSemicontinuous_logPotential {K : Set X} (hK : Bornology.IsBounded K)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X) Kᶜ = 0) :
    LowerSemicontinuous μ.logPotential := by
  intro x y hy
  have h := (lowerSemicontinuousOn_logPotential hK) (μ, x) ⟨hμ, mem_univ x⟩ y hy
  have hmap : Tendsto (fun z : X ↦ (μ, z)) (𝓝 x)
      (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0} ×ˢ univ] (μ, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_const.prodMk continuous_id).continuousAt (.of_forall fun z ↦ ⟨hμ, mem_univ z⟩)
  exact hmap.eventually h

/-- **Principle of descent for logarithmic potentials**: if probability measures `μᵢ` eventually
carried by a bounded set `K` converge weakly to `μ` and `xᵢ → x`, then
`U^μ(x) ≤ liminf U^{μᵢ}(xᵢ)`. -/
theorem logPotential_le_liminf {γ : Type*} {L : Filter γ} {K : Set X}
    (hK : Bornology.IsBounded K) {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ))
    {xs : γ → X} {x : X} (hx : Tendsto xs L (𝓝 x)) :
    μ.logPotential x ≤ liminf (fun i ↦ (μs i).logPotential (xs i)) L := by
  rcases L.eq_or_neBot with rfl | hne
  · simp
  obtain ⟨hμ_cl, hμ_tend⟩ := tendsto_nhdsWithin_closure_of_eventually_compl_eq_zero hμs hlim
  have hlsc := (lowerSemicontinuousOn_logPotential hK.closure).le_liminf (μ, x) ⟨hμ_cl, mem_univ x⟩
  have htend : Tendsto (fun i ↦ (μs i, xs i)) L
      (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) (closure K)ᶜ = 0} ×ˢ univ] (μ, x)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact hμ_tend.prodMk hx
  exact hlsc.trans (by simpa [Function.comp_def] using htend.liminf_le_liminf_comp)

/-- **Lower semicontinuity of the logarithmic energy** on probability measures carried by a
bounded set `K`. -/
theorem lowerSemicontinuousOn_logarithmicEnergy {K : Set X} (hK : Bornology.IsBounded K) :
    LowerSemicontinuousOn (fun μ : ProbabilityMeasure X ↦ μ.logarithmicEnergy)
      {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  set a : ℝ := -Metric.diam K
  have hprod : Continuous fun μ : ProbabilityMeasure X ↦ μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  intro μ hμ
  refine lowerSemicontinuousWithinAt_of_eventuallyEq hμ
    (lowerSemicontinuous_coe_lintegral_neg_log_edist_sub_add a hprod) ?_
  filter_upwards [self_mem_nhdsWithin] with ν hνK
  refine ν.logarithmicEnergy_eq_lintegral_sub_add ?_
  have h1 : ∀ᵐ x ∂(ν : Measure X), x ∈ K := ae_iff.mpr hνK
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2
  exact TauCeti.neg_diam_le_neg_log_edist hK hp1 hp2

/-- **Principle of descent for the logarithmic energy**: if probability measures `μᵢ` eventually
carried by a bounded set `K` converge weakly to `μ`, then `I(μ) ≤ liminf I(μᵢ)`. -/
theorem logarithmicEnergy_le_liminf {γ : Type*} {L : Filter γ} {K : Set X}
    (hK : Bornology.IsBounded K) {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    μ.logarithmicEnergy ≤ liminf (fun i ↦ (μs i).logarithmicEnergy) L := by
  rcases L.eq_or_neBot with rfl | hne
  · simp
  obtain ⟨hμ_cl, htend⟩ := tendsto_nhdsWithin_closure_of_eventually_compl_eq_zero hμs hlim
  have hlsc := (lowerSemicontinuousOn_logarithmicEnergy hK.closure).le_liminf μ hμ_cl
  exact hlsc.trans (by simpa [Function.comp_def] using htend.liminf_le_liminf_comp)

end Descent

section Equilibrium

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- A probability measure `μ` is an **equilibrium measure** for a set `K` if it is carried by `K`
and minimizes `logarithmicEnergy` among all probability measures carried by `K`. -/
def IsEquilibriumMeasure (K : Set α) (μ : ProbabilityMeasure α) : Prop :=
  (μ : Measure α) Kᶜ = 0 ∧
    IsMinOn (fun ν : ProbabilityMeasure α ↦ ν.logarithmicEnergy)
      {ν : ProbabilityMeasure α | (ν : Measure α) Kᶜ = 0} μ

/-- Characterization of `IsEquilibriumMeasure`. -/
theorem isEquilibriumMeasure_iff {K : Set α} {μ : ProbabilityMeasure α} :
    IsEquilibriumMeasure K μ ↔
      (μ : Measure α) Kᶜ = 0 ∧
        ∀ ν : ProbabilityMeasure α, (ν : Measure α) Kᶜ = 0 →
          μ.logarithmicEnergy ≤ ν.logarithmicEnergy :=
  Iff.rfl

/-- An equilibrium measure of a compact set `K` satisfies `exp (-I(μ)) = logarithmicCapacity K`. -/
theorem IsEquilibriumMeasure.exp_neg_logarithmicEnergy_eq_logarithmicCapacity {K : Set α}
    {μ : ProbabilityMeasure α} (hK : IsCompact K) (hμ : IsEquilibriumMeasure K μ) :
    EReal.exp (-μ.logarithmicEnergy) = TauCeti.logarithmicCapacity K := by
  refine le_antisymm ?_ ?_
  · exact TauCeti.exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl hK hμ.1
  · rw [TauCeti.logarithmicCapacity_le_iff]
    intro ν L hLK _ hνL
    have hνK : (ν : Measure α) Kᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hLK) hνL
    exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hμ.2 hνK))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Existence of an equilibrium measure**: every nonempty compact set `K` carries an equilibrium
measure minimizing `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
theorem exists_isEquilibriumMeasure {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, IsEquilibriumMeasure K μ := by
  let S : Set (ProbabilityMeasure X) := {ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨diracProba x₀, ?_⟩
    dsimp only [S, mem_ofPred_eq]
    rw [diracProba_toMeasure_apply' x₀ hK.measurableSet.compl]
    simp [hx₀]
  have hS_compact : IsCompact S := by
    have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (E := X) (u := fun _ : ℕ ↦ 0) (K := fun _ : ℕ ↦ K) tendsto_const_nhds
      (fun _ ↦ hK) (Or.inr monotone_const)
    convert hcomp using 1
    ext μ
    simp only [S, mem_ofPred_eq, nonpos_iff_eq_zero, forall_const]
    rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (lowerSemicontinuousOn_logarithmicEnergy hK.isBounded).exists_isMinOn hS_ne hS_compact

end Equilibrium

end MeasureTheory.ProbabilityMeasure

namespace TauCeti

open MeasureTheory Set

/-- Every nonempty compact set `K` in a second-countable metric space carries a probability measure
`μ` with `exp (-I(μ)) = TauCeti.logarithmicCapacity K`, i.e. an equilibrium measure attaining the
capacity. -/
theorem exists_exp_neg_logarithmicEnergy_eq_logarithmicCapacity
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) Kᶜ = 0 ∧
      EReal.exp (-μ.logarithmicEnergy) = logarithmicCapacity K := by
  obtain ⟨μ, hμ⟩ := ProbabilityMeasure.exists_isEquilibriumMeasure hK hne
  exact ⟨μ, hμ.1, hμ.exp_neg_logarithmicEnergy_eq_logarithmicCapacity hK⟩

end TauCeti
