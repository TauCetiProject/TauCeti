/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
import TauCeti.MeasureTheory.Integral.EReal.Truncation
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Kernel
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Extended-real logarithmic potentials and the principle of descent

For a probability measure `μ` on a pseudo-extended metric space, the extended-real logarithmic
potential is `U^μ(x) = ∫ log (1 / d(x, y)) dμ(y)`, with the kernel equal to `+∞` at distance zero.
Matching `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, the potential is defined as the
infimum over real levels `a` of the lower-truncated integrals
`↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺) + a`.
When the kernel is almost surely bounded below (for instance on a pseudometric space when `μ` is
carried by a bounded set, or more generally when `edist x ·` is `μ`-almost everywhere bounded by a
finite constant), this reduces to a single shifted lower integral, and when `log d(x, ·)` is
integrable with `dist x y ≠ 0` for `μ`-almost every `y`, it equals `-∫ log d(x, y) dμ(y)`.

On a second-countable pseudometric space with an open-measurable σ-algebra, both the logarithmic
potential `(μ, x) ↦ U^μ(x)` and the logarithmic energy `μ ↦ I(μ)` are lower semicontinuous for weak
convergence of probability measures carried by a common bounded set. This yields the **principle of
descent** for potentials and for energies along any weakly convergent filter, as well as lower
semicontinuity of `x ↦ U^μ(x)`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logPotential μ x`: the extended-real logarithmic potential
  `∫ log (1 / d(x, y)) dμ(y)` of a probability measure `μ` at `x`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logPotential_def`: defining equation of the potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_lintegral_sub_add`: shifted lower integral
  representation under an almost sure lower bound.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_lintegral_logPotential_sub_add`: energy as
  the shifted lower integral of the potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_eq_integral`: Bochner integral formula when
  `log d(x, ·)` is integrable and `dist x y ≠ 0` for `μ`-almost every `y`.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logPotential` and
  `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_logPotential`: joint and spatial lower
  semicontinuity of the logarithmic potential.
* `MeasureTheory.ProbabilityMeasure.logPotential_le_liminf`: principle of descent for logarithmic
  potentials.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logarithmicEnergy` and
  `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_le_liminf`: lower semicontinuity and
  principle of descent for logarithmic energies.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, §4.1,
  Proposition 4.1.1 and Theorem 4.1.2.
* H. Stahl and V. Totik, *General Orthogonal Polynomials*, Appendix A.III (principle of descent).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.ProbabilityMeasure

section PseudoEMetric

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The extended-real logarithmic potential `∫ log (1 / d(x, y)) dμ(y)` of a probability measure
`μ` at `x`, with the kernel equal to `+∞` at distance zero. Defined via the infimum over real
lower-truncation levels `a` of `↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺ dμ(y)) + a`, matching
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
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
  iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_atom hx (by simp)

/-- When the kernel `-log (edist x y)` is `(μ.prod μ)`-almost surely bounded below by `a`, the
logarithmic energy is the shifted lower integral of `μ.logPotential`. -/
theorem logarithmicEnergy_eq_lintegral_logPotential_sub_add [OpensMeasurableSpace α]
    [SecondCountableTopology α] (μ : ProbabilityMeasure α) {a : ℝ}
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ -ENNReal.log (edist z.1 z.2)) :
    μ.logarithmicEnergy =
      ((∫⁻ x, (μ.logPotential x - a).toENNReal ∂(μ : Measure α) : ℝ≥0∞) : EReal) + a := by
  have ha_ae : ∀ᵐ x ∂(μ : Measure α), ∀ᵐ y ∂(μ : Measure α),
      (a : EReal) ≤ -ENNReal.log (edist x y) :=
    Measure.ae_ae_of_ae_prod (toMeasure_prod μ μ ▸ ha)
  rw [μ.logarithmicEnergy_eq_lintegral_sub_add ha, toMeasure_prod,
    MeasureTheory.lintegral_prod _
      (TauCeti.continuous_neg_log_edist_sub_toENNReal (α := α) a).measurable.aemeasurable]
  congr 2
  refine lintegral_congr_ae (ha_ae.mono fun x hax ↦ ?_)
  dsimp only
  rw [μ.logPotential_eq_lintegral_sub_add x hax, EReal.add_sub_cancel_right,
    EReal.toENNReal_coe]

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

end PseudoMetric

section Descent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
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

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- On a unit ball around `x₀`, the logarithmic potential of a probability measure carried by a
bounded set `K` equals the single shifted lower integral at level `-diam (K ∪ ball x₀ 1)`. -/
private theorem logPotential_eq_lintegral_sub_add_of_mem_ball {K : Set X}
    (hK : Bornology.IsBounded K) {x₀ x : X} (hx : x ∈ Metric.ball x₀ 1)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X) Kᶜ = 0) :
    μ.logPotential x =
      ((∫⁻ w, (-ENNReal.log (edist x w) -
          ((-Metric.diam (K ∪ Metric.ball x₀ 1) : ℝ) : EReal)).toENNReal
        ∂(μ : Measure X) : ℝ≥0∞) : EReal) +
        ((-Metric.diam (K ∪ Metric.ball x₀ 1) : ℝ) : EReal) := by
  have hB : Bornology.IsBounded (K ∪ Metric.ball x₀ 1) :=
    hK.union (Metric.isBounded_ball (x := x₀) (r := 1))
  have hae : ∀ᵐ w ∂(μ : Measure X),
      ((-Metric.diam (K ∪ Metric.ball x₀ 1) : ℝ) : EReal) ≤ -ENNReal.log (edist x w) :=
    (ae_iff.mpr hμ).mono fun w hw ↦ hB.neg_diam_le_neg_log_edist (Or.inr hx) (Or.inl hw)
  exact μ.logPotential_eq_lintegral_sub_add x hae

/-- **Lower semicontinuity of the logarithmic potential** jointly in `(μ, x)` over probability
measures carried by a bounded set `K`. -/
theorem lowerSemicontinuousOn_logPotential {K : Set X} (hK : Bornology.IsBounded K) :
    LowerSemicontinuousOn
      (fun p : ProbabilityMeasure X × X ↦ p.1.logPotential p.2)
      ({μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} ×ˢ univ) := by
  intro ⟨μ₀, x₀⟩ h₀
  set a : ℝ := -Metric.diam (K ∪ Metric.ball x₀ 1)
  let Φ : ProbabilityMeasure X × X → ProbabilityMeasure (X × X) :=
    fun p ↦ (diracProba p.2).prod p.1
  have hΦ : Continuous Φ :=
    ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_snd).prodMk continuous_fst)
  refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq
    ((lowerSemicontinuous_coe_lintegral_neg_log_edist_sub_add a hΦ).lowerSemicontinuousOn
      _ (μ₀, x₀) h₀) h₀ ?_
  have hball : ∀ᶠ p : ProbabilityMeasure X × X in 𝓝 (μ₀, x₀), p.2 ∈ Metric.ball x₀ 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with ⟨μ, x⟩ hx hpS
  rw [logPotential_eq_lintegral_sub_add_of_mem_ball hK hx hpS.1]
  symm
  congr 2
  have hm := (TauCeti.continuous_neg_log_edist_sub_toENNReal (α := X) a).measurable
  rw [ProbabilityMeasure.toMeasure_prod, diracProba_toMeasure,
    MeasureTheory.lintegral_prod _ hm.aemeasurable,
    MeasureTheory.lintegral_dirac' _ hm.lintegral_prod_right']

omit [SecondCountableTopology X] in
/-- For a probability measure carried by a bounded set `K`, its logarithmic potential
`x ↦ U^μ(x)` is lower semicontinuous on the whole space. -/
theorem lowerSemicontinuous_logPotential {K : Set X} (hK : Bornology.IsBounded K)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X) Kᶜ = 0) :
    LowerSemicontinuous μ.logPotential := by
  intro x₀
  set a : ℝ := -Metric.diam (K ∪ Metric.ball x₀ 1)
  have hcont := TauCeti.continuous_neg_log_edist_sub_toENNReal (α := X) a
  have hlin : LowerSemicontinuousAt
      (fun x : X ↦ ∫⁻ w, (-ENNReal.log (edist x w) - (a : EReal)).toENNReal ∂(μ : Measure X))
      x₀ :=
    TauCeti.lowerSemicontinuousAt_lintegral
      (fun x ↦ (hcont.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
      (Filter.Eventually.of_forall fun w ↦
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt.lowerSemicontinuousAt)
  have hlsc : LowerSemicontinuousAt
      (fun x : X ↦ ((∫⁻ w, (-ENNReal.log (edist x w) - (a : EReal)).toENNReal
        ∂(μ : Measure X) : ℝ≥0∞) : EReal) + (a : EReal)) x₀ :=
    ((EReal.continuous_add_coe a).comp
      continuous_coe_ennreal_ereal).continuousAt.comp_lowerSemicontinuousAt hlin fun _ _ h ↦
        add_le_add_left (EReal.coe_ennreal_strictMono.monotone h) (a : EReal)
  refine lowerSemicontinuousWithinAt_univ_iff.mp <|
    (lowerSemicontinuousWithinAt_univ_iff.mpr hlsc).congr_of_eventuallyEq (mem_univ x₀) ?_
  rw [nhdsWithin_univ]
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with x hx
  exact (logPotential_eq_lintegral_sub_add_of_mem_ball hK hx hμ).symm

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
  refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq
    ((lowerSemicontinuous_coe_lintegral_neg_log_edist_sub_add a hprod).lowerSemicontinuousOn
      _ μ hμ) hμ ?_
  filter_upwards [self_mem_nhdsWithin] with ν hνK
  exact (ν.logarithmicEnergy_eq_lintegral_sub_add
    (ae_prod_neg_diam_le_neg_log_edist hK (ae_iff.mpr hνK))).symm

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

end MeasureTheory.ProbabilityMeasure
