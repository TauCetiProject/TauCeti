/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Topology.Instances.EReal

/-!
# Logarithmic potentials, principle of descent, and equilibrium measures

For a probability measure `μ` on a pseudo-extended metric space, the extended-real logarithmic
potential is `U^μ(x) = ∫ log (1 / d(x, y)) dμ(y)`, with the kernel equal to `+∞` at distance zero.
Matching `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, the potential is defined as the
infimum over real levels `a` of the lower-truncated integrals
`↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺) + a`.
When the kernel is almost surely bounded below (for instance when `μ` is carried by a bounded set),
this reduces to a single shifted lower integral, and when `log d(x, ·)` is integrable with no atom
at `x`, it equals `-∫ log d(x, y) dμ(y)`.

On a second-countable pseudometric space with its Borel σ-algebra, both the logarithmic potential
`(μ, x) ↦ U^μ(x)` and the logarithmic energy `μ ↦ I(μ)` are lower semicontinuous for weak
convergence of probability measures carried by a common bounded set. This yields the **principle of
descent** for potentials and for energies along any weakly convergent filter, as well as lower
semicontinuity of `x ↦ U^μ(x)`.

On a second-countable metric space, Prokhorov's theorem shows that the probability measures carried
by a compact set `K` form a compact set in the weak topology. Combining this with lower
semicontinuity of the logarithmic energy yields the existence of an **equilibrium measure** — a
probability measure carried by `K` that minimizes `logarithmicEnergy` and attains
`TauCeti.logarithmicCapacity K` — for every nonempty compact set `K`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.logarithmicPotential μ x`: the extended-real logarithmic
  potential `∫ log (1 / d(x, y)) dμ(y)` of a probability measure `μ` at `x`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.logarithmicPotential_def`: defining equation of the potential.
* `MeasureTheory.ProbabilityMeasure.logarithmicPotential_eq_lintegral_sub_add`: shifted lower
  integral representation under an almost sure lower bound.
* `MeasureTheory.ProbabilityMeasure.logarithmicPotential_eq_integral`: Bochner integral formula
  when `log d(x, ·)` is integrable and `μ {x} = 0`.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logarithmicPotential` and
  `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_logarithmicPotential`: joint and spatial
  lower semicontinuity of the logarithmic potential.
* `MeasureTheory.ProbabilityMeasure.logarithmicPotential_le_liminf`: principle of descent for
  logarithmic potentials.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logarithmicEnergy` and
  `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_le_liminf`: lower semicontinuity and
  principle of descent for logarithmic energies.
* `MeasureTheory.ProbabilityMeasure.exists_isMinOn_logarithmicEnergy`: every nonempty compact set
  carries an equilibrium measure minimizing `logarithmicEnergy`.
* `TauCeti.exists_exp_neg_logarithmicEnergy_eq_logarithmicCapacity`: every nonempty compact set
  carries a probability measure attaining its logarithmic capacity.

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

namespace MeasureTheory.ProbabilityMeasure

section PseudoEMetric

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The extended-real logarithmic potential `∫ log (1 / d(x, y)) dμ(y)` of a probability measure
`μ` at `x`, with the kernel equal to `+∞` at distance zero. Defined via the infimum over real
lower-truncation levels `a` of `↑(∫⁻ y, (log (1 / d(x, y)) - a)⁺ dμ(y)) + a`, matching
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
def logarithmicPotential (μ : ProbabilityMeasure α) (x : α) : EReal :=
  ⨅ a : ℝ, ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
    ℝ≥0∞) : EReal) + a

/-- Defining formula for `MeasureTheory.ProbabilityMeasure.logarithmicPotential`. -/
theorem logarithmicPotential_def (μ : ProbabilityMeasure α) (x : α) :
    μ.logarithmicPotential x =
      ⨅ a : ℝ, ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
        ℝ≥0∞) : EReal) + a := by
  rw [logarithmicPotential]

/-- When the kernel `-log (edist x y)` is almost surely at least `a`, the logarithmic potential
is the lower integral of the part above `a`, plus `a`. -/
theorem logarithmicPotential_eq_lintegral_sub_add (μ : ProbabilityMeasure α) (x : α) {a : ℝ}
    (ha : ∀ᵐ y ∂(μ : Measure α), (a : EReal) ≤ -ENNReal.log (edist x y)) :
    μ.logarithmicPotential x =
      ((∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) :
        ℝ≥0∞) : EReal) + a := by
  rw [logarithmicPotential_def]
  refine le_antisymm (iInf_le _ a) (le_iInf fun b ↦ ?_)
  rcases le_total b a with hba | hab
  · exact (coe_lintegral_toENNReal_sub_add_eq_of_ae_le hba ha).ge
  · exact monotone_coe_lintegral_toENNReal_sub_add _ _ hab

/-- An almost sure lower bound of the kernel bounds the logarithmic potential from below. -/
theorem le_logarithmicPotential_of_ae_le (μ : ProbabilityMeasure α) (x : α) {c : EReal}
    (hc : ∀ᵐ y ∂(μ : Measure α), c ≤ -ENNReal.log (edist x y)) :
    c ≤ μ.logarithmicPotential x := by
  rw [logarithmicPotential_def]
  refine le_iInf fun a ↦ ?_
  rcases le_or_gt c a with hca | hac
  · exact hca.trans (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
  · have hca : 0 ≤ c - a :=
      (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr hac.le
    have hint : (c - a).toENNReal ≤
        ∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) := by
      calc
        (c - a).toENNReal = ∫⁻ _, (c - a).toENNReal ∂(μ : Measure α) := by simp
        _ ≤ _ := lintegral_mono_ae <| hc.mono fun y hy ↦
          EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hy le_rfl)
    calc
      c = ((c - a).toENNReal : EReal) + a := by rw [EReal.coe_toENNReal hca, EReal.sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hint

/-- At an atom of `μ`, the logarithmic potential is `+∞`. -/
theorem logarithmicPotential_eq_top_of_atom [MeasurableSingletonClass α]
    (μ : ProbabilityMeasure α) {x : α} (hx : (μ : Measure α) {x} ≠ 0) :
    μ.logarithmicPotential x = ⊤ := by
  rw [logarithmicPotential_def]
  refine iInf_eq_top.mpr fun a ↦ ?_
  have hint : ∫⁻ y, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) = ∞ := by
    refine top_unique ?_
    calc
      ∞ = ∫⁻ y in {x}, (-ENNReal.log (edist x y) - a).toENNReal ∂(μ : Measure α) := by
        rw [lintegral_singleton]
        simp [hx]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hint, EReal.coe_ennreal_top, EReal.top_add_coe]

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- When `y ↦ log (dist x y)` is integrable for `μ` and `dist x y ≠ 0` almost surely, the
logarithmic potential is `∫ -log (dist x y) dμ(y)`. -/
theorem logarithmicPotential_eq_integral (μ : ProbabilityMeasure X) (x : X)
    (hint : Integrable (fun y ↦ Real.log (dist x y)) (μ : Measure X))
    (hne : ∀ᵐ y ∂(μ : Measure X), dist x y ≠ 0) :
    μ.logarithmicPotential x =
      ((∫ y, -Real.log (dist x y) ∂(μ : Measure X) : ℝ) : EReal) := by
  rw [logarithmicPotential_def]
  refine iInf_coe_lintegral_toENNReal_sub_add_eq_integral hint.neg (hne.mono fun y hy ↦ ?_)
  rw [edist_dist, ENNReal.log_ofReal_of_pos (lt_of_le_of_ne dist_nonneg hy.symm), EReal.coe_neg]

end PseudoMetric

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

/-- A bounded set admits a uniform lower bound on the logarithmic kernel over its pairs. -/
theorem exists_le_neg_log_edist_of_isBounded {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : Bornology.IsBounded K) :
    ∃ a : ℝ, ∀ x ∈ K, ∀ y ∈ K, (a : EReal) ≤ -ENNReal.log (edist x y) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨0, fun _ hx ↦ hx.elim⟩
  obtain ⟨C, hC⟩ := hK.subset_closedBall_lt 0 x₀
  let R : ℝ := max (2 * C) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨-Real.log R, fun x hx y hy ↦ ?_⟩
  have hxy : dist x y ≤ R := by
    have hx' : dist x x₀ ≤ C := hC.2 hx
    have hy' : dist y x₀ ≤ C := hC.2 hy
    calc
      dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
      _ ≤ C + C := by rw [dist_comm x₀ y]; linarith
      _ = 2 * C := by ring
      _ ≤ R := le_max_left _ _
  have hed : edist x y ≤ ENNReal.ofReal R := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hxy
  calc
    ((-Real.log R : ℝ) : EReal) = -ENNReal.log (ENNReal.ofReal R) := by
      rw [ENNReal.log_ofReal_of_pos hR, EReal.coe_neg]
    _ ≤ -ENNReal.log (edist x y) := EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hed)

/-- If a weakly convergent filter of probability measures is eventually carried by a closed set `K`,
then the limit measure is also carried by `K`. -/
theorem measure_compl_eq_zero_of_tendsto {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {γ : Type*} {L : Filter γ} [L.NeBot]
    {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {K : Set X} (hK : IsClosed K)
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    (μ : Measure X) Kᶜ = 0 := by
  have hlsc : LowerSemicontinuous (Kᶜ.indicator (1 : X → ℝ≥0∞)) :=
    hK.isOpen_compl.lowerSemicontinuous_indicator (by simp)
  have hle := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hlsc hlim
  simp only [lintegral_indicator_one hK.isOpen_compl.measurableSet] at hle
  have hli : liminf (fun i ↦ (μs i : Measure X) Kᶜ) L = 0 :=
    ((tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (hμs.mono fun _ hi ↦ hi.symm)).liminf_eq
  rw [hli, nonpos_iff_eq_zero] at hle
  exact hle

section Descent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Lower semicontinuity of the logarithmic potential** jointly in `(μ, x)` over probability
measures carried by a bounded set `K`. -/
theorem lowerSemicontinuousOn_logarithmicPotential {K : Set X} (hK : Bornology.IsBounded K) :
    LowerSemicontinuousOn
      (fun p : ProbabilityMeasure X × X ↦ p.1.logarithmicPotential p.2)
      ({μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} ×ˢ univ) := by
  intro ⟨μ₀, x₀⟩ h₀ y hy
  obtain ⟨a, ha⟩ := exists_le_neg_log_edist_of_isBounded
    (hK.union (Metric.isBounded_ball (x := x₀) (r := 1)))
  let Φ : ProbabilityMeasure X × X → ProbabilityMeasure (X × X) :=
    fun p ↦ (diracProba p.2).prod p.1
  have hΦ : Continuous Φ :=
    ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_snd).prodMk continuous_fst)
  have hlsc : LowerSemicontinuous fun p : ProbabilityMeasure X × X ↦
      ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal ∂(Φ p : Measure (X × X)) :
        ℝ≥0∞) : EReal) + (a : EReal) := by
    have hlin := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
      (continuous_neg_log_edist_sub_toENNReal (α := X) a).lowerSemicontinuous).comp hΦ
    exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
      EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const
  have heq : ∀ p : ProbabilityMeasure X × X,
      (p.1 : Measure X) Kᶜ = 0 → p.2 ∈ Metric.ball x₀ 1 →
      p.1.logarithmicPotential p.2 =
        ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
          ∂(Φ p : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
    intro ⟨μ, x⟩ hμK hx
    have hae : ∀ᵐ w ∂(μ : Measure X), (a : EReal) ≤ -ENNReal.log (edist x w) := by
      filter_upwards [ae_iff.mpr hμK] with w hw
      exact ha x (Or.inr hx) w (Or.inl hw)
    rw [μ.logarithmicPotential_eq_lintegral_sub_add x hae]
    congr 2
    rw [show (Φ (μ, x) : Measure (X × X)) = (Measure.dirac x).prod (μ : Measure X) by
      rw [ProbabilityMeasure.toMeasure_prod]; rfl]
    rw [MeasureTheory.lintegral_prod _
      (continuous_neg_log_edist_sub_toENNReal (α := X) a).measurable.aemeasurable,
      MeasureTheory.lintegral_dirac' _
        ((continuous_neg_log_edist_sub_toENNReal (α := X) a).measurable.lintegral_prod_right')]
  have hmem0 : x₀ ∈ Metric.ball x₀ 1 := Metric.mem_ball_self zero_lt_one
  have hy' : y < ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
      ∂(Φ (μ₀, x₀) : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
    simpa only [← heq (μ₀, x₀) h₀.1 hmem0] using hy
  have hnhds := hlsc (μ₀, x₀) y hy'
  have hball : ∀ᶠ p : ProbabilityMeasure X × X in 𝓝 (μ₀, x₀), p.2 ∈ Metric.ball x₀ 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0)
  filter_upwards [nhdsWithin_le_nhds (hnhds.and hball), self_mem_nhdsWithin] with p ⟨hp1, hp2⟩ hpS
  rwa [heq p hpS.1 hp2]

/-- For a probability measure carried by a bounded set `K`, its logarithmic potential
`x ↦ U^μ(x)` is lower semicontinuous on the whole space. -/
theorem lowerSemicontinuous_logarithmicPotential {K : Set X} (hK : Bornology.IsBounded K)
    {μ : ProbabilityMeasure X} (hμ : (μ : Measure X) Kᶜ = 0) :
    LowerSemicontinuous μ.logarithmicPotential := by
  intro x y hy
  have h := (lowerSemicontinuousOn_logarithmicPotential hK) (μ, x) ⟨hμ, mem_univ x⟩ y hy
  have hmap : Tendsto (fun z : X ↦ (μ, z)) (𝓝 x)
      (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0} ×ˢ univ] (μ, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_const.prodMk continuous_id).continuousAt (.of_forall fun z ↦ ⟨hμ, mem_univ z⟩)
  exact hmap.eventually h

/-- **Principle of descent for logarithmic potentials**: if probability measures `μᵢ` eventually
carried by a bounded set `K` converge weakly to `μ` and `xᵢ → x`, then
`U^μ(x) ≤ liminf U^{μᵢ}(xᵢ)`. -/
theorem logarithmicPotential_le_liminf {γ : Type*} {L : Filter γ} {K : Set X}
    (hK : Bornology.IsBounded K) {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ))
    {xs : γ → X} {x : X} (hx : Tendsto xs L (𝓝 x)) :
    μ.logarithmicPotential x ≤ liminf (fun i ↦ (μs i).logarithmicPotential (xs i)) L := by
  rcases L.eq_or_neBot with rfl | hne
  · simp
  have hμs_cl : ∀ᶠ i in L, (μs i : Measure X) (closure K)ᶜ = 0 :=
    hμs.mono fun i hi ↦ measure_mono_null (compl_subset_compl.mpr subset_closure) hi
  have hμ_cl : (μ : Measure X) (closure K)ᶜ = 0 :=
    measure_compl_eq_zero_of_tendsto isClosed_closure hμs_cl hlim
  have hlsc := (lowerSemicontinuousOn_logarithmicPotential hK.closure).le_liminf
    (μ, x) ⟨hμ_cl, mem_univ x⟩
  have htend : Tendsto (fun i ↦ (μs i, xs i)) L
      (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) (closure K)ᶜ = 0} ×ˢ univ] (μ, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim.prodMk_nhds hx)
      (hμs_cl.mono fun i hi ↦ ⟨hi, mem_univ _⟩)
  exact hlsc.trans (by simpa [Function.comp_def] using htend.liminf_le_liminf_comp)

/-- **Lower semicontinuity of the logarithmic energy** on probability measures carried by a
bounded set `K`. -/
theorem lowerSemicontinuousOn_logarithmicEnergy {K : Set X} (hK : Bornology.IsBounded K) :
    LowerSemicontinuousOn (fun μ : ProbabilityMeasure X ↦ μ.logarithmicEnergy)
      {μ : ProbabilityMeasure X | (μ : Measure X) Kᶜ = 0} := by
  obtain ⟨a, ha⟩ := exists_le_neg_log_edist_of_isBounded hK
  have hprod : Continuous fun μ : ProbabilityMeasure X ↦ μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hlsc : LowerSemicontinuous fun μ : ProbabilityMeasure X ↦
      ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
        ∂(μ.prod μ : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
    have hlin := (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure
      (continuous_neg_log_edist_sub_toENNReal (α := X) a).lowerSemicontinuous).comp hprod
    exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
      EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const
  have heq : ∀ μ : ProbabilityMeasure X, (μ : Measure X) Kᶜ = 0 →
      μ.logarithmicEnergy =
        ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
          ∂(μ.prod μ : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
    intro μ hμK
    refine μ.logarithmicEnergy_eq_lintegral_sub_add ?_
    have h1 : ∀ᵐ x ∂(μ : Measure X), x ∈ K := ae_iff.mpr hμK
    have hfst : ∀ᵐ p ∂(μ.prod μ : Measure (X × X)), p.1 ∈ K := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact Measure.quasiMeasurePreserving_fst.ae h1
    have hsnd : ∀ᵐ p ∂(μ.prod μ : Measure (X × X)), p.2 ∈ K := by
      rw [ProbabilityMeasure.toMeasure_prod]
      exact Measure.quasiMeasurePreserving_snd.ae h1
    filter_upwards [hfst, hsnd] with p hp1 hp2
    exact ha p.1 hp1 p.2 hp2
  intro μ hμ y hy
  have hy' : y < ((∫⁻ q, (-ENNReal.log (edist q.1 q.2) - (a : EReal)).toENNReal
      ∂(μ.prod μ : Measure (X × X)) : ℝ≥0∞) : EReal) + (a : EReal) := by
    simpa only [← heq μ hμ] using hy
  have hnhds := hlsc μ y hy'
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with ν hν hνS
  rwa [heq ν hνS]

/-- **Principle of descent for the logarithmic energy**: if probability measures `μᵢ` eventually
carried by a bounded set `K` converge weakly to `μ`, then `I(μ) ≤ liminf I(μᵢ)`. -/
theorem logarithmicEnergy_le_liminf {γ : Type*} {L : Filter γ} {K : Set X}
    (hK : Bornology.IsBounded K) {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ᶠ i in L, (μs i : Measure X) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    μ.logarithmicEnergy ≤ liminf (fun i ↦ (μs i).logarithmicEnergy) L := by
  rcases L.eq_or_neBot with rfl | hne
  · simp
  have hμs_cl : ∀ᶠ i in L, (μs i : Measure X) (closure K)ᶜ = 0 :=
    hμs.mono fun i hi ↦ measure_mono_null (compl_subset_compl.mpr subset_closure) hi
  have hμ_cl : (μ : Measure X) (closure K)ᶜ = 0 :=
    measure_compl_eq_zero_of_tendsto isClosed_closure hμs_cl hlim
  have hlsc := (lowerSemicontinuousOn_logarithmicEnergy hK.closure).le_liminf μ hμ_cl
  have htend : Tendsto μs L
      (𝓝[{ν : ProbabilityMeasure X | (ν : Measure X) (closure K)ᶜ = 0}] μ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hμs_cl
  exact hlsc.trans (by simpa [Function.comp_def] using htend.liminf_le_liminf_comp)

end Descent

section Equilibrium

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Existence of an equilibrium measure**: every nonempty compact set `K` carries a probability
measure minimizing `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
theorem exists_isMinOn_logarithmicEnergy {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) Kᶜ = 0 ∧
      IsMinOn (fun ν : ProbabilityMeasure X ↦ ν.logarithmicEnergy)
        {ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0} μ := by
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

/-- Every nonempty compact set `K` in a second-countable metric space carries an equilibrium
probability measure whose energy attains `TauCeti.logarithmicCapacity K`. -/
theorem exists_exp_neg_logarithmicEnergy_eq_logarithmicCapacity
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) Kᶜ = 0 ∧
      EReal.exp (-μ.logarithmicEnergy) = logarithmicCapacity K := by
  obtain ⟨μ, hμK, hmin⟩ := ProbabilityMeasure.exists_isMinOn_logarithmicEnergy hK hne
  refine ⟨μ, hμK, le_antisymm ?_ ?_⟩
  · exact exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl hK hμK
  · rw [logarithmicCapacity_le_iff]
    intro ν L hLK _ hνL
    have hνK : (ν : Measure X) Kᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hLK) hνL
    exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (hmin hνK))

end TauCeti
