/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BranchingRandomWalk.BranchingProperty
public import TauCeti.Probability.BranchingRandomWalk.Intensity
import TauCeti.Probability.BranchingRandomWalk.HarmonicWeight
import TauCeti.Probability.BranchingRandomWalk.ManyToOne
import TauCeti.Probability.Martingale.Convergence

/-!
# The additive martingale of a branching random walk

Fix a family law `L` and a real parameter `t`, and let `wₙ(x) = e^{-tx} / m(t)ⁿ` be the weight of
a particle at position `x` in generation `n`, where `m(t) = E ∑ᵢ e^{-tXᵢ}` is the Laplace transform
of the offspring intensity. The *total weight* of generation `n` is

`Zₙ = ∫ wₙ d(populationₙ) = ∑_{|u| = n} wₙ(V(u)) ∈ [0, ∞]`,

and the *additive martingale* is `Wₙ = Zₙ` read as a real number. When `t` is admissible,
`0 < m(t) < ∞`, the children of a particle carry its weight on average, so conditioning `Zₙ₊₁` on
the families at the addresses of length less than `n` (the filtration `familyFiltration`) returns
`Zₙ`: the `Wₙ` form a nonnegative martingale with mean one
(`TauCeti.BranchingRandomWalk.martingale_additiveMartingale`).

As a nonnegative martingale, `Wₙ` converges almost surely. We take as its limit the measurable
version `W∞ = (liminf Zₙ).toReal` and show that the `Wₙ` converge to `W∞` almost surely, that the
`Zₙ` converge to `W∞` in `[0, ∞]`, and that `W∞` is integrable with mean at most one. These
convergence statements hold for every `t`: when `t` is not admissible the total weights vanish
almost surely from generation one on (`m(t) = ∞` makes every weight zero, and `m(t) = 0` makes the
families almost surely empty). The mean of `W∞` may be strictly less than one; Biggins's theorem
characterises when it equals one.

## Main definitions

* `TauCeti.BranchingRandomWalk.totalWeight L t n`: the total weight `Zₙ ∈ [0, ∞]` of generation
  `n`.
* `TauCeti.BranchingRandomWalk.additiveMartingale L t n`: the real additive martingale `Wₙ`.
* `TauCeti.BranchingRandomWalk.additiveMartingaleLimit L t`: its limit `W∞ = (liminf Zₙ).toReal`.

## Main statements

* `TauCeti.BranchingRandomWalk.measurable_totalWeight_familyFiltration`: `Zₙ` only reads the
  families below generation `n`.
* `TauCeti.BranchingRandomWalk.lintegral_totalWeight`: at an admissible parameter `E[Zₙ] = 1`; in
  general `E[Zₙ] ≤ 1` (`TauCeti.BranchingRandomWalk.lintegral_totalWeight_le_one`), so that `Zₙ`
  is almost surely finite (`TauCeti.BranchingRandomWalk.ae_totalWeight_lt_top`).
* `TauCeti.BranchingRandomWalk.martingale_additiveMartingale`: at an admissible parameter, `Wₙ` is
  a martingale for `familyFiltration` under the field law.
* `TauCeti.BranchingRandomWalk.ae_tendsto_additiveMartingale`,
  `TauCeti.BranchingRandomWalk.ae_tendsto_totalWeight`: almost sure convergence of `Wₙ` and `Zₙ`
  to `W∞`.
* `TauCeti.BranchingRandomWalk.integrable_additiveMartingaleLimit`,
  `TauCeti.BranchingRandomWalk.integral_additiveMartingaleLimit_le_one`: `W∞` is integrable with
  mean at most one.
* `TauCeti.BranchingRandomWalk.ae_additiveMartingaleLimit_eq_zero_of_not_admissible`: outside the
  admissible parameters, `W∞` vanishes almost surely.

## References

* J. D. Biggins, *Martingale convergence in the branching random walk*, J. Appl. Probab. 14
  (1977), 25–37.
* Z. Shi, *Branching random walks*, École d'Été de Probabilités de Saint-Flour XLII (2012),
  Lecture Notes in Math. 2151, Springer (2015).
* R. Lyons, *A simple path to Biggins' martingale convergence for branching random walk*,
  Classical and Modern Branching Processes, IMA Vol. Math. Appl. 84, Springer (1997), 217–221.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable (L : Measure Family)

/-- The total weight `Zₙ = ∑_{|u| = n} wₙ(V(u))` of generation `n` at the parameter `t`, as an
element of `[0, ∞]`: the integral of the weight `wₙ(x) = e^{-tx} / m(t)ⁿ` against the population
measure of generation `n`. -/
noncomputable def totalWeight (t : ℝ) (n : ℕ) (ω : Environment) : ℝ≥0∞ :=
  ∫⁻ x, weight L t n x ∂population n ω

/-- The additive martingale `Wₙ` at the parameter `t`: the total weight of generation `n`, read as
a real number. -/
noncomputable def additiveMartingale (t : ℝ) : ℕ → Environment → ℝ :=
  fun n ω ↦ (totalWeight L t n ω).toReal

/-- The limit `W∞ = (liminf Zₙ).toReal` of the additive martingale at the parameter `t`. It is a
measurable function of the field, and the almost sure limit of `Wₙ`
(`TauCeti.BranchingRandomWalk.ae_tendsto_additiveMartingale`). -/
noncomputable def additiveMartingaleLimit (t : ℝ) : Environment → ℝ :=
  fun ω ↦ (liminf (fun n ↦ totalWeight L t n ω) atTop).toReal

theorem totalWeight_def (t : ℝ) (n : ℕ) (ω : Environment) :
    totalWeight L t n ω = ∫⁻ x, weight L t n x ∂population n ω := (rfl)

theorem additiveMartingale_def (t : ℝ) :
    additiveMartingale L t = fun n ω ↦ (totalWeight L t n ω).toReal := (rfl)

theorem additiveMartingaleLimit_def (t : ℝ) :
    additiveMartingaleLimit L t = fun ω ↦ (liminf (fun n ↦ totalWeight L t n ω) atTop).toReal :=
  (rfl)

variable {L}

/-! ### The total weight of a generation -/

/-- The total weight of a generation is the sum of the weights of its members. -/
theorem totalWeight_eq_tsum (t : ℝ) (n : ℕ) (ω : Environment) :
    totalWeight L t n ω =
      ∑' u : Address, (generation n ω).indicator (fun u ↦ weight L t n (position ω u)) u :=
  lintegral_population n ω _

/-- The total weight of a generation integrates the weight of the endpoint against the path
measure. -/
theorem totalWeight_eq_lintegral_pathMeasure (t : ℝ) (n : ℕ) (ω : Environment) :
    totalWeight L t n ω = ∫⁻ x, weight L t n (x (Fin.last n)) ∂pathMeasure n ω :=
  lintegral_population_eq_lintegral_pathMeasure n ω _

/-- The total weight of a generation is its sum of `e^{-tV(u)}` divided by `m(t)ⁿ`, with the
conventions of `[0, ∞]`. -/
theorem totalWeight_eq_div (t : ℝ) (n : ℕ) (ω : Environment) :
    totalWeight L t n ω =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂population n ω) / laplace L t ^ n := by
  simp_rw [totalWeight_def, weight_def, div_eq_mul_inv]
  exact lintegral_mul_const _ (by fun_prop)

/-- The root alone has total weight one. -/
@[simp] theorem totalWeight_zero (t : ℝ) (ω : Environment) : totalWeight L t 0 ω = 1 := by
  simp [totalWeight_def]

/-- The total weight of generation `n` only reads the families below generation `n`. -/
theorem measurable_totalWeight_familyFiltration (t : ℝ) (n : ℕ) :
    Measurable[familyFiltration n] (totalWeight L t n) :=
  (Measure.measurable_lintegral (measurable_weight t n)).comp
    (measurable_population_familyFiltration n)

@[fun_prop]
theorem measurable_totalWeight (t : ℝ) (n : ℕ) : Measurable (totalWeight L t n) :=
  (measurable_totalWeight_familyFiltration t n).mono (familyFiltration.le n) le_rfl

/-- **Mean one.** At an admissible parameter, the total weight of every generation has mean one. -/
theorem lintegral_totalWeight [IsProbabilityMeasure L] {t : ℝ} (ht : Admissible L t) (n : ℕ) :
    ∫⁻ ω, totalWeight L t n ω ∂fieldLaw L = 1 :=
  lintegral_lintegral_weight_population ht n

/-- **Conditional mean.** At an admissible parameter, for depths `n ≤ m` and an event `A` of the
families below generation `n`, the total weights of generations `m` and `n` have the same
integral on `A`. -/
theorem setLIntegral_totalWeight_eq_of_le {t : ℝ} (ht : Admissible L t) {n m : ℕ} (hnm : n ≤ m)
    {A : Set Environment} (hA : MeasurableSet[familyFiltration n] A) :
    ∫⁻ ω in A, totalWeight L t m ω ∂fieldLaw L = ∫⁻ ω in A, totalWeight L t n ω ∂fieldLaw L := by
  simp_rw [totalWeight_eq_lintegral_pathMeasure]
  exact (isHarmonicWeight_weight ht).setLIntegral_lintegral_pathMeasure
    (fun k ↦ by fun_prop) hnm hA

/-- Outside the admissible parameters the total weights vanish almost surely from generation one
on: if `m(t) = ∞` every weight is zero, and if `m(t) = 0` the families are almost surely empty. -/
theorem ae_totalWeight_eq_zero_of_not_admissible {t : ℝ} (ht : ¬ Admissible L t) {n : ℕ}
    (hn : n ≠ 0) : ∀ᵐ ω ∂fieldLaw L, totalWeight L t n ω = 0 := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  rw [admissible_def, not_and_or, not_not, not_not] at ht
  rcases ht with h0 | htop
  · -- The expected sum of `e^{-tV(u)}` over generation `n` is `m(t)ⁿ = 0`.
    have hint := lintegral_lintegral_exp_population (L := L) t n
    rw [h0, zero_pow hn, lintegral_eq_zero_iff (by fun_prop)] at hint
    filter_upwards [hint] with ω hω
    rw [totalWeight_eq_div, hω, Pi.zero_apply, ENNReal.zero_div]
  · refine ae_of_all _ fun ω ↦ ?_
    rw [totalWeight_eq_div, htop, ENNReal.top_pow hn, ENNReal.div_top]

/-- For every parameter, the total weight of every generation has mean at most one. -/
theorem lintegral_totalWeight_le_one (t : ℝ) (n : ℕ) :
    ∫⁻ ω, totalWeight L t n ω ∂fieldLaw L ≤ 1 := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  by_cases ht : Admissible L t
  · exact (lintegral_totalWeight ht n).le
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [lintegral_congr_ae (ae_totalWeight_eq_zero_of_not_admissible ht hn)]
    simp

/-- For every parameter, the total weights of all generations are almost surely finite. -/
theorem ae_totalWeight_lt_top (t : ℝ) : ∀ᵐ ω ∂fieldLaw L, ∀ n, totalWeight L t n ω < ∞ :=
  ae_all_iff.2 fun n ↦ ae_lt_top (measurable_totalWeight t n)
    ((lintegral_totalWeight_le_one t n).trans_lt ENNReal.one_lt_top).ne

/-! ### The additive martingale -/

@[simp] theorem additiveMartingale_zero (t : ℝ) (ω : Environment) :
    additiveMartingale L t 0 ω = 1 := by
  simp [additiveMartingale_def]

theorem additiveMartingale_nonneg (t : ℝ) (n : ℕ) (ω : Environment) :
    0 ≤ additiveMartingale L t n ω :=
  ENNReal.toReal_nonneg

/-- The additive martingale is adapted to the filtration of the families below a generation. -/
theorem stronglyAdapted_additiveMartingale (t : ℝ) :
    StronglyAdapted familyFiltration (additiveMartingale L t) := fun n ↦ by
  rw [additiveMartingale_def]
  exact (measurable_totalWeight_familyFiltration t n).ennreal_toReal.stronglyMeasurable

@[fun_prop]
theorem measurable_additiveMartingale (t : ℝ) (n : ℕ) : Measurable (additiveMartingale L t n) := by
  rw [additiveMartingale_def]
  exact (measurable_totalWeight t n).ennreal_toReal

/-- For every parameter, each term of the additive martingale is integrable. -/
theorem integrable_additiveMartingale (t : ℝ) (n : ℕ) :
    Integrable (additiveMartingale L t n) (fieldLaw L) := by
  rw [additiveMartingale_def]
  exact integrable_toReal_of_lintegral_ne_top (measurable_totalWeight t n).aemeasurable
    ((lintegral_totalWeight_le_one t n).trans_lt ENNReal.one_lt_top).ne

/-- At an admissible parameter, each term of the additive martingale has mean one. -/
theorem integral_additiveMartingale [IsProbabilityMeasure L] {t : ℝ} (ht : Admissible L t)
    (n : ℕ) : ∫ ω, additiveMartingale L t n ω ∂fieldLaw L = 1 := by
  simp_rw [additiveMartingale_def]
  rw [integral_toReal (by fun_prop) ((ae_totalWeight_lt_top t).mono fun ω h ↦ h n),
    lintegral_totalWeight ht, ENNReal.toReal_one]

/-- **The additive martingale.** At an admissible parameter, `Wₙ = ∑_{|u| = n} wₙ(V(u))` is a
martingale for the filtration of the families below a generation, under the field law. -/
theorem martingale_additiveMartingale {t : ℝ} (ht : Admissible L t) :
    Martingale (additiveMartingale L t) familyFiltration (fieldLaw L) := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · rw [fieldLaw_eq_zero hL]
    exact martingale_of_setIntegral_eq_succ (stronglyAdapted_additiveMartingale t)
      (fun _ ↦ integrable_zero_measure) fun _ _ _ ↦ by simp
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_additiveMartingale t)
    (integrable_additiveMartingale t) fun n A hA ↦ ?_
  have hfin (k : ℕ) : ∀ᵐ ω ∂(fieldLaw L).restrict A, totalWeight L t k ω < ∞ :=
    ae_restrict_of_ae ((ae_totalWeight_lt_top t).mono fun ω h ↦ h k)
  simp_rw [additiveMartingale_def]
  rw [integral_toReal (by fun_prop) (hfin n), integral_toReal (by fun_prop) (hfin (n + 1)),
    setLIntegral_totalWeight_eq_of_le ht n.le_succ hA]

/-! ### Almost sure convergence -/

/-- Almost surely the total weights converge to a finite limit. At an admissible parameter this is
the convergence of the nonnegative martingale `Wₙ`; otherwise the total weights vanish from
generation one on. -/
private theorem ae_exists_tendsto_totalWeight (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw L, ∃ z ≠ ∞, Tendsto (fun n ↦ totalWeight L t n ω) atTop (𝓝 z) := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  by_cases ht : Admissible L t
  · obtain ⟨Y, -, -, hY⟩ := (martingale_additiveMartingale ht).supermartingale
      |>.exists_integrable_ae_tendsto_of_nonneg
        fun n ↦ Eventually.of_forall fun ω ↦ additiveMartingale_nonneg t n ω
    filter_upwards [hY, ae_totalWeight_lt_top t] with ω hY hfin
    refine ⟨ENNReal.ofReal (Y ω), ENNReal.ofReal_ne_top, ?_⟩
    have h : (fun n ↦ totalWeight L t n ω) = fun n ↦ ENNReal.ofReal (additiveMartingale L t n ω) :=
      funext fun n ↦ by rw [additiveMartingale_def, ENNReal.ofReal_toReal (hfin n).ne]
    rw [h]
    exact ENNReal.tendsto_ofReal hY
  · filter_upwards [ae_all_iff.2 fun n : ℕ ↦
      ae_totalWeight_eq_zero_of_not_admissible ht n.add_one_ne_zero] with ω hω
    refine ⟨0, ENNReal.zero_ne_top, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
    simp only [hω, tendsto_const_nhds]

/-- **Convergence of the total weights.** For every parameter, almost surely the total weights
`Zₙ` converge in `[0, ∞]` to the limit `W∞` of the additive martingale. -/
theorem ae_tendsto_totalWeight (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw L, Tendsto (fun n ↦ totalWeight L t n ω) atTop
      (𝓝 (ENNReal.ofReal (additiveMartingaleLimit L t ω))) := by
  filter_upwards [ae_exists_tendsto_totalWeight t] with ω ⟨z, hz, h⟩
  simp only [additiveMartingaleLimit_def, h.liminf_eq, ENNReal.ofReal_toReal hz]
  exact h

/-- **Convergence of the additive martingale.** For every parameter, almost surely `Wₙ` converges
to `W∞ = (liminf Zₙ).toReal`. -/
theorem ae_tendsto_additiveMartingale (t : ℝ) :
    ∀ᵐ ω ∂fieldLaw L,
      Tendsto (fun n ↦ additiveMartingale L t n ω) atTop (𝓝 (additiveMartingaleLimit L t ω)) := by
  filter_upwards [ae_exists_tendsto_totalWeight t] with ω ⟨z, hz, h⟩
  simp only [additiveMartingale_def, additiveMartingaleLimit_def, h.liminf_eq]
  exact (ENNReal.tendsto_toReal hz).comp h

@[fun_prop]
theorem measurable_additiveMartingaleLimit (t : ℝ) :
    Measurable (additiveMartingaleLimit L t) := by
  rw [additiveMartingaleLimit_def]
  exact (Measurable.liminf fun n ↦ measurable_totalWeight t n).ennreal_toReal

theorem additiveMartingaleLimit_nonneg (t : ℝ) (ω : Environment) :
    0 ≤ additiveMartingaleLimit L t ω :=
  ENNReal.toReal_nonneg

/-- Fatou's lemma: the liminf of the total weights has mean at most one. -/
private theorem lintegral_liminf_totalWeight_le_one (t : ℝ) :
    ∫⁻ ω, liminf (fun n ↦ totalWeight L t n ω) atTop ∂fieldLaw L ≤ 1 :=
  (lintegral_liminf_le fun n ↦ measurable_totalWeight t n).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ lintegral_totalWeight_le_one t n))

/-- For every parameter, the limit of the additive martingale is integrable. -/
theorem integrable_additiveMartingaleLimit (t : ℝ) :
    Integrable (additiveMartingaleLimit L t) (fieldLaw L) := by
  rw [additiveMartingaleLimit_def]
  exact integrable_toReal_of_lintegral_ne_top
    (Measurable.liminf fun n ↦ measurable_totalWeight t n).aemeasurable
    ((lintegral_liminf_totalWeight_le_one t).trans_lt ENNReal.one_lt_top).ne

/-- For every parameter, the limit of the additive martingale has mean at most one. -/
theorem integral_additiveMartingaleLimit_le_one (t : ℝ) :
    ∫ ω, additiveMartingaleLimit L t ω ∂fieldLaw L ≤ 1 := by
  have hm : Measurable fun ω ↦ liminf (fun n ↦ totalWeight L t n ω) atTop :=
    Measurable.liminf fun n ↦ measurable_totalWeight t n
  have hle := lintegral_liminf_totalWeight_le_one (L := L) t
  simp_rw [additiveMartingaleLimit_def]
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (hle.trans_lt ENNReal.one_lt_top).ne)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

/-- Outside the admissible parameters, the limit of the additive martingale vanishes almost
surely. -/
theorem ae_additiveMartingaleLimit_eq_zero_of_not_admissible {t : ℝ} (ht : ¬ Admissible L t) :
    ∀ᵐ ω ∂fieldLaw L, additiveMartingaleLimit L t ω = 0 := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    ae_totalWeight_eq_zero_of_not_admissible ht n.add_one_ne_zero] with ω hω
  simp only [additiveMartingaleLimit_def]
  rw [← liminf_nat_add _ 1]
  simp [hω]

end TauCeti.BranchingRandomWalk
