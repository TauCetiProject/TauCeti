/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.GaussianSmoothing
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# Concentration probabilities of random walks

For a probability measure `ν` on `ℂ` and complex weights `v = (vᵢ)`, the random walk
`W_x(v) = ∑ᵢ vᵢ xᵢ` has independent steps `xᵢ` of law `ν`; its law is
`TauCeti.Probability.weightedSumLaw ν v`. Tao and Vu measure how concentrated the walk is through
the *small ball probability* `p_{r,x}(v) = sup_z P(W_x(v) ∈ B(z, r))`
(`TauCeti.Probability.smallBallProb`) and through the *concentration probability*
`P_μ(v) = E exp(-π |W_{x(μ)}(v)|²)` (`TauCeti.Probability.concentrationProb`) of the walk whose
steps are the lazy symmetrization `x(μ) = (x₁ - x₂) I_{μ/2}`: the difference of two independent
copies of `x`, kept with probability `μ / 2` and replaced by `0` otherwise
(`TauCeti.Probability.lazySymmetrization`).

For `μ ≤ 2` the concentration probability has a Fourier representation as a Gaussian average of
a product over the steps, each factor `1 - μ/2 + μ/2 ‖charFun ν (2 π conj vᵢ ξ)‖²` lying in
`[0, 1]` (`TauCeti.Probability.concentrationProb_eq_integral`). It controls the small ball
probability: `p_{r,x}(v) ≤ exp(π r²) P_1(v)`
(`TauCeti.Probability.smallBallProb_le_ofReal_exp_mul`). For every `μ` it does not depend on the
order of the weights. For `μ ≤ 2` it can only decrease when steps are added
(`TauCeti.Probability.concentrationProb_le_comp`), it decreases as `μ` grows, and lowering `μ` to
`μ / k` while repeating every weight `k` times does not decrease it: `P_μ(v) ≤ P_{μ/k}(v^k)`.
By Hölder's inequality, again for `μ ≤ 2`, `P_μ(v w_1 ⋯ w_m)` is at most the geometric mean of
the `P_μ(v w_i^m)`, so it is at most one of them. These are the analytic inputs of the inverse
Littlewood–Offord theorem of Tao and Vu, which describes the weight vectors with a large small
ball probability and gives the polynomial lower bound for the least singular value of `M + N`,
with `M` deterministic of polynomial norm and `N` a matrix of i.i.d. entries of finite nonzero
variance.

Three elementary comparisons reduce the steps to bounded ones and let the weights move. Scaling
the weights by `c ≠ 0` and the radius by `‖c‖` leaves the small ball probability unchanged.
Conditioning the step law on a set `S` lowers it by at most `card ι * P(x ∉ S)`, so truncating
steps of finite second moment at a large level costs little. For steps almost surely bounded by
`T`, weights with `T ∑ᵢ ‖vᵢ - wᵢ‖ ≤ δ` give walks within `δ` of each other, hence
`p_{r,x}(v) ≤ p_{r+δ,x}(w)`; this is what allows the weights to be rounded to a fine lattice.
A fourth comparison changes the radius: covering a disc of radius `R` by at most
`(1 + 2 R / r)²` discs of radius `r` gives `p_{R,x}(v) ≤ (1 + 2 R / r)² p_{r,x}(v)`.

## Main definitions

* `TauCeti.Probability.weightedSumLaw ν v`: the law of `∑ᵢ vᵢ xᵢ` for independent `xᵢ` of law
  `ν`.
* `TauCeti.Probability.lazySymmetrization ν μ`: the law of `(x₁ - x₂) I_{μ/2}`.
* `TauCeti.Probability.smallBallProb ν v r`: the small ball probability `p_{r,x}(v)`.
* `TauCeti.Probability.concentrationProb ν μ v`: the concentration probability `P_μ(v)`.

## Main results

* `TauCeti.Probability.concentrationProb_eq_integral`: the Fourier representation of `P_μ(v)`.
* `TauCeti.Probability.smallBallProb_le_ofReal_exp_mul`: `p_{r,x}(v) ≤ exp(π r²) P_1(v)`.
* `ProbabilityTheory.HasLaw.measure_norm_add_dotProduct_le_le_smallBallProb`: if the random
  vector `Y` has independent coordinates of law `ν`, then `P(‖c + Y ⬝ u‖ ≤ s) ≤ p_{s,x}(u)` for
  every constant `c`.
* `TauCeti.Probability.smallBallProb_smul`: `p_{‖c‖ r,x}(c v) = p_{r,x}(v)` for `c ≠ 0`, from the
  scaling of the walk law `TauCeti.Probability.weightedSumLaw_smul`.
* `TauCeti.Probability.smallBallProb_le_smallBallProb_cond_add`: conditioning the steps on `S`
  lowers `p_{r,x}(v)` by at most `card ι * P(x ∉ S)`.
* `TauCeti.Probability.smallBallProb_le_smallBallProb_add`: for steps almost surely bounded by
  `T` and `T ∑ᵢ ‖vᵢ - wᵢ‖ ≤ δ`, `p_{r,x}(v) ≤ p_{r+δ,x}(w)`.
* `TauCeti.Probability.smallBallProb_le_mul_smallBallProb`: for `r > 0`,
  `p_{R,x}(v) ≤ (1 + 2 R / r)² p_{r,x}(v)`, by covering a disc of radius `R` with discs of
  radius `r`.
* `TauCeti.Probability.concentrationProb_le_comp`: `P_μ` does not increase when the weight vector
  is extended.
* `TauCeti.Probability.concentrationProb_comp_equiv`: `P_μ` is invariant under permutations of the
  weights.
* `TauCeti.Probability.antitoneOn_concentrationProb`: `P_μ(v)` is antitone in `μ ≤ 2`.
* `TauCeti.Probability.concentrationProb_le_div_card_comp_snd`: `P_μ(v) ≤ P_{μ/k}(v^k)` for the
  weight vector `v^k` repeating each weight of `v` exactly `k` times.
* `TauCeti.Probability.concentrationProb_sumElim_sigma_le_prod_rpow`: Hölder's inequality
  `P_μ(v w_1 ⋯ w_m) ≤ ∏ᵢ P_μ(v w_i^m)^{1/m}`, and its pigeonhole form
  `TauCeti.Probability.exists_concentrationProb_sumElim_sigma_le`.
* `TauCeti.Probability.smallBallProb_le_iff`, `TauCeti.Probability.smallBallProb_eq_zero_of_neg`
  and `TauCeti.Probability.concentrationProb_nonneg`: the supremum defining `p_{r,x}(v)`,
  `p_{r,x}(v) = 0` for `r < 0` and every step law `ν`, and `0 ≤ P_μ(v)`.
* `TauCeti.Probability.smallBallProb_le_one` and `TauCeti.Probability.concentrationProb_le_one`:
  for a probability measure `ν`, `p_{r,x}(v) ≤ 1`, and `P_μ(v) ≤ 1` when `μ ≤ 2`.
* `TauCeti.Probability.weightedSumLaw_zero`, `TauCeti.Probability.smallBallProb_zero` and
  `TauCeti.Probability.concentrationProb_zero`: for a probability measure `ν` and zero weights,
  the walk law is the Dirac mass at `0`, `p_{r,x}(0) = 1` for `r ≥ 0`, and `P_μ(0) = 1` for
  `μ ≤ 2`.
* `TauCeti.Probability.weightedSumLaw_of_isEmpty`, `TauCeti.Probability.smallBallProb_of_isEmpty`
  and `TauCeti.Probability.concentrationProb_of_isEmpty`: with no weights and for every step law
  `ν`, the walk law is the Dirac mass at `0`, `p_{r,x}(v) = 1` for `r ≥ 0`, and `P_μ(v) = 1` for
  every `μ`.

## Implementation notes

Tao and Vu write the characteristic function as `E e(Re(ξ x))`, with `e(t) = exp(2 π i t)`.
Mathlib's `charFun ν t = E exp(i ⟪x, t⟫)` uses the real inner product `⟪x, t⟫ = Re(conj x * t)`
of `ℂ`, so their `E e(Re(ξ vᵢ x))` is `charFun ν (2 π conj (vᵢ ξ))`. The Fourier representation
here is their formula (8) after the measure-preserving substitution `ξ ↦ conj ξ`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Definition 3.1, §4 (formulas (5)–(8), Lemmas 4.2 and 4.3, Lemma 4.5(i), (ii), (iv), (v)),
  the truncation (29) and rounding opening §10, and the proof of Lemma 11.4,
  https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric ProbabilityTheory Real
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The law of the random walk `∑ᵢ vᵢ xᵢ` whose steps `xᵢ` are independent with law `ν`. -/
noncomputable def weightedSumLaw (ν : Measure ℂ) (v : ι → ℂ) : Measure ℂ :=
  (Measure.pi fun _ : ι ↦ ν).map fun y ↦ ∑ i, v i * y i

/-- The walk law is the image of the product law of the steps under `y ↦ ∑ᵢ vᵢ yᵢ`. -/
theorem weightedSumLaw_def (ν : Measure ℂ) (v : ι → ℂ) :
    weightedSumLaw ν v = (Measure.pi fun _ : ι ↦ ν).map fun y ↦ ∑ i, v i * y i :=
  (rfl)

instance (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) :
    IsProbabilityMeasure (weightedSumLaw ν v) := by
  rw [weightedSumLaw]
  infer_instance

/-- With zero weights the walk is `0`, so its law is the Dirac mass at `0` when `ν` is a
probability measure. -/
@[simp]
theorem weightedSumLaw_zero (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    weightedSumLaw ν (0 : ι → ℂ) = Measure.dirac 0 := by
  simp [weightedSumLaw_def, Measure.map_const]

/-- With no weights the walk is the empty sum `0`, so its law is the Dirac mass at `0` for every
step law `ν`. -/
@[simp]
theorem weightedSumLaw_of_isEmpty [IsEmpty ι] (ν : Measure ℂ) (v : ι → ℂ) :
    weightedSumLaw ν v = Measure.dirac 0 := by
  simp [weightedSumLaw_def, Measure.map_const, Measure.pi_empty_univ]

/-- The characteristic function of the random walk with weights `v` is the product of the
characteristic functions of the steps, evaluated at `conj vᵢ * t`. -/
@[simp]
theorem charFun_weightedSumLaw (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) (t : ℂ) :
    charFun (weightedSumLaw ν v) t = ∏ i, charFun ν (conj (v i) * t) := by
  have hmap : weightedSumLaw ν v =
      (Measure.pi fun i ↦ ν.map (v i * ·)).map fun y ↦ ∑ i, y i := by
    rw [← Measure.pi_map_pi fun i ↦ (measurable_const_mul (v i)).aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop), weightedSumLaw, Function.comp_def]
  rw [hmap, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1 with x
  simp only [Complex.inner, map_mul]
  ring_nf

/-- Reindexing the weights along an equivalence does not change the law of the random walk. -/
@[simp]
theorem weightedSumLaw_comp_equiv (ν : Measure ℂ) [SigmaFinite ν] (v : κ → ℂ) (e : ι ≃ κ) :
    weightedSumLaw ν (v ∘ e) = weightedSumLaw ν v := by
  have h := measurePreserving_piCongrLeft (fun _ : κ ↦ ν) e
  rw [weightedSumLaw_def, weightedSumLaw_def, ← h.map_eq,
    Measure.map_map (by fun_prop) h.measurable]
  congr 1 with y
  rw [Function.comp_apply, ← e.sum_comp]
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]

/-- `charFun_weightedSumLaw` at the point `(2 π) • ξ` used by the Fourier representation. -/
private theorem charFun_weightedSumLaw_two_pi_smul (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (v : ι → ℂ) (ξ : ℂ) :
    charFun (weightedSumLaw ν v) ((2 * π) • ξ) = ∏ i, charFun ν (2 * π * conj (v i) * ξ) := by
  rw [charFun_weightedSumLaw]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- The law of Tao and Vu's lazy symmetrization `x(μ) = (x₁ - x₂) I_{μ/2}`, for independent
`x₁, x₂` of law `ν` and an independent indicator `I_{μ/2}` of an event of probability `μ / 2`:
the point mass at `0` with weight `1 - μ / 2`, plus the law of `x₁ - x₂` with weight `μ / 2`. -/
noncomputable def lazySymmetrization (ν : Measure ℂ) (μ : ℝ≥0) : Measure ℂ :=
  (1 - μ / 2) • Measure.dirac 0 + (μ / 2) • (ν.prod ν).map fun p ↦ p.1 - p.2

/-- The lazy symmetrization is the mixture of `δ₀` and the law of `x₁ - x₂` with weights
`1 - μ / 2` and `μ / 2`. -/
theorem lazySymmetrization_def (ν : Measure ℂ) (μ : ℝ≥0) :
    lazySymmetrization ν μ =
      (1 - μ / 2) • Measure.dirac 0 + (μ / 2) • (ν.prod ν).map fun p ↦ p.1 - p.2 :=
  (rfl)

theorem isProbabilityMeasure_lazySymmetrization (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) : IsProbabilityMeasure (lazySymmetrization ν μ) := by
  constructor
  rw [lazySymmetrization]
  simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
  rw [← ENNReal.coe_add, tsub_add_cancel_of_le ((div_le_one two_pos).2 hμ), ENNReal.coe_one]

instance (ν : Measure ℂ) [IsFiniteMeasure ν] (μ : ℝ≥0) :
    IsFiniteMeasure (lazySymmetrization ν μ) := by
  rw [lazySymmetrization_def]
  infer_instance

/-- The characteristic function of the lazy symmetrization is real:
`1 - μ/2 + μ/2 ‖charFun ν t‖²`. -/
theorem charFun_lazySymmetrization (ν : Measure ℂ) [IsFiniteMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (t : ℂ) :
    charFun (lazySymmetrization ν μ) t = ((1 - μ / 2 + μ / 2 * ‖charFun ν t‖ ^ 2 : ℝ) : ℂ) := by
  simp [lazySymmetrization_def, charFun_map_sub_prod, mul_conj, normSq_eq_norm_sq,
    NNReal.coe_sub ((div_le_one two_pos).2 hμ)]

/-- The small ball probability `p_{r,x}(v) = sup_z P(W_x(v) ∈ B(z, r))` of the random walk with
weights `v` and steps of law `ν`, at radius `r`. -/
noncomputable def smallBallProb (ν : Measure ℂ) (v : ι → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ z, weightedSumLaw ν v (closedBall z r)

/-- The small ball probability is the supremum over centres `z` of the walk law of the closed
ball of radius `r` about `z`. -/
theorem smallBallProb_def (ν : Measure ℂ) (v : ι → ℂ) (r : ℝ) :
    smallBallProb ν v r = ⨆ z, weightedSumLaw ν v (closedBall z r) :=
  (rfl)

/-- Every closed ball of radius `r` has walk-law mass at most the small ball probability. -/
theorem measure_closedBall_le_smallBallProb (ν : Measure ℂ) (v : ι → ℂ) (z : ℂ) (r : ℝ) :
    weightedSumLaw ν v (closedBall z r) ≤ smallBallProb ν v r :=
  le_iSup (fun z ↦ weightedSumLaw ν v (closedBall z r)) z

/-- The small ball probability is at most `c` if and only if every closed ball of radius `r` has
walk-law mass at most `c`. -/
theorem smallBallProb_le_iff {ν : Measure ℂ} {v : ι → ℂ} {r : ℝ} {c : ℝ≥0∞} :
    smallBallProb ν v r ≤ c ↔ ∀ z, weightedSumLaw ν v (closedBall z r) ≤ c :=
  iSup_le_iff

/-- The small ball probability is monotone in the radius. -/
theorem smallBallProb_mono (ν : Measure ℂ) (v : ι → ℂ) : Monotone (smallBallProb ν v) :=
  fun _ _ hrs ↦ iSup_mono fun _ ↦ measure_mono (closedBall_subset_closedBall hrs)

/-- At a negative radius every closed ball is empty, so the small ball probability is `0` for
every step law `ν` and all weights `v`. -/
@[simp]
theorem smallBallProb_eq_zero_of_neg (ν : Measure ℂ) (v : ι → ℂ) {r : ℝ} (hr : r < 0) :
    smallBallProb ν v r = 0 := by
  simp [smallBallProb_def, closedBall_eq_empty.2 hr]

/-- **Covering a disc by smaller discs.** For `r > 0`, a closed disc of radius `R` is covered by
at most `(1 + 2 R / r)²` closed discs of radius `r`, so `p_{R,x}(v) ≤ (1 + 2 R / r)² p_{r,x}(v)`.
For `R < 0` both sides are trivially ordered, since then `p_{R,x}(v) = 0`. -/
theorem smallBallProb_le_mul_smallBallProb (ν : Measure ℂ) (v : ι → ℂ) (R : ℝ) {r : ℝ}
    (hr : 0 < r) :
    smallBallProb ν v R ≤ ENNReal.ofReal ((1 + 2 * R / r) ^ 2) * smallBallProb ν v r := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [hR]
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  obtain ⟨N, -, hcard, hcov⟩ := exists_finset_subset_closedBall_forall_dist_le (y := z) hR hr
  rw [Complex.finrank_real_complex] at hcard
  have hsub : closedBall z R ⊆ ⋃ w ∈ N, closedBall w r := fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := hcov x hx
    exact Set.mem_biUnion hw (mem_closedBall.2 hxw)
  calc weightedSumLaw ν v (closedBall z R)
      ≤ ∑ w ∈ N, weightedSumLaw ν v (closedBall w r) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _w ∈ N, smallBallProb ν v r :=
        Finset.sum_le_sum fun w _ ↦ measure_closedBall_le_smallBallProb ν v w r
    _ = N.card * smallBallProb ν v r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard

/-- The small ball probability of a walk with steps of a probability law is at most `1`. -/
theorem smallBallProb_le_one (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) (r : ℝ) :
    smallBallProb ν v r ≤ 1 :=
  smallBallProb_le_iff.2 fun _ ↦ prob_le_one

/-- With zero weights the walk is `0`, so its small ball probability at every radius `r ≥ 0`
is `1` when `ν` is a probability measure. -/
@[simp]
theorem smallBallProb_zero (ν : Measure ℂ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 ≤ r) :
    smallBallProb ν (0 : ι → ℂ) r = 1 := by
  refine le_antisymm (smallBallProb_le_one ν 0 r)
    ((le_of_eq ?_).trans (measure_closedBall_le_smallBallProb ν 0 0 r))
  simp [hr]

/-- With no weights the walk is the empty sum `0`, so its small ball probability at every radius
`r ≥ 0` is `1` for every step law `ν`. -/
@[simp]
theorem smallBallProb_of_isEmpty [IsEmpty ι] (ν : Measure ℂ) (v : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    smallBallProb ν v r = 1 := by
  refine le_antisymm (smallBallProb_le_iff.2 fun z ↦ ?_)
    ((le_of_eq ?_).trans (measure_closedBall_le_smallBallProb ν v 0 r))
  · rw [weightedSumLaw_of_isEmpty]
    exact prob_le_one
  · simp [hr]

/-- The walk law of a set is the product law of the steps on its preimage under
`y ↦ ∑ᵢ vᵢ yᵢ`. -/
theorem weightedSumLaw_apply (ν : Measure ℂ) (v : ι → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    weightedSumLaw ν v s = Measure.pi (fun _ : ι ↦ ν) ((fun y ↦ ∑ i, v i * y i) ⁻¹' s) :=
  Measure.map_apply (by fun_prop) hs

/-- If the random vector `Y` has independent coordinates of law `ν`, then its scalar product
with `u`, shifted by any constant `c`, lies in the closed disc of radius `s` about `0` with
probability at most the small ball probability `p_{s,x}(u)`. -/
theorem _root_.ProbabilityTheory.HasLaw.measure_norm_add_dotProduct_le_le_smallBallProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℂ} {Y : Ω → ι → ℂ}
    (hY : HasLaw Y (Measure.pi fun _ : ι ↦ ν) P) (c : ℂ) (u : ι → ℂ) (s : ℝ) :
    P {ω | ‖c + Y ω ⬝ᵥ u‖ ≤ s} ≤ smallBallProb ν u s := by
  have hmeas : Measurable fun y : ι → ℂ ↦ ∑ i, u i * y i := by fun_prop
  have hpre : {ω | ‖c + Y ω ⬝ᵥ u‖ ≤ s} =
      Y ⁻¹' ((fun y ↦ ∑ i, u i * y i) ⁻¹' closedBall (-c) s) := by
    ext ω
    simp [dotProduct, mul_comm, dist_eq_norm, add_comm]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable
    (hmeas measurableSet_closedBall), hY.map_eq,
    ← weightedSumLaw_apply _ _ measurableSet_closedBall]
  exact measure_closedBall_le_smallBallProb _ _ _ _

/-- Scaling the weights by `c` scales the random walk by `c`. -/
theorem weightedSumLaw_smul (ν : Measure ℂ) (c : ℂ) (v : ι → ℂ) :
    weightedSumLaw ν (c • v) = (weightedSumLaw ν v).map (c * ·) := by
  rw [weightedSumLaw_def, weightedSumLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with y
  simp [Finset.mul_sum, mul_assoc]

/-- Scaling the weights by `c ≠ 0` and the radius by `‖c‖` does not change the small ball
probability: `p_{‖c‖ r, x}(c v) = p_{r, x}(v)`. -/
theorem smallBallProb_smul (ν : Measure ℂ) {c : ℂ} (hc : c ≠ 0) (v : ι → ℂ) (r : ℝ) :
    smallBallProb ν (c • v) (‖c‖ * r) = smallBallProb ν v r := by
  have hpre (z : ℂ) : (c * ·) ⁻¹' closedBall z (‖c‖ * r) = closedBall (z / c) r := by
    ext x
    rw [Set.mem_preimage, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
      show c * x - z = c * (x - z / c) by field_simp, norm_mul,
      mul_le_mul_iff_of_pos_left (norm_pos_iff.2 hc)]
  simp only [smallBallProb_def, weightedSumLaw_smul,
    Measure.map_apply (measurable_const_mul c) measurableSet_closedBall, hpre]
  exact Function.Surjective.iSup_comp (f := (· / c)) (fun y ↦ ⟨y * c, mul_div_cancel_right₀ y hc⟩)
    fun z ↦ weightedSumLaw ν v (closedBall z r)

/-- **Truncating the steps.** Conditioning the step law `ν` on a set `S` lowers the small ball
probability by at most `card ι * P(x ∉ S)`, the probability that some step leaves `S`. -/
theorem smallBallProb_le_smallBallProb_cond_add (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (v : ι → ℂ) (r : ℝ) (S : Set ℂ) :
    smallBallProb ν v r ≤ smallBallProb ν[|S] v r + Fintype.card ι * ν Sᶜ := by
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  rw [weightedSumLaw_apply _ _ measurableSet_closedBall]
  refine (Measure.pi_le_pi_cond_add_card_mul ν S _).trans ?_
  rw [← weightedSumLaw_apply _ _ measurableSet_closedBall]
  gcongr
  exact measure_closedBall_le_smallBallProb _ _ _ _

/-- **Moving the weights.** If the steps are almost surely bounded by `T` and the weight vectors
satisfy `T ∑ᵢ ‖vᵢ - wᵢ‖ ≤ δ`, then the walks with weights `v` and `w` stay within `δ` of each
other, so `p_{r,x}(v) ≤ p_{r+δ,x}(w)`. -/
theorem smallBallProb_le_smallBallProb_add (ν : Measure ℂ) [SigmaFinite ν] {T : ℝ}
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) {v w : ι → ℂ} {δ : ℝ} (hvw : T * ∑ i, ‖v i - w i‖ ≤ δ) (r : ℝ) :
    smallBallProb ν v r ≤ smallBallProb ν w (r + δ) := by
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ ν), ∀ i, ‖y i‖ ≤ T :=
    ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae (i := i)).eventually hν |>.mono fun _ h ↦ h
  refine le_trans ?_ (measure_closedBall_le_smallBallProb ν w z (r + δ))
  rw [weightedSumLaw_apply _ _ measurableSet_closedBall,
    weightedSumLaw_apply _ _ measurableSet_closedBall]
  refine measure_mono_ae ?_
  filter_upwards [hall] with y hy hyv
  rw [Set.mem_preimage, mem_closedBall, dist_eq_norm] at hyv ⊢
  -- For bounded steps the two walks differ by `‖∑ᵢ (wᵢ - vᵢ) yᵢ‖ ≤ T ∑ᵢ ‖vᵢ - wᵢ‖ ≤ δ`.
  have hdiff : ‖∑ i, w i * y i - ∑ i, v i * y i‖ ≤ δ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ hvw)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sub_mul, norm_mul, norm_sub_rev, mul_comm]
    exact mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)
  linarith [norm_sub_le_norm_sub_add_norm_sub (∑ i, w i * y i) (∑ i, v i * y i) z]

/-- The concentration probability `P_μ(v) = E exp(-π |W_{x(μ)}(v)|²)` of Tao and Vu: the
Gaussian smoothing at `0` of the random walk with weights `v` whose steps are the lazy
symmetrization `x(μ)` of a variable of law `ν`. -/
noncomputable def concentrationProb (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) : ℝ :=
  ∫ w, rexp (-π * ‖w‖ ^ 2) ∂weightedSumLaw (lazySymmetrization ν μ) v

/-- The concentration probability is the integral of `exp (-π ‖w‖²)` against the law of the
walk whose steps are the lazy symmetrization. -/
theorem concentrationProb_def (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) :
    concentrationProb ν μ v =
      ∫ w, rexp (-π * ‖w‖ ^ 2) ∂weightedSumLaw (lazySymmetrization ν μ) v :=
  (rfl)

/-- The concentration probability is nonnegative. -/
theorem concentrationProb_nonneg (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) :
    0 ≤ concentrationProb ν μ v :=
  integral_nonneg fun _ ↦ (exp_pos _).le

/-- With zero weights the walk is `0`, so the concentration probability is `1` when `μ ≤ 2` and
`ν` is a probability measure. -/
@[simp]
theorem concentrationProb_zero (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) :
    concentrationProb ν μ (0 : ι → ℂ) = 1 := by
  have := isProbabilityMeasure_lazySymmetrization ν hμ
  simp [concentrationProb_def]

/-- With no weights the walk is `0`, so the concentration probability is `1` for every step law
`ν` and every `μ`. -/
@[simp]
theorem concentrationProb_of_isEmpty [IsEmpty ι] (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) :
    concentrationProb ν μ v = 1 := by
  simp [concentrationProb_def]

/-- The concentration probability is at most `1` when `μ ≤ 2` and `ν` is a probability
measure. -/
theorem concentrationProb_le_one (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) : concentrationProb ν μ v ≤ 1 := by
  have := isProbabilityMeasure_lazySymmetrization ν hμ
  rw [concentrationProb]
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun w ↦ ?_)).trans_eq ?_)
  · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    nlinarith [pi_pos, sq_nonneg ‖w‖]
  · simp

/-- Each factor `1 - μ/2 + μ/2 ‖charFun ν t‖²` of the Fourier representation lies in `[0, 1]`
when `μ ≤ 2`. -/
theorem one_sub_div_two_add_div_two_mul_norm_charFun_sq_mem_Icc (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (t : ℂ) :
    1 - μ / 2 + μ / 2 * ‖charFun ν t‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ‖charFun ν t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  have hμ' : (μ : ℝ) ≤ 2 := by exact_mod_cast hμ
  have hμ0 : (0 : ℝ) ≤ μ := μ.val_nonneg
  constructor <;> nlinarith [sq_nonneg ‖charFun ν t‖]

omit [Fintype ι] in
/-- Every partial product of the factors of the Fourier representation lies in `[0, 1]`. -/
private theorem prod_factor_mem_Icc (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) (s : Finset ι) (ξ : ℂ) :
    ∏ i ∈ s, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2) ∈
      Set.Icc (0 : ℝ) 1 :=
  have h := one_sub_div_two_add_div_two_mul_norm_charFun_sq_mem_Icc ν hμ
  ⟨Finset.prod_nonneg fun _ _ ↦ (h _).1, Finset.prod_le_one₀ (fun _ _ ↦ (h _).1) fun _ _ ↦ (h _).2⟩

/-- The integrand of the Fourier representation is integrable. -/
private theorem integrable_prod_factor_mul (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) : Integrable fun ξ : ℂ ↦
      (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
        rexp (-π * ‖ξ‖ ^ 2) := by
  have hG : Integrable fun ξ : ℂ ↦ rexp (-π * ‖ξ‖ ^ 2) := by
    simpa using integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := ℂ) pi_pos 0
  refine hG.bdd_mul (c := 1)
    (Finset.measurable_prod _ fun _ _ ↦ measurable_const.add (measurable_const.mul
      ((measurable_charFun.comp (measurable_const_mul _)).norm.pow_const 2))).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have h := prod_factor_mem_Icc ν hμ v Finset.univ ξ
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- The integrand of the Fourier representation is nonnegative when `μ ≤ 2`. -/
private theorem prod_factor_mul_nonneg (ν : Measure ℂ) {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ)
    (ξ : ℂ) : 0 ≤ (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
      rexp (-π * ‖ξ‖ ^ 2) := by
  have hμ' : (μ : ℝ) / 2 ≤ 1 := (div_le_one two_pos).2 (by exact_mod_cast hμ)
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ add_nonneg (sub_nonneg.2 hμ') (by positivity))
    (exp_pos _).le

/-- **Fourier representation of the concentration probability.** For `μ ≤ 2`,
`P_μ(v) = ∫ ∏ᵢ (1 - μ/2 + μ/2 ‖charFun ν (2 π conj vᵢ ξ)‖²) exp (-π |ξ|²) dξ`. -/
theorem concentrationProb_eq_integral (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) :
    concentrationProb ν μ v = ∫ ξ : ℂ,
      (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
        rexp (-π * ‖ξ‖ ^ 2) := by
  have := isProbabilityMeasure_lazySymmetrization ν hμ
  have h :=
    ofReal_integral_exp_neg_pi_mul_sq_norm_sub (weightedSumLaw (lazySymmetrization ν μ) v) 0
  simp only [sub_zero, inner_zero_left, mul_zero, neg_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] at h
  rw [← ofReal_inj, concentrationProb, h, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp_rw [charFun_weightedSumLaw_two_pi_smul, charFun_lazySymmetrization ν hμ]
  push_cast
  ring

/-- A pointwise comparison of the products of factors in the Fourier representations of `P_{μ₁}(v)`
and `P_{μ₂}(w)` gives `P_{μ₁}(v) ≤ P_{μ₂}(w)`, for `μ₁, μ₂ ≤ 2`. -/
private theorem concentrationProb_le_of_prod_factor_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ₁ μ₂ : ℝ≥0} (hμ₁ : μ₁ ≤ 2) (hμ₂ : μ₂ ≤ 2) (v : ι → ℂ) (w : κ → ℂ)
    (h : ∀ ξ, ∏ i, (1 - μ₁ / 2 + μ₁ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2) ≤
      ∏ j, (1 - μ₂ / 2 + μ₂ / 2 * ‖charFun ν (2 * π * conj (w j) * ξ)‖ ^ 2)) :
    concentrationProb ν μ₁ v ≤ concentrationProb ν μ₂ w := by
  rw [concentrationProb_eq_integral ν hμ₁, concentrationProb_eq_integral ν hμ₂]
  exact integral_mono_of_nonneg (ae_of_all _ (prod_factor_mul_nonneg ν hμ₁ v))
    (integrable_prod_factor_mul ν hμ₂ w)
    (ae_of_all _ fun ξ ↦ mul_le_mul_of_nonneg_right (h ξ) (exp_pos _).le)

/-- **Concentration probability bounds small ball probability.** The small ball probability of
the random walk with weights `v` and steps of law `ν` at radius `r` is at most
`exp (π r²) P_1(v)`. -/
theorem smallBallProb_le_ofReal_exp_mul (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ)
    (r : ℝ) :
    smallBallProb ν v r ≤ ENNReal.ofReal (rexp (π * r ^ 2) * concentrationProb ν 1 v) := by
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal
    ((measureReal_closedBall_le_exp_mul_integral_norm_charFun _ z r).trans
      (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
  rw [concentrationProb_eq_integral ν one_le_two v]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ by positivity)
    (integrable_prod_factor_mul ν one_le_two v) (ae_of_all _ fun ξ ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [charFun_weightedSumLaw_two_pi_smul, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [NNReal.coe_one]
  nlinarith [sq_nonneg (‖charFun ν (2 * π * conj (v i) * ξ)‖ - 1)]

/-- **Adding steps decreases the concentration probability.** For `μ ≤ 2`, the concentration
probability of a weight vector is at most that of any subfamily `v ∘ e` of its weights. In
particular `P_μ(v w) ≤ P_μ(v)` for the concatenation `v w` of two weight vectors. -/
theorem concentrationProb_le_comp (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : κ → ℂ) (e : ι ↪ κ) :
    concentrationProb ν μ v ≤ concentrationProb ν μ (v ∘ e) := by
  classical
  refine concentrationProb_le_of_prod_factor_le ν hμ hμ v (v ∘ e) fun ξ ↦ ?_
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  exact mul_le_of_le_one_right (prod_factor_mem_Icc ν hμ (v ∘ e) _ ξ).1
    (prod_factor_mem_Icc ν hμ v _ ξ).2

/-- **Reindexing the weights.** The concentration probability is invariant under permutations of
the weights: `P_μ(v ∘ e) = P_μ(v)` for every equivalence `e`. -/
@[simp]
theorem concentrationProb_comp_equiv (ν : Measure ℂ) [IsFiniteMeasure ν] (μ : ℝ≥0) (v : κ → ℂ)
    (e : ι ≃ κ) : concentrationProb ν μ (v ∘ e) = concentrationProb ν μ v := by
  rw [concentrationProb_def, concentrationProb_def, weightedSumLaw_comp_equiv]

/-- **Lazier steps concentrate more.** On `μ ≤ 2` the concentration probability `P_μ(v)` is
antitone in `μ`, so it grows as the probability `μ / 2` that a step of the walk `x(μ)` is not
replaced by `0` decreases. -/
theorem antitoneOn_concentrationProb (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) :
    AntitoneOn (concentrationProb ν · v) (Set.Iic 2) := by
  intro μ₁ hμ₁ μ₂ hμ₂ h
  rw [Set.mem_Iic] at hμ₁ hμ₂
  refine concentrationProb_le_of_prod_factor_le ν hμ₂ hμ₁ v v fun ξ ↦
    Finset.prod_le_prod₀
      (fun i _ ↦ (one_sub_div_two_add_div_two_mul_norm_charFun_sq_mem_Icc ν hμ₂ _).1) fun i _ ↦ ?_
  have h1 : ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have h' : (μ₁ : ℝ) ≤ μ₂ := NNReal.coe_le_coe.2 h
  nlinarith

/-- **Repeating the weights.** For `μ ≤ 2`, `P_μ(v) ≤ P_{μ/k}(v^k)`, where `v^k = v ∘ Prod.snd`
repeats each weight of `v` once for every element of a finite type `κ` of cardinality `k`. -/
theorem concentrationProb_le_div_card_comp_snd (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) :
    concentrationProb ν μ v ≤
      concentrationProb ν (μ / Fintype.card κ) (v ∘ Prod.snd : κ × ι → ℂ) := by
  have hμk : μ / Fintype.card κ ≤ 2 := by
    rcases (Fintype.card κ).eq_zero_or_pos with hk | hk
    · simp [hk]
    · exact (div_le_self zero_le (by exact_mod_cast hk)).trans hμ
  refine concentrationProb_le_of_prod_factor_le ν hμ hμk v _ fun ξ ↦ ?_
  -- Each factor is Bernoulli's inequality `1 - t ≤ (1 - t / k) ^ k` for `t = μ / 2 (1 - f)`.
  have hfactor {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (k : ℕ) :
      1 - μ / 2 + μ / 2 * f ≤ (1 - μ / k / 2 + μ / k / 2 * f) ^ k := by
    have hμ' : (μ : ℝ) ≤ 2 := by exact_mod_cast hμ
    rcases k.eq_zero_or_pos with rfl | hk
    · simp only [pow_zero]
      nlinarith [μ.coe_nonneg]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hq : μ / k ≤ (μ : ℝ) := div_le_self μ.coe_nonneg (by exact_mod_cast hk)
    have hq0 : 0 ≤ μ / (k : ℝ) := by positivity
    calc 1 - μ / 2 + μ / 2 * f = 1 + k * -(μ / k / 2 * (1 - f)) := by field_simp; ring
      _ ≤ (1 + -(μ / k / 2 * (1 - f))) ^ k :=
        one_add_mul_le_pow (by nlinarith [mul_nonneg hq0 hf0]) k
      _ = (1 - μ / k / 2 + μ / k / 2 * f) ^ k := by ring
  simp only [Fintype.prod_prod_type_right, Function.comp_apply, Finset.prod_const,
    Finset.card_univ, NNReal.coe_div, NNReal.coe_natCast]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ (one_sub_div_two_add_div_two_mul_norm_charFun_sq_mem_Icc ν hμ _).1) fun i _ ↦
      hfactor (by positivity) (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)) _

/-- For `μ ≤ 2`, the concentration probability is the lower Lebesgue integral of the integrand of
its Fourier representation `TauCeti.Probability.concentrationProb_eq_integral`. -/
theorem ofReal_concentrationProb_eq_lintegral (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (v : ι → ℂ) :
    ENNReal.ofReal (concentrationProb ν μ v) = ∫⁻ ξ : ℂ, ENNReal.ofReal
      ((∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
        rexp (-π * ‖ξ‖ ^ 2)) := by
  rw [concentrationProb_eq_integral ν hμ, ofReal_integral_eq_lintegral_ofReal
    (integrable_prod_factor_mul ν hμ v) (ae_of_all _ (prod_factor_mul_nonneg ν hμ v))]

/-- **Hölder's inequality for concentration probabilities.** Let `μ ≤ 2`, let `v` be a weight
vector and let `w i`, for `i` in a finite type `τ` of cardinality `m`, be weight vectors. Then
`P_μ(v w_1 ⋯ w_m) ≤ ∏ᵢ P_μ(v w_i^m)^{1/m}`, where `v w_1 ⋯ w_m` concatenates `v` with all the
`w i`, and `v w_i^m` concatenates `v` with `m` copies `w i ∘ Prod.snd` of `w i`. -/
theorem concentrationProb_sumElim_sigma_le_prod_rpow (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) {τ : Type*} [Fintype τ] {η : τ → Type*} [∀ i, Fintype (η i)]
    (v : ι → ℂ) (w : (i : τ) → η i → ℂ) :
    concentrationProb ν μ (Sum.elim v fun p : (i : τ) × η i ↦ w p.1 p.2) ≤
      ∏ i, concentrationProb ν μ (Sum.elim v (w i ∘ Prod.snd : τ × η i → ℂ)) ^
        (Fintype.card τ : ℝ)⁻¹ := by
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · simpa using concentrationProb_le_one ν hμ _
  have hm : Fintype.card τ ≠ 0 := Fintype.card_ne_zero
  have hP i := concentrationProb_nonneg ν μ (Sum.elim v (w i ∘ Prod.snd : τ × η i → ℂ))
  -- The Fourier integrands satisfy `A ∏ᵢ Bᵢ c = ∏ᵢ (A Bᵢ^m c)^{1/m}`, where `A` collects the
  -- factors of `v`, `Bᵢ` those of `w i` and `c` is the Gaussian weight.
  have hreal (A c : ℝ) (B : τ → ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c) (hB : ∀ i, 0 ≤ B i) :
      A * (∏ i, B i) * c = ∏ i, (A * B i ^ Fintype.card τ * c) ^ (Fintype.card τ : ℝ)⁻¹ := by
    have h i : (A * B i ^ Fintype.card τ * c) ^ (Fintype.card τ : ℝ)⁻¹ =
        (A * c) ^ (Fintype.card τ : ℝ)⁻¹ * B i := by
      rw [mul_right_comm, Real.mul_rpow (mul_nonneg hA hc) (pow_nonneg (hB i) _),
        Real.pow_rpow_inv_natCast (hB i) hm]
    rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Real.rpow_inv_natCast_pow (mul_nonneg hA hc) hm]
    ring
  -- Pass to lower Lebesgue integrals and apply the finite form of Hölder's inequality.
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hP i) _),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hP i) _,
    Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_rpow_of_nonneg (hP i) (by positivity)).symm]
  simp only [ofReal_concentrationProb_eq_lintegral ν hμ]
  refine (lintegral_congr fun ξ ↦ ?_).trans_le (ENNReal.lintegral_prod_norm_pow_le _
    (fun i _ ↦ (integrable_prod_factor_mul ν hμ _).aemeasurable.ennreal_ofReal) ?_
    fun i _ ↦ by positivity)
  · have hA := (prod_factor_mem_Icc ν hμ v Finset.univ ξ).1
    have hB i := (prod_factor_mem_Icc ν hμ (w i) Finset.univ ξ).1
    have hc := (exp_pos (-π * ‖ξ‖ ^ 2)).le
    have hAB i := mul_nonneg (mul_nonneg hA (pow_nonneg (hB i) (Fintype.card τ))) hc
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sigma,
      Fintype.prod_prod_type_right, Function.comp_apply, Finset.prod_const, Finset.card_univ,
      Finset.prod_pow]
    rw [hreal _ _ _ hA hc hB, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hAB i) _]
    exact Finset.prod_congr rfl fun i _ ↦
      (ENNReal.ofReal_rpow_of_nonneg (hAB i) (by positivity)).symm
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- **Pigeonhole form of Hölder's inequality for concentration probabilities.** For `μ ≤ 2`, a
weight vector `v` and weight vectors `w i` indexed by a nonempty finite type `τ` of cardinality
`m`, some `i` satisfies `P_μ(v w_1 ⋯ w_m) ≤ P_μ(v w_i^m)`. -/
theorem exists_concentrationProb_sumElim_sigma_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) {τ : Type*} [Fintype τ] [Nonempty τ] {η : τ → Type*}
    [∀ i, Fintype (η i)] (v : ι → ℂ) (w : (i : τ) → η i → ℂ) :
    ∃ i, concentrationProb ν μ (Sum.elim v fun p : (i : τ) × η i ↦ w p.1 p.2) ≤
      concentrationProb ν μ (Sum.elim v (w i ∘ Prod.snd : τ × η i → ℂ)) := by
  have hP i := concentrationProb_nonneg ν μ (Sum.elim v (w i ∘ Prod.snd : τ × η i → ℂ))
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦
    concentrationProb ν μ (Sum.elim v (w i ∘ Prod.snd : τ × η i → ℂ))
  refine ⟨i₀, (concentrationProb_sumElim_sigma_le_prod_rpow ν hμ v w).trans ?_⟩
  calc _ ≤ ∏ _i : τ, concentrationProb ν μ (Sum.elim v (w i₀ ∘ Prod.snd : τ × η i₀ → ℂ)) ^
          (Fintype.card τ : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hP i) _) fun i _ ↦
          Real.rpow_le_rpow (hP i) (hi₀ i) (by positivity)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Real.rpow_inv_natCast_pow (hP i₀)
        Fintype.card_ne_zero]

end TauCeti.Probability
