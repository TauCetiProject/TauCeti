/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.MaximalInequality.Weighted
public import TauCeti.Probability.Martingale.OnCover.Submartingale

/-!
# Doob's inequalities for submartingales on a cover

Let `u` be a real submartingale on a cover (`TauCeti.SubmartingaleOnCover`) for a filtration indexed
by a linear order, and let `n` be a time with countably many times `j ≤ n`. The running maximum up
to `n` of the positive parts satisfies Doob's inequalities, with constant one from `Lᵖ` to weak `Lᵖ`
for `1 ≤ p < ∞` and with constant `p / (p - 1)` on `Lᵖ` for `1 < p < ∞`. The levels need not be
integrable, the measure may be infinite, the filtration need not be σ-finite and the past before `n`
may be unbounded.

On a σ-finite filtration there are weighted forms. Let `w` be a nonnegative weight. With
`A = {t < ⨆ j ≤ n, (u j)⁺}` and `W = ⨆ j ≤ n, μ⁻[w | ℱ j]`,

`t ∫_A w dμ ≤ ∫_A (u n)⁺ W dμ`

for every threshold `t`, and from the input measure `W dμ` to the output measure `w dμ` the running
maximum of the positive parts satisfies Doob's inequalities: with constant one from `Lᵖ` to weak
`Lᵖ` for `1 ≤ p < ∞`, with constant `p / (p - 1)` on `Lᵖ` and on weak `Lᵖ` for `1 < p < ∞`, and with
constant one on `L∞`. For the `L∞` inequality the times need only form a preorder. For a nonnegative
submartingale the positive parts are the submartingale itself.

For the supremum over a countable set of times when there may be uncountably many times before `n`,
as in continuous time, see `TauCeti.eLpNorm_iSup_biSup_ofReal_le`, which is stated for families.

## Main results

* `TauCeti.SubmartingaleOnCover.mul_setLIntegral_lt_iSup_ofReal_le_setLIntegral_mul_condLExp`: the
  weighted level-set inequality.
* `TauCeti.SubmartingaleOnCover.eLpNorm_biSup_ofReal_withDensity_le`,
  `TauCeti.SubmartingaleOnCover.eLorentzNorm_biSup_ofReal_withDensity_le_eLpNorm`,
  `TauCeti.SubmartingaleOnCover.eLorentzNorm_biSup_ofReal_withDensity_le`,
  `TauCeti.SubmartingaleOnCover.eLpNorm_top_biSup_ofReal_withDensity_le`: the weighted strong,
  weak-type, weak-to-weak and `L∞` Doob inequalities.
* `TauCeti.SubmartingaleOnCover.eLpNorm_biSup_ofReal_le`,
  `TauCeti.SubmartingaleOnCover.eLorentzNorm_biSup_ofReal_le_eLpNorm`: the unweighted strong and
  weak-type inequalities, on an arbitrary filtration.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 174–177.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SubmartingaleOnCover

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {u : ι → Ω → ℝ}
  {n : ι}

/-- **Weighted Doob inequality in `L∞` for submartingales.** On a σ-finite filtration indexed by a
preorder with countably many times `j ≤ n`, the running maximum up to `n` of the positive parts of a
submartingale on a cover has `L∞(w dμ)` norm at most the `L∞` norm of the positive part at time `n`
for the measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. The weight may vanish on a set of positive
measure. -/
theorem eLpNorm_top_biSup_ofReal_withDensity_le [Preorder ι] [Countable (Set.Iic n)]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hu : SubmartingaleOnCover u ℱ μ)
    (w : Ω → ℝ≥0∞) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) ∞ (μ.withDensity w) ≤
      eLpNorm (fun ω ↦ ENNReal.ofReal (u n ω)) ∞
        (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) :=
  eLpNorm_top_biSup_withDensity_le (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge)

variable [LinearOrder ι] [Countable (Set.Iic n)] {ℱ : Filtration ι m}

section Weighted

variable [SigmaFiniteFiltration μ ℱ]

/-- **Weighted level-set inequality for submartingales.** On the set where the running maximum up to
`n` of the positive parts of a submartingale on a cover over a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n` exceeds `t`, the integral of the weight `w` times `t`
is at most the integral of the positive part at time `n` against the supremum over `j ≤ n` of the
conditional expectations `μ⁻[w | ℱ j]`. -/
theorem mul_setLIntegral_lt_iSup_ofReal_le_setLIntegral_mul_condLExp
    (hu : SubmartingaleOnCover u ℱ μ) (w : Ω → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ∫⁻ ω in {ω | t < ⨆ j ≤ n, ENNReal.ofReal (u j ω)}, w ω ∂μ ≤
      ∫⁻ ω in {ω | t < ⨆ j ≤ n, ENNReal.ofReal (u j ω)},
        ENNReal.ofReal (u n ω) * ⨆ j ≤ n, μ⁻[w | ℱ j] ω ∂μ :=
  mul_setLIntegral_lt_iSup_le_setLIntegral_mul_condLExp (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (fun j _ ↦ (hu.stronglyAdapted j).measurable.ennreal_ofReal)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) w t

/-- **Weighted Doob inequality in `Lᵖ` for submartingales.** For `1 < p < ∞`, the running maximum up
to `n` of the positive parts of a submartingale on a cover over a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n` has `Lᵖ(w dμ)` norm at most `p / (p - 1)` times the
`Lᵖ` norm of the positive part at time `n` for the measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLpNorm_biSup_ofReal_withDensity_le (hu : SubmartingaleOnCover u ℱ μ) (w : Ω → ℝ≥0∞)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) (ENNReal.ofReal p) (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (fun ω ↦ ENNReal.ofReal (u n ω)) (ENNReal.ofReal p)
        (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) :=
  eLpNorm_biSup_withDensity_le (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (hu.stronglyAdapted n).measurable.ennreal_ofReal (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

/-- **Weighted weak-type Doob inequality for submartingales.** For `1 ≤ p < ∞`, the running maximum
up to `n` of the positive parts of a submartingale on a cover over a σ-finite filtration indexed by
a linear order with countably many times `j ≤ n` has weak `Lᵖ(w dμ)` norm at most the `Lᵖ` norm of
the positive part at time `n` for the measure with density `⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_biSup_ofReal_withDensity_le_eLpNorm (hu : SubmartingaleOnCover u ℱ μ)
    (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) (ENNReal.ofReal p) ∞
        (μ.withDensity w) ≤
      eLpNorm (fun ω ↦ ENNReal.ofReal (u n ω)) (ENNReal.ofReal p)
        (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) :=
  eLorentzNorm_biSup_withDensity_le_eLpNorm (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (hu.stronglyAdapted n).measurable.ennreal_ofReal (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

/-- **Weighted Doob inequality in weak `Lᵖ` for submartingales.** For `1 < p < ∞`, the running
maximum up to `n` of the positive parts of a submartingale on a cover over a σ-finite filtration
indexed by a linear order with countably many times `j ≤ n` has weak `Lᵖ(w dμ)` norm at most
`p / (p - 1)` times the weak `Lᵖ` norm of the positive part at time `n` for the measure with density
`⨆ j ≤ n, μ⁻[w | ℱ j]`. -/
theorem eLorentzNorm_biSup_ofReal_withDensity_le (hu : SubmartingaleOnCover u ℱ μ)
    (w : Ω → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) (ENNReal.ofReal p) ∞
        (μ.withDensity w) ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLorentzNorm (fun ω ↦ ENNReal.ofReal (u n ω)) (ENNReal.ofReal p) ∞
          (μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) :=
  eLorentzNorm_biSup_withDensity_le (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (hu.stronglyAdapted n).measurable.ennreal_ofReal (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) (fun _ _ ↦ measurable_condLExp _ _ _)
    (fun j _ _ hs ↦ (setLIntegral_condLExp (ℱ.le j) μ w hs).ge) hp

end Weighted

/-- **Doob's `Lᵖ` inequality for submartingales on a cover.** For `1 < p < ∞`, the running maximum
up to `n` of the positive parts of a submartingale on a cover, for a filtration indexed by a linear
order with countably many times `j ≤ n`, has `Lᵖ` norm at most `p / (p - 1)` times that of the
positive part at time `n`. The measure may be infinite, the filtration need not be σ-finite and the
past before `n` may be unbounded. -/
theorem eLpNorm_biSup_ofReal_le (hu : SubmartingaleOnCover u ℱ μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ ENNReal.ofReal (u n ω)) (ENNReal.ofReal p) μ :=
  eLpNorm_biSup_le (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (hu.stronglyAdapted n).measurable.ennreal_ofReal (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) hp

/-- **Doob's weak-type inequality for submartingales on a cover.** For `1 ≤ p < ∞`, the running
maximum up to `n` of the positive parts of a submartingale on a cover, for a filtration indexed by a
linear order with countably many times `j ≤ n`, has weak `Lᵖ` norm at most the `Lᵖ` norm of the
positive part at time `n`. The filtration need not be σ-finite. -/
theorem eLorentzNorm_biSup_ofReal_le_eLpNorm (hu : SubmartingaleOnCover u ℱ μ) {p : ℝ}
    (hp : 1 ≤ p) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ n, ENNReal.ofReal (u j ω)) (ENNReal.ofReal p) ∞ μ ≤
      eLpNorm (fun ω ↦ ENNReal.ofReal (u n ω)) (ENNReal.ofReal p) μ :=
  eLorentzNorm_biSup_le_eLpNorm (u := fun j ω ↦ ENNReal.ofReal (u j ω))
    (hu.stronglyAdapted n).measurable.ennreal_ofReal (fun j _ ↦ hu.finStronglyMeasurable_ofReal j)
    (fun _ hj _ hs ↦ hu.setLIntegral_ofReal_le hj hs) hp

end TauCeti.SubmartingaleOnCover
