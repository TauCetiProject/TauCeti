/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import TauCeti.Probability.Ergodic.SubadditiveProcess
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import Mathlib.Probability.ProductMeasure
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Pathwise entropy of a random walk

Let `μ` be a probability measure on a countable discrete monoid `M`, and let `g₀, g₁, …` be
independent steps of law `μ`, that is, a point `ω` of the step space `ℕ → M` under the product law
`μ^{⊗ℕ} = Measure.infinitePi fun _ => μ`. The walk started at the identity is at
`Xₙ = g₀ ⋯ g_{n-1}` at time `n`, and the law of `Xₙ` is the convolution power `μ^{*n}`, with masses
`pₙ(x) = μ^{*n}{x}`. The *pathwise entropy* theorem (Kaimanovich–Vershik, Derriennic) says that,
when `μ` has finite Shannon entropy `H(μ)`, almost surely

`-(1/n) log pₙ(Xₙ) → h(μ)`,

the Avez entropy `h(μ) = inf_{n ≥ 1} H(μ^{*n}) / n` (`MeasureTheory.Measure.avezEntropy`). So the
probability of the walk's actual position at time `n` decays like `e^{-n h(μ)}` along almost
every path, not only on average.

The proof applies Kingman's subadditive ergodic theorem to `fₙ(ω) = -log pₙ(g₀ ⋯ g_{n-1})` and
the shift on step sequences. Since `p_{m+n}(xy) ≥ pₘ(x) pₙ(y)`, the sequence `fₙ` is subadditive
along the shift wherever the masses involved are positive, which holds almost surely. The
expectation of `fₙ` is `H(μ^{*n})`, finite when `H(μ)` is, and the shift is ergodic for the product
law, so `fₙ / n` converges almost surely to `inf_{n ≥ 1} H(μ^{*n}) / n`.

## Main results

* `MeasureTheory.Measure.ae_mconvolutionPower_prod_ne_zero`: almost surely `pₙ(Xₙ) > 0`.
* `MeasureTheory.Measure.lintegral_atomInformation_mconvolutionPower_prod`,
  `MeasureTheory.Measure.integral_neg_log_mconvolutionPower_prod`: the information
  `-log pₙ(Xₙ)` of the walk's position has expectation `H(μ^{*n})`; it is integrable exactly when
  `H(μ^{*n}) < ∞` (`MeasureTheory.Measure.integrable_neg_log_mconvolutionPower_prod_iff`).
* `MeasureTheory.Measure.isSubadditiveProcess_neg_log_mconvolutionPower_prod`: `-log pₙ(Xₙ)` is
  a subadditive process over the shift on step sequences.
* `MeasureTheory.Measure.subadditiveRate_neg_log_mconvolutionPower_prod`: when `H(μ) < ∞`, its
  growth rate is the Avez entropy.
* `MeasureTheory.Measure.ae_tendsto_neg_log_mconvolutionPower_prod_div`: **pathwise entropy**,
  `-(1/n) log pₙ(g₀ ⋯ g_{n-1}) → h(μ)` almost surely under the product law of the steps.

The walk is written on the step space, with its position `(List.ofFn fun i : Fin n => ω i).prod`,
the ordered product of the first `n` steps; no commutativity or cancellation is assumed.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.10(ii) and its proof, p. 476.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490, cited through Lyons and Peres.
* Y. Derriennic, Quelques applications du théorème ergodique sous-additif, *Astérisque* 74
  (1980), 183–201, cited through Lyons and Peres.
-/

public section

open TauCeti TauCeti.Probability Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]
  (μ : Measure M) [IsProbabilityMeasure μ]

/-- **The walk's position almost surely has positive mass.** On a countable discrete monoid, under
the product law of independent steps `g₀, g₁, …` of law `μ`, the position `g₀ ⋯ g_{n-1}` at time
`n` almost surely has positive mass under its law `μ^{*n}`. -/
theorem ae_mconvolutionPower_prod_ne_zero (n : ℕ) :
    ∀ᵐ ω ∂(infinitePi fun _ : ℕ => μ),
      μ.mconvolutionPower n {(List.ofFn fun i : Fin n => ω i).prod} ≠ 0 := by
  -- The points of `μ^{*n}`-mass zero form a countable union of null singletons.
  have hnull : μ.mconvolutionPower n {x | μ.mconvolutionPower n {x} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {x | μ.mconvolutionPower n {x} = 0},
      measure_biUnion_null_iff (Set.to_countable _)]
    exact fun _ hx => hx
  have hlaw := (hasLaw_prod_ofFn_infinitePi_mconvolutionPower μ n).measure_eq
    (p := fun x => μ.mconvolutionPower n {x} = 0) (Set.to_countable _).measurableSet
  rw [ae_iff]
  simpa only [ne_eq, not_not, hlaw] using hnull

/-- **The information of the walk's position has expectation `H(μ^{*n})`.** On a countable
discrete monoid, under the product law of independent steps `g₀, g₁, …` of law `μ`, the
information `-log μ^{*n}{g₀ ⋯ g_{n-1}}` of the position at time `n` has expectation the entropy of
`μ^{*n}`. -/
theorem lintegral_atomInformation_mconvolutionPower_prod (n : ℕ) :
    ∫⁻ ω, atomInformation (μ.mconvolutionPower n {(List.ofFn fun i : Fin n => ω i).prod})
        ∂(infinitePi fun _ : ℕ => μ) =
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
  rw [(hasLaw_prod_ofFn_infinitePi_mconvolutionPower μ n).lintegral_comp
    (f := fun x => atomInformation (μ.mconvolutionPower n {x}))
    (measurable_of_countable _).aemeasurable]
  simpa only [Set.preimage_id_eq, id_eq] using
    lintegral_atomInformation_eq_countablePartitionEntropy (μ := μ.mconvolutionPower n)
      measurable_id

omit [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M] in
/-- The position of the walk at time `m + n` is its position at time `m` times the product of
the next `n` steps, which is the position at time `n` of the shifted step sequence. -/
private theorem prod_ofFn_add (ω : ℕ → M) (m n : ℕ) :
    (List.ofFn fun i : Fin (m + n) => ω i).prod =
      (List.ofFn fun i : Fin m => ω i).prod *
        (List.ofFn fun i : Fin n => (shift M)^[m] ω i).prod := by
  simp only [List.ofFn_add, List.prod_append, shift_iterate_apply, Fin.val_castLE,
    Fin.val_natAdd, add_comm _ m]

omit [IsProbabilityMeasure μ] in
/-- The information of the walk's position at time `n` is a measurable function of the steps. -/
private theorem measurable_neg_log_mconvolutionPower_prod (n : ℕ) :
    Measurable fun ω : ℕ → M =>
      -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}) :=
  (measurable_of_countable fun x : Fin n → M =>
    -Real.log ((μ.mconvolutionPower n).real {(List.ofFn x).prod})).comp
      (by fun_prop : Measurable fun ω : ℕ → M => fun i : Fin n => ω i)

/-- **The information of the walk's position is a subadditive process.** On a countable discrete
monoid, `fₙ(ω) = -log μ^{*n}{g₀ ⋯ g_{n-1}}` satisfies `f_{m+n} ≤ f_m + f_n ∘ Sᵐ` almost surely
under the product law of the steps, for the shift `S` on step sequences. -/
theorem isSubadditiveProcess_neg_log_mconvolutionPower_prod :
    IsSubadditiveProcess (infinitePi fun _ : ℕ => μ) (shift M) fun n ω =>
      -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}) := by
  have hmp := (ergodic_shift_infinitePi_const μ).toMeasurePreserving
  refine ⟨fun n _ => (measurable_neg_log_mconvolutionPower_prod μ n).aestronglyMeasurable,
    fun m n _ _ => ?_⟩
  filter_upwards [ae_mconvolutionPower_prod_ne_zero μ m,
    (hmp.iterate m).quasiMeasurePreserving.ae (ae_mconvolutionPower_prod_ne_zero μ n)]
    with ω hm hn
  rw [prod_ofFn_add]
  set x := (List.ofFn fun i : Fin m => ω i).prod
  set y := (List.ofFn fun i : Fin n => (shift M)^[m] ω i).prod
  -- Supermultiplicativity of the masses, `pₘ(x) pₙ(y) ≤ p_{m+n}(xy)`, with both factors positive.
  have hx : 0 < (μ.mconvolutionPower m).real {x} := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have hy : 0 < (μ.mconvolutionPower n).real {y} := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hle : (μ.mconvolutionPower m).real {x} * (μ.mconvolutionPower n).real {y} ≤
      (μ.mconvolutionPower (m + n)).real {x * y} := by
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (mconvolutionPower_apply_singleton_mul_mconvolutionPower_apply_singleton_le μ m n x y)
  have := Real.log_le_log (mul_pos hx hy) hle
  rw [Real.log_mul hx.ne' hy.ne'] at this
  linarith

/-- The real information of the walk's position, as an extended number, agrees almost surely
with `atomInformation`, and its lower integral is the entropy of `μ^{*n}`. -/
private theorem lintegral_ofReal_neg_log_mconvolutionPower_prod (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        (-Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}))
        ∂(infinitePi fun _ : ℕ => μ) =
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
  rw [← lintegral_atomInformation_mconvolutionPower_prod]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mconvolutionPower_prod_ne_zero μ n] with ω hω
  rw [atomInformation_of_ne_zero hω, measureReal_def]

/-- The information of the walk's position at time `n` is integrable exactly when `μ^{*n}` has
finite entropy. -/
theorem integrable_neg_log_mconvolutionPower_prod_iff (n : ℕ) :
    Integrable (fun ω : ℕ → M =>
        -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}))
        (infinitePi fun _ : ℕ => μ) ↔
      countablePartitionEntropy (μ.mconvolutionPower n) id ≠ ∞ := by
  rw [Integrable, hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ => neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)),
    lintegral_ofReal_neg_log_mconvolutionPower_prod, lt_top_iff_ne_top]
  exact and_iff_right (measurable_neg_log_mconvolutionPower_prod μ n).aestronglyMeasurable

/-- If `μ` has finite entropy, the information of the walk's position at time `n` is integrable. -/
theorem integrable_neg_log_mconvolutionPower_prod (hH : countablePartitionEntropy μ id ≠ ∞)
    (n : ℕ) :
    Integrable (fun ω : ℕ → M =>
        -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}))
        (infinitePi fun _ : ℕ => μ) :=
  -- Finite entropy propagates along the convolution powers by subadditivity.
  (integrable_neg_log_mconvolutionPower_prod_iff μ n).2 <| by
    induction n with
    | zero => simp [countablePartitionEntropy_dirac]
    | succ n ih =>
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, ?_⟩)
        (countablePartitionEntropy_mconvolutionPower_add_le μ n 1)
      rwa [mconvolutionPower_one]

/-- The expected information of the walk's position at time `n` is the entropy of `μ^{*n}`, as a
real number (both sides are `0` when this entropy is infinite). -/
theorem integral_neg_log_mconvolutionPower_prod (n : ℕ) :
    ∫ ω, -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod})
        ∂(infinitePi fun _ : ℕ => μ) =
      (countablePartitionEntropy (μ.mconvolutionPower n) id).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ => neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one))
      (measurable_neg_log_mconvolutionPower_prod μ n).aestronglyMeasurable,
    lintegral_ofReal_neg_log_mconvolutionPower_prod]

/-- **The growth rate of the information is the Avez entropy.** If `μ` has finite entropy, the
subadditive rate `inf_{n ≥ 1} E[-log pₙ(Xₙ)] / n` of the information of the walk's position is the
Avez entropy `h(μ)`. -/
theorem subadditiveRate_neg_log_mconvolutionPower_prod (hH : countablePartitionEntropy μ id ≠ ∞) :
    subadditiveRate (infinitePi fun _ : ℕ => μ) (fun n ω =>
        -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod})) =
      (μ.avezEntropy.toReal : EReal) := by
  -- View the information as an `ℝ≥0`-valued process, whose rate is computed by its lower
  -- integrals `H(μ^{*n})`, and compare with the Avez entropy, their infimum divided by `n`.
  set f : ℕ → (ℕ → M) → ℝ := fun n ω =>
    -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod})
  have hf0 (n : ℕ) (ω : ℕ → M) : 0 ≤ f n ω :=
    neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hfg : (fun n ω => ((f n ω).toNNReal : ℝ)) = f :=
    funext₂ fun n ω => Real.coe_toNNReal _ (hf0 n ω)
  have hrate := iInf_lintegral_div_eq_ofReal_toReal_subadditiveRate
    (μ := infinitePi fun _ => μ) (f := fun n ω => (f n ω).toNNReal) fun n _ =>
      (integrable_neg_log_mconvolutionPower_prod μ hH n).congr
        (.of_forall fun ω => (Real.coe_toNNReal _ (hf0 n ω)).symm)
  have hlin (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (f n ω) ∂(infinitePi fun _ : ℕ => μ) =
      countablePartitionEntropy (μ.mconvolutionPower n) id :=
    lintegral_ofReal_neg_log_mconvolutionPower_prod μ n
  simp only [ENNReal.ofNNReal_toNNReal, hlin, hfg] at hrate
  have havez : μ.avezEntropy =
      ⨅ (n : ℕ) (_ : 0 < n), countablePartitionEntropy (μ.mconvolutionPower n) id / n :=
    le_antisymm (le_iInf₂ fun _ hn => μ.avezEntropy_le_div hn)
      (le_avezEntropy_iff.2 fun n hn => iInf₂_le n hn)
  have hnn : ∀ n, 0 < n → 0 ≤ᵐ[infinitePi fun _ : ℕ => μ] f n :=
    fun n _ => .of_forall (hf0 n)
  rw [← havez] at hrate
  rw [hrate, ENNReal.toReal_ofReal (EReal.toReal_nonneg (subadditiveRate_nonneg hnn))]
  exact (coe_toReal_subadditiveRate_of_nonneg hnn).symm

/-- **Pathwise entropy of a random walk** (Kaimanovich–Vershik, Derriennic). Let `μ` be a
probability measure of finite entropy on a countable discrete monoid. For almost every sequence
`g₀, g₁, …` of independent steps of law `μ`, the information `-log μ^{*n}{g₀ ⋯ g_{n-1}}` of the
walk's position at time `n`, divided by `n`, converges to the Avez entropy `h(μ)`. -/
theorem ae_tendsto_neg_log_mconvolutionPower_prod_div (hH : countablePartitionEntropy μ id ≠ ∞) :
    ∀ᵐ ω ∂(infinitePi fun _ : ℕ => μ),
      Tendsto (fun n : ℕ =>
          -Real.log ((μ.mconvolutionPower n).real {(List.ofFn fun i : Fin n => ω i).prod}) / n)
        atTop (𝓝 μ.avezEntropy.toReal) := by
  have h := IsSubadditiveProcess.ae_tendsto_subadditiveRate_of_ergodic
    (ergodic_shift_infinitePi_const μ) (isSubadditiveProcess_neg_log_mconvolutionPower_prod μ)
    fun n _ => integrable_neg_log_mconvolutionPower_prod μ hH n
  rw [subadditiveRate_neg_log_mconvolutionPower_prod μ hH] at h
  filter_upwards [h] with ω hω
  exact EReal.tendsto_coe.1 hω

end MeasureTheory.Measure
