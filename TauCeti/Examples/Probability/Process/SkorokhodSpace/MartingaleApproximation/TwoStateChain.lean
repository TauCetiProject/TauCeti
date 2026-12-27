/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Process.MartingaleApproximation
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.Moments.PaleyZygmund
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Probability.Process.Poisson.Resampling
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional

/-!
# Checks: martingale approximations with drifts bounded in `L¹` only

The tightness theorem `TauCeti.Cadlag.isTightMeasureSet_map_of_isMartingaleApproximable` asks for
drifts whose `L^p` norms on `[0, T]` have bounded means, for some `p > 1`. This file checks that
`p = 1` does not suffice, on the example of Ethier and Kurtz: the Markov chain `X_n` on `{0, 1}`
which starts from `0` and jumps from `0` to `1` at rate `1` and from `1` to `0` at rate `n`. It
makes excursions to `1` of length of order `1 / n`.

* `exists_isTwoStateChain`: such a chain, with càdlàg paths, exists for every `n`, including the
  chain for `n = 0`, which is absorbed at `1`. It is obtained by drawing a new state at every jump
  of a Poisson process of rate `n + 1`.
* `IsTwoStateChain.measureReal_apply_eq_one`: `P (X_n t = 1) = (1 - e^(-(n + 1) t)) / (n + 1)`.
* `IsTwoStateChain.hasMartingaleDrift_comp`: for every function `f`, the process `f (X_n)` has
  martingale drift `A_n f (X_n)`, where `A_n` is the generator of the chain.
* `IsTwoStateChain.integral_abs_generator`, `IsTwoStateChain.integral_abs_generator_le`: the mean of
  `|A_n f (X_n t)|`, and its bound `2 |f 1 - f 0|`.
* `tendstoInDistribution_finsetRestrict_zero`: the finite-dimensional laws of `X_n` converge
  to those of the zero process.
* `not_isTightMeasureSet_map`, `not_isTightMeasureSet_map_comp`: the laws of `X_n`, and those of
  `f (X_n)` for every function `f` with `f 0 ≠ f 1`, are not tight for the J1 topology.
* `IsTwoStateChain.lintegral_eLpNorm_generator_le`,
  `IsTwoStateChain.ofReal_le_lintegral_eLpNorm_generator`: for `1 ≤ p ≤ ∞`, `T > 0` and
  `f 0 ≠ f 1`, the mean of the `L^p` norm of `A_n f (X_n)` on `[0, T]` is of order `n^(1 - 1 / p)`.
  It is bounded in `n` for `p = 1` only.

Both the last point and the lack of tightness follow from two moments of the time spent at `1`
before time `T`, whose mean is of order `1 / n` and whose second moment is of order `1 / n²`: by the
Paley–Zygmund inequality, it is of order `1 / n` with a probability bounded away from `0`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Remark 9.5(a).
-/

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Cadlag
open scoped BoundedContinuousFunction ENNReal NNReal Topology

public noncomputable section

namespace TauCeti.Examples.TwoStateChain

/-- The process `X` is a Markov chain on `{0, 1}` for the filtration `F`, which starts from `0` and
jumps from `0` to `1` at rate `1` and from `1` to `0` at rate `n`. The rates enter through the
conditional mean of `X t` given the past up to time `s ≤ t`, which is the conditional probability of
`X t = 1`: it relaxes exponentially, at rate `n + 1`, from `X s` to the equilibrium probability
`1 / (n + 1)`. -/
structure IsTwoStateChain {Ω : Type*} {m : MeasurableSpace Ω} (n : ℕ) (F : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : Ω → Cadlag ℝ) : Prop where
  /-- The chain is defined on a probability space. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The chain is adapted. -/
  adapted : Adapted F fun t ω ↦ X ω t
  /-- The chain starts at `0`. -/
  apply_zero ω : X ω 0 = 0
  /-- The chain takes the values `0` and `1` only. -/
  apply_eq_zero_or_one ω t : X ω t = 0 ∨ X ω t = 1
  /-- The transition probabilities of the chain. -/
  condExp_ae_eq ⦃s t : ℝ≥0⦄ : s ≤ t → P[fun ω ↦ X ω t | F s] =ᵐ[P] fun ω ↦
    Real.exp (-((n + 1) * (t - s))) * X ω s +
      (1 - Real.exp (-((n + 1) * (t - s)))) * (1 / (n + 1))

/-- For every `n` there is a two-state chain with rates `1` and `n`: draw a new state at every jump
of a Poisson process of rate `n + 1`, equal to `1` with probability `1 / (n + 1)`. -/
theorem exists_isTwoStateChain (n : ℕ) : ∃ (Ω : Type) (m : MeasurableSpace Ω)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) (X : Ω → Cadlag ℝ), IsTwoStateChain n F P X := by
  obtain ⟨Ω, mΩ, P, M, hM, h, hpath⟩ :=
    Probability.exists_isFilteredPoissonProcess ((n : ℝ≥0) + 1)
  have := h.isProbabilityMeasure
  let p : unitInterval := ⟨1 / (n + 1), by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  let ν : Measure Bool := Ber(true, false, p)
  let Q : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ ν
  let g (k : ℕ) (b : Bool) : Bool := if k = 0 then false else b
  let ξ (k : ℕ) (ω : Ω × (ℕ → Bool)) : Bool := g k (ω.2 k)
  let f (b : Bool) : ℝ := if b then 1 else 0
  have hg (k : ℕ) : Measurable (g k) := measurable_of_countable _
  have hf : StronglyMeasurable f := .of_discrete
  have hξ (k : ℕ) : Measurable (ξ k) :=
    (hg k).comp ((measurable_pi_apply k).comp measurable_snd)
  have hN := h.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := Q))
  have hsnd : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  have heval (k : ℕ) : HasLaw (fun ω : Ω × (ℕ → Bool) ↦ ω.2 k) ν (P.prod Q) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).comp hsnd).hasLaw
  have hind : iIndepFun ξ (P.prod Q) :=
    ((iIndepFun_iff_hasLaw_Pi_infinitePi heval measurable_snd.aemeasurable).2 hsnd.hasLaw).comp g hg
  have hlaw (k : ℕ) : HasLaw (ξ (k + 1)) ν (P.prod Q) := by
    simpa [ξ, g] using heval (k + 1)
  have hMξ : IndepFun (fun (ω : Ω × (ℕ → Bool)) t ↦ M t ω.1) (fun ω k ↦ ξ k ω) (P.prod Q) :=
    indepFun_prod (measurable_pi_iff.2 h.measurable_eval_nat)
      (measurable_pi_iff.2 fun k ↦ (hg k).comp (measurable_pi_apply k))
  let X (ω : Ω × (ℕ → Bool)) : Cadlag ℝ :=
    ⟨fun t ↦ f (ξ (M t ω.1) ω), (hpath ω.1).isCadlag.continuous_comp
      (g := fun k ↦ f (ξ k ω)) continuous_of_discreteTopology⟩
  refine ⟨Ω × (ℕ → Bool), inferInstance,
    Filtration.naturalOfMeasurable _ (hN.measurable_comp_mark hξ), P.prod Q, X,
    inferInstance, ?_, fun ω ↦ ?_, fun ω t ↦ ?_, fun s t hst ↦ ?_⟩
  · exact fun t ↦ hf.measurable.comp ((Filtration.naturalOfMeasurable_le_iff
      _ (hN.measurable_comp_mark hξ) _).1 le_rfl t)
  · simp [X, (hpath ω.1).apply_zero, ξ, g, f]
  · simp only [X, coe_mk, f]
    split_ifs <;> simp
  · have hint : ∫ b, f b ∂ν = 1 / (n + 1) := by
      simp [ν, integral_bernoulliMeasure, f, p]
    have hf₀ : Integrable (fun ω ↦ f (ξ 0 ω)) (P.prod Q) := by simp [ξ, g]
    simpa only [X, coe_mk, hint, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, smul_eq_mul]
      using hN.condExp_comp_mark hξ hind hMξ hlaw hf hf₀ (.of_finite) hst

/-- The generator `A_n f` of the chain applied to a function `f`, extended from `{0, 1}` to an
affine function on the real line. Only its values at `0` and `1` matter. -/
def generator (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (f 1 - f 0) * (1 - (n + 1) * x)

/-- The formula which defines the generator. -/
theorem generator_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    generator n f x = (f 1 - f 0) * (1 - (n + 1) * x) := (rfl)

/-- The chain jumps from `0` to `1` at rate `1`. -/
@[simp]
theorem generator_apply_zero (n : ℕ) (f : ℝ → ℝ) : generator n f 0 = f 1 - f 0 := by
  simp [generator_def]

/-- The chain jumps from `1` to `0` at rate `n`. -/
@[simp]
theorem generator_apply_one (n : ℕ) (f : ℝ → ℝ) : generator n f 1 = n * (f 0 - f 1) := by
  rw [generator_def]
  ring

/-- The generator applied to a function is continuous, being affine. -/
theorem continuous_generator (n : ℕ) (f : ℝ → ℝ) : Continuous (generator n f) := by
  simp only [funext (generator_def n f)]
  fun_prop

namespace IsTwoStateChain

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ} {F : Filtration ℝ≥0 m} {P : Measure Ω}
  {X : Ω → Cadlag ℝ}

/-- The value of the chain at a fixed time is measurable. -/
theorem measurable_apply (h : IsTwoStateChain n F P X) (t : ℝ≥0) : Measurable fun ω ↦ X ω t :=
  (h.adapted t).mono (F.le t) le_rfl

/-- The chain takes values in `[0, 1]`. -/
theorem apply_mem_Icc (h : IsTwoStateChain n F P X) (ω : Ω) (t : ℝ≥0) : X ω t ∈ Icc 0 1 := by
  obtain hx | hx := h.apply_eq_zero_or_one ω t <;> simp [hx]

/-- The chain is bounded by `1`. -/
theorem norm_apply_le (h : IsTwoStateChain n F P X) (ω : Ω) (t : ℝ≥0) : ‖X ω t‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.apply_mem_Icc ω t
  rwa [Real.norm_of_nonneg h0]

/-- The chain is strongly progressive, since its paths are right-continuous. -/
theorem isStronglyProgressive (h : IsTwoStateChain n F P X) :
    IsStronglyProgressive F fun t ω ↦ X ω t :=
  h.adapted.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (X ω).isCadlag.isRightContinuous

/-- Along the chain, every function agrees with its affine interpolation between `0` and `1`. -/
theorem comp_eq (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) (ω : Ω) (t : ℝ≥0) :
    f (X ω t) = f 0 + (f 1 - f 0) * X ω t := by
  obtain hx | hx := h.apply_eq_zero_or_one ω t <;> simp [hx]

/-- A path of the chain is the indicator function of the set of times at which it is at `1`. -/
theorem apply_eq_indicator (h : IsTwoStateChain n F P X) (ω : Ω) :
    (fun t ↦ X ω t) = {t | X ω t = 1}.indicator fun _ ↦ 1 := by
  ext t
  obtain hx | hx := h.apply_eq_zero_or_one ω t <;> simp [indicator, hx]

/-- The set of times at which a path is at `1` is measurable. -/
private theorem measurableSet_apply_eq_one (x : Cadlag ℝ) : MeasurableSet {t | x t = 1} :=
  x.isCadlag.isRightContinuous.measurable (measurableSet_singleton 1)

/-- The integral of a path of the chain over `[0, T]` is the time which it spends at `1`. -/
theorem ofReal_setIntegral (h : IsTwoStateChain n F P X) (T : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) =
      nnvolume.restrict (Iic T) {t | X ω t = 1} := by
  rw [h.apply_eq_indicator, integral_indicator_const _ (measurableSet_apply_eq_one _), smul_eq_mul,
    mul_one, ofReal_measureReal]

/-- The `L^p` norm on `[0, T]` of a path of the chain is at most the power `1 / p` of the time which
it spends at `1`. For `p = 0` and `p = ∞` the exponent is `0` by convention, and the bound is
`1`. -/
theorem eLpNorm_apply_le (h : IsTwoStateChain n F P X) (p : ℝ≥0∞) (T : ℝ≥0) (ω : Ω) :
    eLpNorm (fun t ↦ X ω t) p (nnvolume.restrict (Iic T)) ≤
      ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal) := by
  rw [h.ofReal_setIntegral, h.apply_eq_indicator]
  simpa only [eNorm_one, one_mul] using
    eLpNorm_indicator_const_le (c := (1 : ℝ)) p (measurableSet_apply_eq_one _).nullMeasurableSet

/-- For `p ≠ 0`, the `L^p` norm on `[0, T]` of a path of the chain which spends a positive time at
`1` is the power `1 / p` of this time. For `p = ∞` it is `1`. -/
theorem eLpNorm_apply (h : IsTwoStateChain n F P X) {p : ℝ≥0∞} (hp : p ≠ 0) {T : ℝ≥0} {ω : Ω}
    (hω : 0 < ∫ t in Iic T, X ω t ∂nnvolume) :
    eLpNorm (fun t ↦ X ω t) p (nnvolume.restrict (Iic T)) =
      ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal) := by
  rw [← ENNReal.ofReal_pos, h.ofReal_setIntegral] at hω
  rw [h.ofReal_setIntegral, h.apply_eq_indicator]
  simpa only [eNorm_one, one_mul] using
    eLpNorm_indicator_const' (c := (1 : ℝ)) (measurableSet_apply_eq_one _).nullMeasurableSet
      hω.ne' hp

/-- For `p ≥ 1`, the `L^p` norm of a path of the drift is at most `|f 1 - f 0|` times
`T^(1 / p) + n U^(1 / p)`, where `U` is the time spent at `1`. -/
theorem eLpNorm_generator_le (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (T : ℝ≥0) (ω : Ω) :
    eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) ≤
      ENNReal.ofReal |f 1 - f 0| * ((T : ℝ≥0∞) ^ (1 / p.toReal) +
        n * ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal)) := by
  have hle (t : ℝ≥0) : ‖generator n f (X ω t)‖ ≤
      ‖(|f 1 - f 0| • ((fun _ ↦ (1 : ℝ)) + (n : ℝ) • fun t ↦ X ω t) : ℝ≥0 → ℝ) t‖ := by
    obtain hx | hx := h.apply_eq_zero_or_one ω t
    · simp [hx]
    · have hn : (n : ℝ) * |f 1 - f 0| ≤ |f 1 - f 0| * (1 + n) := by
        linarith [abs_nonneg (f 1 - f 0)]
      simpa [hx, abs_sub_comm (f 0), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + n)] using hn
  have hm := (continuous_generator n f).comp_stronglyMeasurable
    (X ω).isCadlag.isRightContinuous.stronglyMeasurable
  have hone : eLpNorm (fun _ ↦ (1 : ℝ)) p (nnvolume.restrict (Iic T)) ≤
      (T : ℝ≥0∞) ^ (1 / p.toReal) := by
    simpa using eLpNorm_indicator_const_le (μ := nnvolume.restrict (Iic T)) (c := (1 : ℝ)) p
      nullMeasurableSet_univ
  refine (eLpNorm_mono hm.aestronglyMeasurable hle).trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_abs, Real.eNorm_eq_ofReal_abs]
  gcongr
  refine (eLpNorm_add_le hp).trans (add_le_add hone ?_)
  rw [eLpNorm_const_smul, Real.eNorm_natCast]
  gcongr
  exact h.eLpNorm_apply_le p T ω

/-- For `p ≠ 0`, the `L^p` norm of a path of the drift is at least `n |f 1 - f 0| U^(1 / p)`, where
`U` is the time spent at `1`, assumed to be positive. -/
theorem le_eLpNorm_generator (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) {p : ℝ≥0∞} (hp : p ≠ 0)
    {T : ℝ≥0} {ω : Ω} (hω : 0 < ∫ t in Iic T, X ω t ∂nnvolume) :
    ENNReal.ofReal (n * |f 1 - f 0|) *
        ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal) ≤
      eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) := by
  have hle (t : ℝ≥0) : ‖((n * |f 1 - f 0|) • fun t ↦ X ω t) t‖ ≤ ‖generator n f (X ω t)‖ := by
    obtain hx | hx := h.apply_eq_zero_or_one ω t
    · simp [hx]
    · simp [hx, abs_sub_comm (f 0)]
  have hm := (X ω).isCadlag.isRightContinuous.stronglyMeasurable.const_smul (n * |f 1 - f 0|)
  rw [← h.eLpNorm_apply hp hω, ← Real.eNorm_of_nonneg (by positivity), ← eLpNorm_const_smul]
  exact eLpNorm_mono hm.aestronglyMeasurable hle

/-- If the chain spends a positive time at `1` before time `T`, then it visits `1` before `T`. -/
theorem exists_apply_eq_one (h : IsTwoStateChain n F P X) {T : ℝ≥0} {ω : Ω}
    (hω : 0 < ∫ t in Iic T, X ω t ∂nnvolume) : ∃ t ≤ T, X ω t = 1 := by
  by_contra! hne
  exact hω.ne' (setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
    (h.apply_eq_zero_or_one ω t).resolve_right (hne t ht))

/-- The value of the chain at a fixed time is integrable. -/
theorem integrable_apply (h : IsTwoStateChain n F P X) (t : ℝ≥0) :
    Integrable (fun ω ↦ X ω t) P :=
  have := h.isProbabilityMeasure
  .of_bound (h.measurable_apply t).aestronglyMeasurable 1 (ae_of_all _ (h.norm_apply_le · t))

/-- The mean of the product of the values of the chain at times `s ≤ t`. -/
theorem integral_apply_mul_apply (h : IsTwoStateChain n F P X) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, X ω s * X ω t ∂P = (Real.exp (-((n + 1) * (t - s))) +
      (1 - Real.exp (-((n + 1) * (t - s)))) * (1 / (n + 1))) * ∫ ω, X ω s ∂P := by
  have := h.isProbabilityMeasure
  have hprod : Integrable ((fun ω ↦ X ω s) * fun ω ↦ X ω t) P :=
    (h.integrable_apply t).bdd_mul (h.measurable_apply s).aestronglyMeasurable
      (ae_of_all _ (h.norm_apply_le · s))
  have hpull := condExp_mul_of_stronglyMeasurable_left (h.adapted s).stronglyMeasurable hprod
    (h.integrable_apply t)
  calc ∫ ω, X ω s * X ω t ∂P = ∫ ω, P[(fun ω ↦ X ω s) * fun ω ↦ X ω t | F s] ω ∂P :=
        (integral_condExp (F.le s)).symm
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hpull, h.condExp_ae_eq hst] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]
        obtain hx | hx := h.apply_eq_zero_or_one ω s <;> simp [hx]

/-- The mean of the chain at time `t`. -/
theorem integral_apply (h : IsTwoStateChain n F P X) (t : ℝ≥0) :
    ∫ ω, X ω t ∂P = (1 - Real.exp (-((n + 1) * t))) / (n + 1) := by
  have := h.isProbabilityMeasure
  rw [← integral_condExp (F.le 0), integral_congr_ae (h.condExp_ae_eq (zero_le (a := t)))]
  simp [h.apply_zero, div_eq_mul_inv]

/-- The mean of the chain is at most its equilibrium value `1 / (n + 1)`. -/
theorem integral_apply_le (h : IsTwoStateChain n F P X) (t : ℝ≥0) :
    ∫ ω, X ω t ∂P ≤ 1 / (n + 1) := by
  rw [h.integral_apply]
  gcongr
  linarith [Real.exp_pos (-((n + 1) * t : ℝ))]

/-- The probability that the chain is at `1` at time `t` is `(1 - e^(-(n + 1) t)) / (n + 1)`. -/
theorem measureReal_apply_eq_one (h : IsTwoStateChain n F P X) (t : ℝ≥0) :
    P.real {ω | X ω t = 1} = (1 - Real.exp (-((n + 1) * t))) / (n + 1) := by
  have hm : MeasurableSet {ω | X ω t = 1} := h.measurable_apply t (measurableSet_singleton 1)
  rw [← h.integral_apply t, ← integral_indicator_one hm]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  obtain hx | hx := h.apply_eq_zero_or_one ω t <;> simp [indicator, hx]

/-- The probability that the chain is not at `0` at time `t` is at most `1 / (n + 1)`. -/
theorem measure_apply_ne_zero_le (h : IsTwoStateChain n F P X) (t : ℝ≥0) :
    P {ω | X ω t ≠ 0} ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have := h.isProbabilityMeasure
  have hset : {ω | X ω t ≠ 0} = {ω | X ω t = 1} := by
    ext ω
    obtain hx | hx := h.apply_eq_zero_or_one ω t <;> simp [hx]
  rw [hset, ← ofReal_measureReal, h.measureReal_apply_eq_one, ← h.integral_apply]
  exact ENNReal.ofReal_le_ofReal (h.integral_apply_le t)

/-- For every function `f`, the process `f (X t)` has martingale drift `A f (X t)`, where `A` is the
generator of the chain. -/
theorem hasMartingaleDrift_comp (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) :
    HasMartingaleDrift F P (fun t ω ↦ f (X ω t)) fun t ω ↦ generator n f (X ω t) := by
  have := h.isProbabilityMeasure
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hY : IsStronglyProgressive F fun t ω ↦ f 0 + (f 1 - f 0) * X ω t := fun t ↦
    stronglyMeasurable_const.add ((h.isStronglyProgressive t).const_mul _)
  have hdrift := HasMartingaleDrift.of_condExp_ae_eq (μ := P) hY (n + 1)
    (f 0 + (f 1 - f 0) * (1 / (n + 1))) fun s t hst ↦ ?_
  · simp only [h.comp_eq f]
    convert hdrift using 3 with t ω
    rw [generator_def]
    field_simp
    ring
  · have hadd := condExp_add (integrable_const (f 0)) ((h.integrable_apply t).smul (f 1 - f 0))
      (F s)
    have hsmul := condExp_smul (μ := P) (f 1 - f 0) (fun ω ↦ X ω t) (F s)
    filter_upwards [hadd, hsmul, h.condExp_ae_eq hst] with ω h1 h2 h3
    simp only [Pi.add_def, Pi.smul_def, smul_eq_mul] at h1 h2
    rw [h1, h2, h3, condExp_const (F.le s)]
    ring

/-- The mean of the absolute value of the drift at time `t`. -/
theorem integral_abs_generator (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, |generator n f (X ω t)| ∂P =
      |f 1 - f 0| * (1 + (n - 1) / (n + 1) * (1 - Real.exp (-((n + 1) * t)))) := by
  have := h.isProbabilityMeasure
  have hg (ω : Ω) : |generator n f (X ω t)| = |f 1 - f 0| * (1 + (n - 1) * X ω t) := by
    obtain hx | hx := h.apply_eq_zero_or_one ω t
    · simp [hx]
    · simp [hx, abs_mul, abs_sub_comm (f 0), mul_comm]
  simp only [hg]
  rw [integral_const_mul, integral_add (integrable_const _) ((h.integrable_apply t).const_mul _),
    integral_const_mul, h.integral_apply]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- The mean of the absolute value of the drift is at most `2 |f 1 - f 0|`, at every time and for
every `n`. -/
theorem integral_abs_generator_le (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, |generator n f (X ω t)| ∂P ≤ 2 * |f 1 - f 0| := by
  have he := Real.exp_pos (-((n + 1) * t : ℝ))
  have he1 : Real.exp (-((n + 1) * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hn : ((n : ℝ) - 1) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [h.integral_abs_generator, mul_comm 2]
  gcongr
  nlinarith

/-! ### The time spent at `1` -/

/-- An upper bound for the mean of the product of the values of the chain at any two times, in terms
of their distance. -/
theorem integral_apply_mul_apply_le (h : IsTwoStateChain n F P X) (s t : ℝ≥0) :
    ∫ ω, X ω s * X ω t ∂P ≤
      1 / (n + 1) * (Real.exp (-((n + 1) * |(s : ℝ) - t|)) + 1 / (n + 1)) := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [mul_comm, abs_sub_comm] using this t s (le_of_not_ge hst)
  have hts : 0 ≤ (t - s : ℝ) := sub_nonneg.2 (mod_cast hst)
  have he := Real.exp_pos (-((n + 1) * (t - s) : ℝ))
  have he1 : Real.exp (-((n + 1) * (t - s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [h.integral_apply_mul_apply hst, abs_sub_comm, abs_of_nonneg hts,
    mul_comm]
  have hc : (1 - Real.exp (-((n + 1) * (t - s)))) * (1 / (n + 1)) ≤ 1 / ((n : ℝ) + 1) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  exact mul_le_mul (h.integral_apply_le s) (by gcongr)
    (add_nonneg he.le (mul_nonneg (sub_nonneg.2 he1) (by positivity))) (by positivity)

/-- The chain is jointly integrable in the outcome and in the time in `[0, T]`. -/
theorem integrable_uncurry (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    Integrable (uncurry fun ω t ↦ X ω t) (P.prod (nnvolume.restrict (Iic T))) := by
  have := h.isProbabilityMeasure
  exact .of_bound (h.isStronglyProgressive.stronglyMeasurable_uncurry.comp_measurable
    measurable_swap).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ h.norm_apply_le p.1 p.2)

/-- The mean time spent at `1` before time `T`. -/
theorem integral_setIntegral_eq (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    ∫ ω, ∫ t in Iic T, X ω t ∂nnvolume ∂P =
      ∫ t in Iic T, (1 - Real.exp (-((n + 1) * t))) / (n + 1) ∂nnvolume := by
  have := h.isProbabilityMeasure
  rw [integral_integral_swap (h.integrable_uncurry T)]
  simp only [h.integral_apply]

/-- The mean time spent at `1` before time `T` is at most `T / (n + 1)`. -/
theorem integral_setIntegral_le (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    ∫ ω, ∫ t in Iic T, X ω t ∂nnvolume ∂P ≤ T / (n + 1) := by
  have := h.isProbabilityMeasure
  rw [integral_integral_swap (h.integrable_uncurry T)]
  refine (integral_mono (h.integrable_uncurry T).integral_prod_right (integrable_const _)
    h.integral_apply_le).trans_eq ?_
  simp [measureReal_def, div_eq_mul_inv]

/-- The mean time spent at `1` before time `T` is at least a constant over `n + 1`. The constant
`T - (1 - e^(-T))` is positive for `T > 0`. -/
theorem le_integral_setIntegral (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    (T - (1 - Real.exp (-T))) / (n + 1) ≤ ∫ ω, ∫ t in Iic T, X ω t ∂nnvolume ∂P := by
  have hi (c : ℝ) : IntegrableOn (fun t : ℝ≥0 ↦ (1 - Real.exp (-(c * t))) / (n + 1)) (Iic T)
      nnvolume := by
    rw [← Icc_bot]
    exact Continuous.integrableOn_Icc (by fun_prop)
  have hT : ∫ t in Iic T, (1 - Real.exp (-(1 * t))) / ((n : ℝ) + 1) ∂nnvolume =
      (T - (1 - Real.exp (-T))) / (n + 1) := by
    rw [setIntegral_Iic_nnvolume_comp_coe fun t ↦ (1 - Real.exp (-(1 * t))) / ((n : ℝ) + 1),
      intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [h.integral_setIntegral_eq, ← hT]
  refine setIntegral_mono_on (hi 1) (hi (n + 1)) measurableSet_Iic fun t _ ↦ ?_
  gcongr
  simp

/-- The second moment of the time spent at `1` before time `T` is at most
`T (T + 2) / (n + 1)²`. -/
theorem integral_sq_setIntegral_le (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    ∫ ω, (∫ t in Iic T, X ω t ∂nnvolume) ^ 2 ∂P ≤ T * (T + 2) / (n + 1) ^ 2 := by
  have := h.isProbabilityMeasure
  set ν := nnvolume.restrict (Iic T)
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hu := h.isStronglyProgressive.stronglyMeasurable_uncurry
  have hmul : StronglyMeasurable (uncurry fun (ω : Ω) (p : ℝ≥0 × ℝ≥0) ↦ X ω p.1 * X ω p.2) :=
    (hu.comp_measurable (measurable_snd.fst.prodMk measurable_fst)).mul
      (hu.comp_measurable (measurable_snd.snd.prodMk measurable_fst))
  have hi : Integrable (uncurry fun (ω : Ω) (p : ℝ≥0 × ℝ≥0) ↦ X ω p.1 * X ω p.2)
      (P.prod (ν.prod ν)) := by
    refine .of_bound hmul.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [uncurry_def, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.norm_apply_le _ _)).trans (h.norm_apply_le _ _)
  have hexp : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-((n + 1) * |(p.1 : ℝ) - p.2|)))
      (ν.prod ν) := by
    refine .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hD : ∫ p, Real.exp (-((n + 1) * |(p.1 : ℝ) - p.2|)) ∂ν.prod ν ≤ 2 * T / (n + 1) := by
    have hinner (s : ℝ) := setIntegral_Iic_nnvolume_comp_coe
      (fun u ↦ Real.exp (-((n + 1) * |s - u|))) T
    simp only [integral_prod _ hexp, ν, hinner]
    rw [setIntegral_Iic_nnvolume_comp_coe
      (fun s ↦ ∫ u in (0 : ℝ)..T, Real.exp (-((n + 1) * |s - u|))),
      integral_integral_exp_neg_mul_abs_sub hn T.coe_nonneg]
    gcongr
    have : Real.exp (-((n + 1) * T)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact sub_le_self _ (div_nonneg (sub_nonneg.2 this) (by positivity))
  calc ∫ ω, (∫ t in Iic T, X ω t ∂nnvolume) ^ 2 ∂P
      = ∫ ω, ∫ p, X ω p.1 * X ω p.2 ∂ν.prod ν ∂P := by
        simp only [integral_prod_mul, sq, ν]
    _ = ∫ p, ∫ ω, X ω p.1 * X ω p.2 ∂P ∂ν.prod ν := integral_integral_swap hi
    _ ≤ ∫ p, 1 / (n + 1) * (Real.exp (-((n + 1) * |(p.1 : ℝ) - p.2|)) + 1 / (n + 1)) ∂ν.prod ν :=
        integral_mono hi.integral_prod_right ((hexp.add (integrable_const _)).const_mul _)
          fun p ↦ h.integral_apply_mul_apply_le p.1 p.2
    _ = 1 / (n + 1) * (∫ p, Real.exp (-((n + 1) * |(p.1 : ℝ) - p.2|)) ∂ν.prod ν +
          T * T / (n + 1)) := by
        rw [integral_const_mul, integral_add hexp (integrable_const _)]
        simp [ν, measureReal_def, Measure.prod_apply, div_eq_mul_inv]
    _ ≤ 1 / (n + 1) * (2 * T / (n + 1) + T * T / (n + 1)) := by gcongr
    _ = T * (T + 2) / (n + 1) ^ 2 := by
        field_simp
        ring

/-- With a probability bounded below uniformly in `n`, the chain spends at `1`, before time `T`,
more than half of the lower bound of `IsTwoStateChain.le_integral_setIntegral` for the mean. The
lower bound of the probability is stated without division, and it is positive for `T > 0`. -/
theorem sq_le_mul_measureReal_lt (h : IsTwoStateChain n F P X) (T : ℝ≥0) :
    (T - (1 - Real.exp (-T))) ^ 2 ≤ 4 * T * (T + 2) *
      P.real {ω | (T - (1 - Real.exp (-T))) / (n + 1) / 2 < ∫ t in Iic T, X ω t ∂nnvolume} := by
  have := h.isProbabilityMeasure
  have hn : (0 : ℝ) < n + 1 := by positivity
  set U : Ω → ℝ := fun ω ↦ ∫ t in Iic T, X ω t ∂nnvolume
  set K : ℝ := T - (1 - Real.exp (-T))
  have hK : 0 ≤ K := by linarith [Real.one_sub_le_exp_neg T]
  have hU0 (ω : Ω) : 0 ≤ U ω := integral_nonneg fun t ↦ (h.apply_mem_Icc ω t).1
  have hUT (ω : Ω) : ‖U ω‖ ≤ T := by
    simpa [measureReal_def] using norm_setIntegral_le_of_norm_le_const (μ := nnvolume)
      (s := Iic T) (C := 1) measure_Iic_lt_top fun t _ ↦ h.norm_apply_le ω t
  have hU : MemLp U 2 P :=
    .of_bound (h.integrable_uncurry T).integral_prod_left.aestronglyMeasurable T (ae_of_all _ hUT)
  have hle := h.le_integral_setIntegral T
  have hPZ := one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt (θ := 1 / 2)
    (ae_of_all _ hU0) hU (by simp) (by norm_num) (by norm_num)
  have hsub : P.real {ω | 1 / 2 * ∫ ω, U ω ∂P < U ω} ≤ P.real {ω | K / (n + 1) / 2 < U ω} :=
    measureReal_mono fun ω (hω : _ < _) ↦ (by linarith : K / (n + 1) / 2 < U ω)
  have hall : (1 - 1 / 2 : ℝ) ^ 2 * (K / (n + 1)) ^ 2 ≤
      T * (T + 2) / (n + 1) ^ 2 * P.real {ω | K / (n + 1) / 2 < U ω} := by
    calc _ ≤ (1 - 1 / 2 : ℝ) ^ 2 * (∫ ω, U ω ∂P) ^ 2 := by gcongr
      _ ≤ _ := hPZ
      _ ≤ _ := by
        gcongr
        exact h.integral_sq_setIntegral_le T
  generalize P.real {ω | K / (n + 1) / 2 < U ω} = q at hall ⊢
  field_simp at hall
  linarith

/-! ### The `L^p` norms of the drift -/

/-- For `p ≥ 1`, the mean of the `L^p` norm of the drift on `[0, T]` is at most a constant times
`(n + 1)^(1 - 1 / p)`. For `p = 1` this bound does not depend on `n`. For `p = ∞` it is a constant
times `n + 1`. -/
theorem lintegral_eLpNorm_generator_le (h : IsTwoStateChain n F P X) (f : ℝ → ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (T : ℝ≥0) :
    ∫⁻ ω, eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) ∂P ≤
      ENNReal.ofReal (2 * |f 1 - f 0| * T ^ (1 / p.toReal) * (n + 1) ^ (1 - 1 / p.toReal)) := by
  have := h.isProbabilityMeasure
  have hr := ENNReal.one_sub_one_div_toReal_nonneg hp
  have hU := (h.integrable_uncurry T).integral_prod_left
  simp only [uncurry_apply_pair] at hU
  have hJensen : ∫⁻ ω, ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal) ∂P ≤
      ENNReal.ofReal (T / (n + 1)) ^ (1 / p.toReal) := by
    have hle := ENNReal.lintegral_mul_norm_pow_le (μ := P) (g := 1)
      hU.aestronglyMeasurable.aemeasurable.ennreal_ofReal aemeasurable_const (by positivity)
      hr (add_sub_cancel _ _)
    simp only [Pi.one_apply, ENNReal.one_rpow, mul_one, lintegral_one, measure_univ] at hle
    rw [← ofReal_integral_eq_lintegral_ofReal hU
      (ae_of_all _ fun ω ↦ integral_nonneg fun t ↦ (h.apply_mem_Icc ω t).1)] at hle
    refine hle.trans ?_
    gcongr
    exact h.integral_setIntegral_le T
  have hreal : |f 1 - f 0| * (T ^ (1 / p.toReal) + n * (T / (n + 1) : ℝ) ^ (1 / p.toReal)) ≤
      2 * |f 1 - f 0| * T ^ (1 / p.toReal) * (n + 1) ^ (1 - 1 / p.toReal) := by
    have hc : (1 : ℝ) ≤ (n + 1) ^ (1 - 1 / p.toReal) :=
      Real.one_le_rpow (by simp) hr
    have hc' : n * (T / (n + 1) : ℝ) ^ (1 / p.toReal) ≤
        T ^ (1 / p.toReal) * (n + 1) ^ (1 - 1 / p.toReal) := by
      rw [Real.div_rpow T.coe_nonneg (by positivity), Real.rpow_sub (by positivity),
        Real.rpow_one, mul_div_left_comm]
      gcongr
      simp
    have hT := le_mul_of_one_le_right (Real.rpow_nonneg T.coe_nonneg (1 / p.toReal)) hc
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT hc') (abs_nonneg (f 1 - f 0))]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal |f 1 - f 0| * ((T : ℝ≥0∞) ^ (1 / p.toReal) +
          n * ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal)) ∂P :=
        lintegral_mono (h.eLpNorm_generator_le f hp T)
    _ = ENNReal.ofReal |f 1 - f 0| * ((T : ℝ≥0∞) ^ (1 / p.toReal) +
          n * ∫⁻ ω, ENNReal.ofReal (∫ t in Iic T, X ω t ∂nnvolume) ^ (1 / p.toReal) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ (by simp), lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal |f 1 - f 0| * ((T : ℝ≥0∞) ^ (1 / p.toReal) +
          n * ENNReal.ofReal (T / (n + 1)) ^ (1 / p.toReal)) := by gcongr
    _ = ENNReal.ofReal (|f 1 - f 0| *
          (T ^ (1 / p.toReal) + n * (T / (n + 1) : ℝ) ^ (1 / p.toReal))) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- For `p ≠ 0` and `n ≥ 1`, the mean of the `L^p` norm of the drift on `[0, T]` is at least a
constant times `(n + 1)^(1 - 1 / p)`. The constant is positive for `T > 0` and `f 0 ≠ f 1`. -/
theorem ofReal_le_lintegral_eLpNorm_generator (h : IsTwoStateChain n F P X) (hn : n ≠ 0)
    (f : ℝ → ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) (T : ℝ≥0) :
    ENNReal.ofReal (|f 1 - f 0| / 2 * ((T - (1 - Real.exp (-T))) / 2) ^ (1 / p.toReal) *
      ((T - (1 - Real.exp (-T))) ^ 2 / (4 * T * (T + 2))) * (n + 1) ^ (1 - 1 / p.toReal)) ≤
      ∫⁻ ω, eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) ∂P := by
  have := h.isProbabilityMeasure
  have hPZ := h.sq_le_mul_measureReal_lt T
  set K : ℝ := T - (1 - Real.exp (-T))
  have hK : 0 ≤ K := by linarith [Real.one_sub_le_exp_neg T]
  set A : Set Ω := {ω | K / (n + 1) / 2 < ∫ t in Iic T, X ω t ∂nnvolume}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    h.isStronglyProgressive.stronglyMeasurable_uncurry.integral_prod_left'.measurable
  have hq : K ^ 2 / (4 * T * (T + 2)) ≤ P.real A :=
    div_le_of_le_mul₀ (by positivity) measureReal_nonneg (by linarith)
  have hpt (ω : Ω) (hω : ω ∈ A) :
      ENNReal.ofReal (n * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal)) ≤
        eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) := by
    refine le_trans ?_ (h.le_eLpNorm_generator f hp (lt_of_le_of_lt (by positivity) hω))
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    gcongr
    exact le_of_lt hω
  have hreal : |f 1 - f 0| / 2 * (K / 2) ^ (1 / p.toReal) * (K ^ 2 / (4 * T * (T + 2))) *
      (n + 1) ^ (1 - 1 / p.toReal) ≤
        n * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal) * P.real A := by
    have hn1 : ((n : ℝ) + 1) / 2 ≤ n := by
      linarith [(mod_cast Nat.one_le_iff_ne_zero.2 hn : (1 : ℝ) ≤ n)]
    have hpow : (K / 2) ^ (1 / p.toReal) * (n + 1 : ℝ) ^ (1 - 1 / p.toReal) =
        (n + 1) * (K / (n + 1) / 2) ^ (1 / p.toReal) := by
      rw [div_right_comm K, Real.div_rpow (x := K / 2) (by positivity) (by positivity),
        Real.rpow_sub (by positivity), Real.rpow_one]
      ring
    calc |f 1 - f 0| / 2 * (K / 2) ^ (1 / p.toReal) * (K ^ 2 / (4 * T * (T + 2))) *
          (n + 1) ^ (1 - 1 / p.toReal)
        = (n + 1) / 2 * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal) *
            (K ^ 2 / (4 * T * (T + 2))) := by
          linear_combination |f 1 - f 0| / 2 * (K ^ 2 / (4 * T * (T + 2))) * hpow
      _ ≤ n * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal) * P.real A := by gcongr
  calc _ ≤ ENNReal.ofReal (n * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal) * P.real A) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∫⁻ ω in A, ENNReal.ofReal (n * |f 1 - f 0| * (K / (n + 1) / 2) ^ (1 / p.toReal)) ∂P := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
    _ ≤ ∫⁻ ω in A, eLpNorm (fun t ↦ generator n f (X ω t)) p (nnvolume.restrict (Iic T)) ∂P :=
        setLIntegral_mono' hA hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

end IsTwoStateChain

/-! ### The laws of the chains -/

section Family

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
  {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Cadlag ℝ}

/-- The finite-dimensional laws of the chains converge to those of the zero process. -/
theorem tendstoInDistribution_finsetRestrict_zero [∀ n, IsProbabilityMeasure (P n)]
    (h : ∀ n, IsTwoStateChain n (F n) (P n) (X n)) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    (P' : Measure Ω') [IsProbabilityMeasure P'] (J : Finset ℝ≥0) :
    TendstoInDistribution (fun n ω (t : J) ↦ X n ω t) atTop (fun _ _ ↦ 0) P P' := by
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hcoord (t : J) : TendstoInProbability P (fun n ω ↦ X n ω t) atTop 0 :=
    tendstoInProbability_iff_dist.2 fun ε hε ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
        fun n ↦ (measure_mono fun ω hω ↦ dist_pos.1 (hε.trans_le hω)).trans
          ((h n).measure_apply_ne_zero_le t)
  have hJ : TendstoInProbability P (fun n ω (t : J) ↦ X n ω t) atTop fun _ ↦ 0 :=
    tendstoInProbability_pi_iff.2 hcoord
  refine .of_tendstoInProbability_dist (X := fun _ _ _ ↦ 0)
    (fun n ↦ (measurable_pi_iff.2 fun t : J ↦ (h n).measurable_apply t).aemeasurable) .const_const
    (tendstoInProbability_iff_dist.2 ?_)
  simpa only [Real.dist_eq, sub_zero, abs_dist] using tendstoInProbability_iff_dist.1 hJ

/-- The laws of the chains are not tight for the J1 topology. Otherwise the chains would converge in
law to the zero path, and their maxima on `[0, 1]` would converge to `0` in probability. -/
theorem not_isTightMeasureSet_map (h : ∀ n, IsTwoStateChain n (F n) (P n) (X n)) :
    ¬IsTightMeasureSet (range fun n ↦ (P n).map (X n)) := fun htight ↦ by
  have (n : ℕ) := (h n).isProbabilityMeasure
  have hlim : TendstoInDistribution X atTop (fun _ ↦ const 0) P (Measure.dirac ()) :=
    tendstoInDistribution_of_isTight htight dense_univ fun J _ ↦ by
      simpa using tendstoInDistribution_finsetRestrict_zero h (Measure.dirac ()) J
  have hsup := (hlim.cadlag_runningSup_apply (t := 1) (ae_of_all _ fun _ ↦ by
    simpa using continuousAt_const)).tendsto_measure_preimage_of_null_frontier (s := Ici 1)
      (by simp)
  simp only [runningSup_const, Cadlag.const_apply, preimage_const, mem_Ici, not_le.2 zero_lt_one,
    ite_false, measure_empty] at hsup
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsup
  have hle (n : ℕ) : Real.exp (-1) ^ 2 / 12 ≤
      ((P n) ((fun ω ↦ (X n ω).runningSup 1) ⁻¹' Ici 1)).toReal := by
    have hPZ := (h n).sq_le_mul_measureReal_lt 1
    simp only [NNReal.coe_one, sub_sub_cancel] at hPZ
    have hmono : (P n).real {ω | Real.exp (-1) / (n + 1) / 2 < ∫ t in Iic 1, X n ω t ∂nnvolume} ≤
        (P n).real ((fun ω ↦ (X n ω).runningSup 1) ⁻¹' Ici 1) :=
      measureReal_mono fun ω hω ↦ by
        obtain ⟨t, ht, hx⟩ := (h n).exists_apply_eq_one (lt_trans (by positivity) hω)
        exact hx.ge.trans ((X n ω).le_runningSup ht)
    rw [← measureReal_def]
    linarith
  have hlim0 := ge_of_tendsto' hreal hle
  rw [ENNReal.toReal_zero] at hlim0
  exact hlim0.not_gt (by positivity)

/-- For every function `f` with `f 0 ≠ f 1`, the laws of the paths `f (X_n)` are not tight for the
J1 topology, since the path of the chain is an affine function of the path of `f (X_n)`. -/
theorem not_isTightMeasureSet_map_comp (h : ∀ n, IsTwoStateChain n (F n) (P n) (X n)) {f : ℝ → ℝ}
    (h01 : f 0 ≠ f 1) :
    ¬IsTightMeasureSet (range fun n ↦ (P n).map fun ω ↦ Cadlag.map f (X n ω)) := by
  intro htight
  let a (x : ℝ) : ℝ := f 0 + (f 1 - f 0) * x
  let g (y : ℝ) : ℝ := (y - f 0) / (f 1 - f 0)
  have ha : Continuous a := by fun_prop
  have hg : Continuous g := by fun_prop
  have hX (n : ℕ) : Measurable (X n) := measurable_iff_eval.2 (h n).measurable_apply
  have hfa (n : ℕ) (ω : Ω n) : Cadlag.map f (X n ω) = Cadlag.map a (X n ω) := by
    rw [map_eq_ofFun, map_eq_ofFun]
    exact congrArg ofFun (funext ((h n).comp_eq f ω))
  have hga (n : ℕ) (ω : Ω n) : Cadlag.map g (Cadlag.map a (X n ω)) = X n ω := by
    ext t
    rw [map_apply _ hg, map_apply _ ha]
    simp [g, a, mul_div_cancel_left₀ _ (sub_ne_zero.2 h01.symm)]
  have hmap (n : ℕ) :
      ((P n).map fun ω ↦ Cadlag.map f (X n ω)).map (Cadlag.map g) = (P n).map (X n) := by
    simp only [hfa]
    refine (Measure.map_map hg.cadlagMap.measurable
      (ha.cadlagMap.measurable.comp (hX n))).trans ?_
    exact congrArg (Measure.map · (P n)) (funext (hga n))
  have hrange := htight.map hg.cadlagMap
  rw [← range_comp] at hrange
  exact not_isTightMeasureSet_map h (by simpa only [comp_def, hmap] using hrange)

-- The exponent `p = 1` does not suffice in the tightness theorem: for every bounded continuous
-- function `f` with `f 0 ≠ f 1`, the processes `f (X n)` have martingale drifts whose `L¹` norms on
-- `[0, T]` have means bounded in `n`, and so do the processes `f (X n) ^ 2`, but the laws of the
-- paths `f (X n)` are not tight.
example (h : ∀ n, IsTwoStateChain n (F n) (P n) (X n)) (f : ℝ →ᵇ ℝ) (h01 : f 0 ≠ f 1) :
    (∀ g ∈ ({f, f ^ 2} : Set (ℝ →ᵇ ℝ)), ∀ n,
      HasMartingaleDrift (F n) (P n) (fun t ω ↦ g (X n ω t)) (fun t ω ↦ generator n g (X n ω t)) ∧
      ∀ T : ℝ≥0, ∫⁻ ω, eLpNorm (fun t ↦ generator n g (X n ω t)) 1 (nnvolume.restrict (Iic T))
        ∂P n ≤ ENNReal.ofReal (2 * |g 1 - g 0| * T)) ∧
      ¬IsTightMeasureSet (range fun n ↦ (P n).map fun ω ↦ Cadlag.map f (X n ω)) :=
  ⟨fun g _ n ↦ ⟨(h n).hasMartingaleDrift_comp g, fun T ↦ by
    simpa using (h n).lintegral_eLpNorm_generator_le g le_rfl T⟩,
    not_isTightMeasureSet_map_comp h h01⟩

end Family

end TauCeti.Examples.TwoStateChain
