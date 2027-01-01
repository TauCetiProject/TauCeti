/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Kernel.Composition.Power
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Doeblin's theorem

Let `P` be a Markov kernel on a measurable space `E` such that `α ν ≤ P x` for every `x`, where
`0 < α` and `ν` is a probability measure. Then `P` has exactly one invariant probability
measure `π`, and for every probability measure `μ`, every `n` and every measurable set `A`,
`|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`.

The proof uses two general facts about measures. First, if two probability measures differ by at
most `ε` on every measurable set, then the integrals of a measurable function
with values in `[0, M]`
differ by at most `M * ε`. Second, a sequence of probability measures that is Cauchy uniformly
over measurable sets converges, uniformly over measurable sets, to a probability measure. Under
the minorization, applying `P` contracts the oscillation of a bounded measurable function by the
factor `1 - α`, so the laws `Pⁿ x` form such a Cauchy sequence.

## References

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorem 1.2.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- If two probability measures differ by at most `ε` on every measurable set, then the integrals
of a measurable function with values in `[0, M]` differ by at most `M * ε`. -/
theorem abs_integral_sub_le_of_forall_abs_measureReal_sub_le {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) {f : E → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * ε := by
  have hmass : μ univ = ν univ := by simp
  have htv : tvDist μ ν ≤ 2 * ε :=
    (tvDist_le_two_mul_iff hmass).2 fun A hA ↦ by linarith [(abs_le.1 (h A hA)).2]
  have hmem : ∀ x, f x ∈ Icc 0 M := fun x ↦ ⟨hf0 x, hfM x⟩
  refine (abs_integral_sub_integral_le_mul_tvDist_div_two hmass hf.aestronglyMeasurable
    hf.aestronglyMeasurable (ae_of_all _ hmem) (ae_of_all _ hmem)).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith) hM

/-- A sequence of probability measures that is Cauchy uniformly over all measurable sets
converges, uniformly over all measurable sets, to a probability measure. -/
theorem exists_isProbabilityMeasure_forall_abs_measureReal_sub_le {μ : ℕ → Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n m, n ≤ m → ∀ A, MeasurableSet A → |(μ n).real A - (μ m).real A| ≤ ε n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      ∀ n, ∀ A, MeasurableSet A → |(μ n).real A - π.real A| ≤ ε n := by
  have : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have hb : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
    simpa using hε.const_mul 2
  obtain ⟨π, hπ, hle⟩ := exists_isFiniteMeasure_forall_tvDist_le (μ := μ)
    (b := fun n ↦ 2 * ε n)
    (fun n m hnm ↦ (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ by
      linarith [(abs_le.1 (hc n m hnm A hA)).2]) hb
  have htend : Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg) hle hb
  have := isProbabilityMeasure_of_tendsto_tvDist htend
  refine ⟨π, this, fun n A _ ↦ ?_⟩
  have := abs_measureReal_sub_le_tvDist_div_two (μ := μ n) (ν := π) (by simp) A
  linarith [hle n]

end MeasureTheory

namespace ProbabilityTheory

open Kernel

variable {E : Type*} [MeasurableSpace E]

/-- Averaging a function that differs from a constant by at most an integrable weight. -/
theorem abs_sub_integral_le_integral_of_forall {μ : Measure E} [IsProbabilityMeasure μ]
    {g w : E → ℝ} {a : ℝ} (hg : Integrable g μ) (hw : Integrable w μ)
    (hgw : ∀ y, |a - g y| ≤ w y) : |a - ∫ y, g y ∂μ| ≤ ∫ y, w y ∂μ := by
  have hc : ∫ _y, a ∂μ = a := by simp
  calc |a - ∫ y, g y ∂μ| = |∫ y, (a - g y) ∂μ| := by
        rw [integral_sub (integrable_const a) hg, hc]
    _ ≤ ∫ y, |a - g y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, w y ∂μ := integral_mono ((integrable_const a).sub hg).abs hw hgw

/-- A real sequence whose distance to a constant is bounded by a null sequence converges
to that constant. -/
private theorem tendsto_of_abs_sub_le_of_tendsto_zero {u ε : ℕ → ℝ} {a : ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hu : ∀ n, |u n - a| ≤ ε n) : Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by simpa [Real.dist_eq] using hu n) hε

/-- The transition probability of a measurable set under a Markov kernel is integrable for every
finite measure. -/
theorem Kernel.integrable_measureReal (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E)
    [IsFiniteMeasure μ] {A : Set E} (hA : MeasurableSet A) :
    Integrable (fun y ↦ (κ y).real A) μ :=
  Integrable.of_mem_Icc 0 1 (κ.measurable_coe hA).ennreal_toReal.aemeasurable
    (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)

private theorem tendsto_measure_of_real {μ : ℕ → Measure E} {π : Measure E}
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure π] {A : Set E}
    (h : Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (π.real A))) :
    Tendsto (fun n ↦ μ n A) atTop (𝓝 (π A)) :=
  (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 h

/-- A probability measure to which the iterates of a Markov kernel from one state converge
uniformly over measurable sets is invariant. -/
theorem Kernel.invariant_of_forall_abs_pow_apply_real_sub_le (P : Kernel E E) [IsMarkovKernel P]
    {x : E} {π : Measure E} [IsProbabilityMeasure π] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hπ : ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x).real A - π.real A| ≤ ε n) :
    P.Invariant π := by
  refine P.invariant_of_tendsto_pow_apply
    (fun A hA ↦ tendsto_measure_of_real
      (tendsto_of_abs_sub_le_of_tendsto_zero hε fun n ↦ hπ n A hA)) (fun A hA ↦ ?_)
  have hreal : Tendsto (fun n ↦ ∫ y, (P y).real A ∂((P ^ n) x)) atTop
      (𝓝 (∫ y, (P y).real A ∂π)) := by
    refine tendsto_of_abs_sub_le_of_tendsto_zero hε fun n ↦ ?_
    refine (abs_integral_sub_le_of_forall_abs_measureReal_sub_le (μ := (P ^ n) x)
      (ν := π) (M := 1) zero_le_one (hπ n)
      (P.measurable_coe hA).ennreal_toReal (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_le_one)).trans_eq (one_mul _)
  have hconv (μ : Measure E) :
      (∫⁻ y, P y A ∂μ).toReal = ∫ y, (P y).real A ∂μ := by
    rw [← Measure.bind_apply hA P.aemeasurable, ← measureReal_def]
    exact Measure.bind_apply_real P.aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)
  have hfin (μ : Measure E) [IsProbabilityMeasure μ] : ∫⁻ y, P y A ∂μ ≠ ∞ := by
    rw [← Measure.bind_apply hA P.aemeasurable]
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    calc (μ.bind P) A ≤ (μ.bind P) univ := measure_mono (subset_univ _)
      _ = 1 := by simp [Measure.bind_apply MeasurableSet.univ P.aemeasurable]
  refine (ENNReal.tendsto_toReal_iff (fun n ↦ hfin _) (hfin π)).1 ?_
  simpa only [hconv] using hreal

private theorem le_one_of_forall_ofReal_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) : α ≤ 1 := by
  obtain ⟨x⟩ : Nonempty E := nonempty_of_isProbabilityMeasure ν
  have h := hmin x univ
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  rcases le_or_gt α 0 with hα | hα
  · linarith
  · have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
    simpa [ENNReal.toReal_ofReal hα.le] using h'

/-- A minorization passes to integrals of nonnegative functions, and makes such a function
integrable for the smaller measure when it is integrable for the larger one. -/
theorem mul_integral_le_integral_of_smul_le {μ ν : Measure E}
    {α : ℝ} (hα : 0 < α) (hle : ENNReal.ofReal α • ν ≤ μ) {g : E → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) :
    Integrable g ν ∧ α * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ := by
  refine ⟨(integrable_smul_measure (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top).1
    (hgi.mono_measure hle), ?_⟩
  have := integral_mono_measure hle (ae_of_all _ hg0) hgi
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hα.le, smul_eq_mul] at this

/-- The minorization step, without subtracting measures: if `α ν ≤ P x` and `|φ| ≤ w`, then
`|∫ φ ∂(P x) - α ∫ φ ∂ν| ≤ ∫ w ∂(P x) - α ∫ w ∂ν`. -/
theorem abs_integral_sub_mul_integral_le_of_minorization (P : Kernel E E)
    {ν : Measure E} {α : ℝ} (hα : 0 < α) {x : E} (hmin : ENNReal.ofReal α • ν ≤ P x)
    {φ w : E → ℝ} (hφ : Measurable φ) (habs : ∀ y, |φ y| ≤ w y)
    (hwi : Integrable w (P x)) :
    |∫ y, φ y ∂(P x) - α * ∫ y, φ y ∂ν| ≤ ∫ y, w y ∂(P x) - α * ∫ y, w y ∂ν := by
  have hφi : Integrable φ (P x) :=
    hwi.mono' hφ.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact habs y)
  have hsub_i : Integrable (fun y ↦ w y - φ y) (P x) := hwi.sub hφi
  have hadd_i : Integrable (fun y ↦ w y + φ y) (P x) := hwi.add hφi
  obtain ⟨hsub_ν, hsub⟩ := mul_integral_le_integral_of_smul_le hα hmin
    (fun y ↦ by
      linarith [neg_abs_le (φ y), le_abs_self (φ y), habs y]) hsub_i
  obtain ⟨hadd_ν, hadd⟩ := mul_integral_le_integral_of_smul_le hα hmin
    (fun y ↦ by
      linarith [neg_abs_le (φ y), le_abs_self (φ y), habs y]) hadd_i
  have hφν : Integrable φ ν := by
    have := (hadd_ν.sub hsub_ν).div_const 2
    refine this.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hwν : Integrable w ν := by
    have := (hadd_ν.add hsub_ν).div_const 2
    refine this.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  rw [integral_sub hwi hφi, integral_sub hwν hφν] at hsub
  rw [integral_add hwi hφi, integral_add hwν hφν] at hadd
  rw [abs_le]
  constructor <;> nlinarith

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Under Doeblin's minorization, one step of the kernel contracts the oscillation of a bounded
measurable function by the factor `1 - α`. -/
theorem abs_integral_sub_integral_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {φ : E → ℝ} (hφ : Measurable φ) {K : ℝ}
    (hK : ∀ y, |φ y| ≤ K) (x x' : E) :
    |∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x')| ≤
      (1 - α) * (sSup (range φ) - sInf (range φ)) := by
  have : Nonempty E := ⟨x⟩
  have hbddA : BddAbove (range φ) := ⟨K, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hK y)⟩
  have hbddB : BddBelow (range φ) :=
    ⟨-K, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hK y)).1⟩
  set lo := sInf (range φ)
  set hi := sSup (range φ)
  have hlo : ∀ y, lo ≤ φ y := fun y ↦ csInf_le hbddB (mem_range_self y)
  have hhi : ∀ y, φ y ≤ hi := fun y ↦ le_csSup hbddA (mem_range_self y)
  set c := (hi + lo) / 2
  set w := (hi - lo) / 2
  have habs : ∀ y, |φ y - c| ≤ w := fun y ↦ by
    rw [abs_le]; simp only [c, w]; constructor <;> linarith [hlo y, hhi y]
  have hφc : Measurable fun y ↦ φ y - c := hφ.sub measurable_const
  have key : ∀ z, |∫ y, (φ y - c) ∂(P z) - α * ∫ y, (φ y - c) ∂ν| ≤ w - α * w := by
    intro z
    have h := abs_integral_sub_mul_integral_le_of_minorization P hα (hmin z) hφc
      habs (integrable_const w)
    simpa [integral_const, probReal_univ, smul_eq_mul] using h
  have hshift : ∀ z, ∫ y, (φ y - c) ∂(P z) = ∫ y, φ y ∂(P z) - c := by
    intro z
    have hφi : Integrable φ (P z) :=
      Integrable.of_bound hφ.aestronglyMeasurable K (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hK y)
    rw [integral_sub hφi (integrable_const c), integral_const, probReal_univ, one_smul]
  have h1 := key x
  have h2 := key x'
  rw [hshift] at h1 h2
  have e1 : ∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x') =
      (∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν) -
        (∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν) := by ring
  rw [e1]
  calc |(∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν) -
        (∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν)|
      ≤ |∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν| +
        |∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν| := abs_sub _ _
    _ ≤ (w - α * w) + (w - α * w) := add_le_add h1 h2
    _ = (1 - α) * (hi - lo) := by ring

/-- The oscillation bound for the `n`-step transition probabilities of a measurable set. -/
theorem abs_pow_apply_real_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A) (n : ℕ)
    (x x' : E) :
    |((P ^ n) x).real A - ((P ^ n) x').real A| ≤ (1 - α) ^ n := by
  induction n generalizing x x' with
  | zero =>
    rw [pow_zero, Kernel.one_apply, Kernel.one_apply]
    have h1 : (Measure.dirac x).real A ≤ 1 := measureReal_le_one
    have h2 : (Measure.dirac x').real A ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ (Measure.dirac x).real A := measureReal_nonneg
    have h4 : 0 ≤ (Measure.dirac x').real A := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    let φ : E → ℝ := fun y ↦ ((P ^ n) y).real A
    have hφ : Measurable φ := (Kernel.measurable_coe _ hA).ennreal_toReal
    have hK : ∀ y, |φ y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hosc : sSup (range φ) - sInf (range φ) ≤ (1 - α) ^ n := by
      have : Nonempty E := ⟨x⟩
      have hne : (range φ).Nonempty := range_nonempty φ
      have hup : sSup (range φ) - sInf (range φ) ≤ (1 - α) ^ n := by
        refine sub_le_iff_le_add.2 ?_
        refine csSup_le hne ?_
        rintro _ ⟨y, rfl⟩
        have : ∀ y', φ y - (1 - α) ^ n ≤ φ y' := fun y' ↦ by
          have := abs_le.1 (ih y y')
          linarith
        have hle : φ y - (1 - α) ^ n ≤ sInf (range φ) :=
          le_csInf hne (by rintro _ ⟨y', rfl⟩; exact this y')
        linarith
      exact hup
    have hstep := abs_integral_sub_integral_le_of_forall_smul_le P hα hmin hφ hK x x'
    simp only [φ] at hstep
    have hstepreal (z : E) :
        ((P ^ (n + 1)) z).real A = ∫ y, ((P ^ n) y).real A ∂(P z) := by
      rw [pow_succ, Kernel.mul_def, Kernel.comp_apply,
        Measure.bind_apply_real (P ^ n).aemeasurable hA
          (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
    rw [hstepreal x, hstepreal x']
    calc |∫ y, ((P ^ n) y).real A ∂P x - ∫ y, ((P ^ n) y).real A ∂P x'|
        ≤ (1 - α) * (sSup (range φ) - sInf (range φ)) := hstep
      _ ≤ (1 - α) * (1 - α) ^ n :=
          mul_le_mul_of_nonneg_left hosc
            (sub_nonneg.2 (le_one_of_forall_ofReal_smul_le P hmin))
      _ = (1 - α) ^ (n + 1) := by ring


/-- The laws `Pⁿ x₀` are Cauchy uniformly over measurable sets, at rate `(1 - α)ⁿ`. -/
theorem abs_pow_apply_real_sub_pow_add_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A) (n k : ℕ)
    (x₀ : E) :
    |((P ^ n) x₀).real A - ((P ^ (n + k)) x₀).real A| ≤ (1 - α) ^ n := by
  rw [Kernel.pow_add, Kernel.comp_apply,
    Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have hb := abs_sub_integral_le_integral_of_forall (μ := (P ^ k) x₀)
    (a := ((P ^ n) x₀).real A) (Kernel.integrable_measureReal (P ^ n) _ hA)
    (integrable_const ((1 - α) ^ n))
    (fun y ↦ abs_pow_apply_real_sub_le_of_forall_smul_le P hα hmin hA n x₀ y)
  simpa using hb

/-- Under Doeblin's minorization, the `n`-step law of every starting point is within
`(1 - α)ⁿ` of the invariant probability on every measurable set. -/
theorem abs_pow_apply_real_sub_invariant_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {A : Set E} (hA : MeasurableSet A) (n : ℕ) (x : E) :
    |((P ^ n) x).real A - π.real A| ≤ (1 - α) ^ n := by
  have hπpow : π.real A = ∫ z, ((P ^ n) z).real A ∂π := by
    rw [← Measure.bind_apply_real (P ^ n).aemeasurable hA
      (ae_of_all _ fun _ ↦ measure_ne_top _ _), hπ.pow_comp n]
  rw [hπpow]
  have hb := abs_sub_integral_le_integral_of_forall (μ := π) (a := ((P ^ n) x).real A)
    (Kernel.integrable_measureReal (P ^ n) _ hA) (integrable_const ((1 - α) ^ n))
    (fun z ↦ abs_pow_apply_real_sub_le_of_forall_smul_le P hα hmin hA n x z)
  simpa using hb

/-- **Doeblin's theorem**, existence and uniqueness: a Markov kernel minorized everywhere by
`α ν`, with `0 < α` and `ν` a probability measure, has exactly one invariant probability. -/
theorem existsUnique_invariant_probability_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  obtain ⟨x₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure ν
  have hgeom : Tendsto (fun n : ℕ ↦ (1 - α) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (le_one_of_forall_ofReal_smul_le P hmin)) (by linarith)
  obtain ⟨π, hπprob, hπ⟩ := exists_isProbabilityMeasure_forall_abs_measureReal_sub_le
    (μ := fun n ↦ (P ^ n) x₀) (fun n ↦ IsMarkovKernel.pow P n |>.isProbabilityMeasure x₀) hgeom
    (fun n m hnm A hA ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact abs_pow_apply_real_sub_pow_add_le P hα hmin hA n k x₀)
  have := hπprob
  have hinv := P.invariant_of_forall_abs_pow_apply_real_sub_le hgeom hπ
  refine ⟨π, ⟨hπprob, hinv⟩, ?_⟩
  rintro π' ⟨hπ'prob, hπ'inv⟩
  suffices hsuf : π' = π' univ • π by
    simpa using hsuf
  refine Kernel.Invariant.eq_smul_of_tendsto_pow_apply hπ'inv (bound := fun _ ↦ 1)
    (fun n ↦ ae_of_all _ fun x ↦ by simp) (by simp)
    (fun A hA ↦ ae_of_all _ fun x ↦ tendsto_measure_of_real
      (tendsto_of_abs_sub_le_of_tendsto_zero hgeom fun n ↦
        abs_pow_apply_real_sub_invariant_le P hα hmin hinv hA n x))

/-- **Doeblin's theorem**, geometric convergence: for every invariant probability `π` and every
probability measure `μ`, every `n`
and every measurable set `A`, `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`. -/
theorem abs_pow_comp_measureReal_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) {A : Set E}
    (hA : MeasurableSet A) :
    |((P ^ n) ∘ₘ μ).real A - π.real A| ≤ (1 - α) ^ n := by
  rw [abs_sub_comm]
  -- Composition of a measure with a kernel is the bind of the kernel.
  change |π.real A - (μ.bind (P ^ n)).real A| ≤ _
  rw [Measure.bind_apply_real (P ^ n).aemeasurable hA
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have hb := abs_sub_integral_le_integral_of_forall (μ := μ) (a := π.real A)
    (Kernel.integrable_measureReal (P ^ n) _ hA) (integrable_const ((1 - α) ^ n))
    (fun x ↦ by
      rw [abs_sub_comm]
      exact abs_pow_apply_real_sub_invariant_le P hα hmin hπ hA n x)
  simpa using hb

/-- **Doeblin's theorem**, geometric convergence in total variation: for every invariant
probability `π` and every probability measure `μ`, every `n` satisfies
`tvDist (μ Pⁿ) π ≤ 2 * (1 - α)ⁿ`. -/
theorem tvDist_pow_comp_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    tvDist ((P ^ n) ∘ₘ μ) π ≤ 2 * (1 - α) ^ n := by
  have hmass : ((P ^ n) ∘ₘ μ) univ = π univ := by
    simp [Measure.bind_apply MeasurableSet.univ (P ^ n).aemeasurable]
  exact (tvDist_le_two_mul_iff hmass).2 fun A hA ↦ by
    linarith [(abs_le.1 (abs_pow_comp_measureReal_sub_le_of_forall_smul_le P hα hmin hπ μ n
      hA)).2]

end ProbabilityTheory
