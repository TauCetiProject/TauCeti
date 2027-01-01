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
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.MeasureTheory.Measure.Smul
import Mathlib.Probability.Kernel.Integral
import TauCeti.Probability.Kernel.Composition.TotalVariation
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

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
  109–117, Theorem 1.2 (Harris’s theorem). Uniform minorization is its special case
  `V = 0`. The explicit rate `(1 - α)ⁿ` is proved directly here.
-/

public section

open MeasureTheory Set Filter Topology
open ProbabilityTheory.Kernel
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a Markov kernel with a common minorant `α ν` where `α ≥ 0` and `ν` is a probability
measure, two rows are at total variation distance at most twice `1 - α`. -/
theorem Kernel.tvDist_div_two_le_of_forall_smul_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (x x' : X) :
    tvDist (P x) (P x') / 2 ≤ 1 - α := by
  have h := tvDist_le_of_le_of_le (hmin x) (hmin x')
  simp only [measureReal_ennreal_smul_apply, probReal_univ, ENNReal.toReal_ofReal hα,
    mul_one] at h
  linarith

/-- For a Markov kernel with a common minorant `α ν` where `α ≥ 0` and `ν` is a probability
measure, row integrals of a measurable function whose pairwise differences are bounded above
by `D` differ by at most `(1 - α) * D`. -/
theorem Kernel.abs_integral_sub_integral_le_of_forall_smul_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {φ : Y → ℝ} (hφ : Measurable φ)
    {D : ℝ} (hD : ∀ y y', φ y - φ y' ≤ D) (x x' : X) :
    |∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x')| ≤ (1 - α) * D := by
  obtain ⟨z⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hD0 : 0 ≤ D := by simpa only [sub_self] using hD z z
  calc |∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x')|
      ≤ D * (tvDist (P x) (P x') / 2) :=
        abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le (by simp)
          hφ.aestronglyMeasurable hφ.aestronglyMeasurable hD
    _ ≤ D * (1 - α) :=
        mul_le_mul_of_nonneg_left (P.tvDist_div_two_le_of_forall_smul_le hα hmin x x') hD0
    _ = (1 - α) * D := mul_comm _ _

/-- Under Doeblin's minorization `α ν ≤ P x` for all `x`, where `0 ≤ α` and `ν` is a probability
measure, `|Pⁿ(x, A) - Pⁿ(x', A)| ≤ (1 - α)ⁿ` for every measurable set `A`. -/
theorem Kernel.abs_pow_apply_real_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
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
    have hstepreal (z : E) :
        ((P ^ (n + 1)) z).real A = ∫ y, ((P ^ n) y).real A ∂(P z) := by
      rw [pow_succ, Kernel.mul_def, Kernel.comp_apply,
        Measure.bind_apply_real (P ^ n).aemeasurable hA
          (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
    rw [hstepreal x, hstepreal x']
    calc |∫ y, φ y ∂P x - ∫ y, φ y ∂P x'|
        ≤ (1 - α) * (1 - α) ^ n :=
          P.abs_integral_sub_integral_le_of_forall_smul_le hα hmin hφ
            (fun y y' ↦ (le_abs_self _).trans (ih y y')) x x'
      _ = (1 - α) ^ (n + 1) := by ring

/-- Under uniform minorization, the `n`-step laws of any two initial probabilities differ
on every measurable set by at most `(1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (μ μ' : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) {A : Set E}
    (hA : MeasurableSet A) :
    |((P ^ n) ∘ₘ μ).real A - ((P ^ n) ∘ₘ μ').real A| ≤ (1 - α) ^ n := by
  rw [Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _),
    Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  rw [abs_sub_comm]
  have hg (m : Measure E) [IsProbabilityMeasure m] :
      Integrable (fun y ↦ ((P ^ n) y).real A) m := Kernel.IsMarkovKernel.integrable _ (P ^ n) hA
  have hb (x : E) : |((P ^ n) x).real A - ∫ y, ((P ^ n) y).real A ∂μ'| ≤ (1 - α) ^ n := by
    simpa [Real.norm_eq_abs] using
      norm_sub_integral_le_integral_of_ae_le (hg μ').aestronglyMeasurable
        (integrable_const ((1 - α) ^ n))
        (a := ((P ^ n) x).real A) (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_eq_abs] using P.abs_pow_apply_real_sub_le_of_forall_smul_le
            hα hmin hA n x y)
  simpa [Real.norm_eq_abs] using
    norm_sub_integral_le_integral_of_ae_le (hg μ).aestronglyMeasurable
      (integrable_const ((1 - α) ^ n))
      (a := ∫ y, ((P ^ n) y).real A ∂μ') (ae_of_all _ fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_sub_comm] using hb x)

/-- Under Doeblin's minorization `α ν ≤ P x` for all `x`, the laws `Pⁿ x₀` satisfy
`|Pⁿ(x₀, A) - Pⁿ⁺ᵏ(x₀, A)| ≤ (1 - α)ⁿ` on each measurable set `A`. -/
theorem Kernel.abs_pow_apply_real_sub_pow_add_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A) (n k : ℕ)
    (x₀ : E) :
    |((P ^ n) x₀).real A - ((P ^ (n + k)) x₀).real A| ≤ (1 - α) ^ n := by
  have hb := P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
    hα hmin (Measure.dirac x₀) ((P ^ k) x₀) n hA
  rw [Kernel.pow_add, Kernel.comp_apply]
  -- Integration of a kernel against a measure is its bind with that measure.
  change |((P ^ n) x₀).real A - ((P ^ n) ∘ₘ (P ^ k) x₀).real A| ≤ _
  simpa only [Measure.dirac_bind (P ^ n).measurable] using hb

/-- Under Doeblin's minorization, the `n`-step law of every starting point is within
`(1 - α)ⁿ` of the invariant probability on every measurable set. -/
theorem Kernel.abs_pow_apply_real_sub_invariant_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {A : Set E} (hA : MeasurableSet A) (n : ℕ) (x : E) :
    |((P ^ n) x).real A - π.real A| ≤ (1 - α) ^ n := by
  simpa only [Measure.dirac_bind (P ^ n).measurable, hπ.pow_comp n] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
      hα hmin (Measure.dirac x) π n hA

/-- **Doeblin's theorem**, existence and uniqueness: a Markov kernel minorized everywhere by
`α ν`, with `0 < α` and `ν` a probability measure, has exactly one invariant probability. -/
theorem Kernel.existsUnique_invariant_probability_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  obtain ⟨x₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure ν
  have hgeom : Tendsto (fun n : ℕ ↦ (1 - α) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (ENNReal.ofReal_le_one.mp (le_one_of_smul_le (hmin x₀)))) (by linarith)
  obtain ⟨π, hπprob, hinv, _⟩ := P.exists_invariant_probability_of_forall_abs_pow_apply_real_sub_le
    (x := x₀) hgeom (fun n k A hA ↦ abs_pow_apply_real_sub_pow_add_le_of_forall_smul_le
      P hα.le hmin hA n k x₀)
  have := hπprob
  refine ⟨π, ⟨hπprob, hinv⟩, ?_⟩
  rintro π' ⟨hπ'prob, hπ'inv⟩
  have := hπ'prob
  suffices h : π' = π' univ • π by simpa using h
  refine Kernel.Invariant.eq_smul_of_tendsto_pow_apply hπ'inv (bound := fun _ ↦ 1)
    (fun n ↦ ae_of_all _ fun x ↦ by simp) (by simp) (fun A hA ↦ ae_of_all _ fun x ↦ ?_)
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (.of_forall fun n ↦ ?_)
    hgeom
  simp only [← measureReal_def, Real.dist_eq]
  exact abs_pow_apply_real_sub_invariant_le_of_forall_smul_le P hα.le hmin hinv hA n x

/-- **Doeblin's theorem**, geometric convergence: for every invariant probability `π` and every
probability measure `μ`, every `n`
and every measurable set `A`, `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) {A : Set E}
    (hA : MeasurableSet A) :
    |((P ^ n) ∘ₘ μ).real A - π.real A| ≤ (1 - α) ^ n := by
  simpa only [hπ.pow_comp n] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le hα hmin μ π n hA

/-- **Doeblin's theorem**, geometric convergence in total variation: for every invariant
probability `π` and every probability measure `μ`, every `n` satisfies
`tvDist (μ Pⁿ) π ≤ 2 * (1 - α)ⁿ`. -/
theorem Kernel.tvDist_pow_comp_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    tvDist ((P ^ n) ∘ₘ μ) π ≤ 2 * (1 - α) ^ n := by
  have hmass : ((P ^ n) ∘ₘ μ) univ = π univ := by
    simp [Measure.bind_apply MeasurableSet.univ (P ^ n).aemeasurable]
  exact (tvDist_le_two_mul_iff hmass).2 fun A hA ↦ by
    linarith [(abs_le.1 (abs_pow_comp_measureReal_sub_le_of_forall_smul_le P hα hmin hπ μ n
      hA)).2]

end ProbabilityTheory
