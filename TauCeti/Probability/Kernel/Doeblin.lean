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
import Mathlib.Probability.Kernel.Integral
import TauCeti.Probability.Kernel.Harris
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Doeblin's theorem

Let `P` be a Markov kernel with `ENNReal.ofReal α • ν ≤ P x` for every `x`, where `ν` is a
probability measure. If `0 < α`, there is exactly one invariant probability `π`. For any
invariant probability `π`, initial probability `μ`, step `n` and set `A`, the
setwise bound is `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ` and the total variation bound is
`tvDist (μ Pⁿ) π ≤ 2 * (1 - α)ⁿ`.

Existence and uniqueness follow from Harris's theorem with zero drift function. The explicit
rate follows by iterating the oscillation contraction from the one-step total variation bound.

## References

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorem 1.2 (Harris’s theorem). Uniform minorization is its special case
  `V = 0`. The explicit rate `(1 - α)ⁿ` is proved directly here.
-/

public section

open MeasureTheory Set
open ProbabilityTheory.Kernel
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- If each row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then two rows are at total variation distance at most twice `1 - α`. -/
theorem Kernel.tvDist_div_two_le_of_forall_smul_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (x x' : X) :
    tvDist (P x) (P x') / 2 ≤ 1 - α := by
  have h := tvDist_le_of_le_of_le (hmin x) (hmin x')
  simp only [measureReal_ennreal_smul_apply, probReal_univ, mul_one] at h
  have hα : α ≤ (ENNReal.ofReal α).toReal := by
    rcases le_total 0 α with hα | hα
    · simp [ENNReal.toReal_ofReal hα]
    · exact hα.trans ENNReal.toReal_nonneg
  linarith

/-- If each row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, the row integrals of a measurable function whose pairwise differences are bounded
above by `D` differ by at most `(1 - α) * D`. -/
theorem Kernel.abs_integral_sub_integral_le_of_forall_smul_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel X Y) [IsMarkovKernel P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {α : ℝ}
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
        mul_le_mul_of_nonneg_left (P.tvDist_div_two_le_of_forall_smul_le hmin x x') hD0
    _ = (1 - α) * D := mul_comm _ _

private theorem abs_pow_apply_real_sub_pow_apply_real_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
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
          P.abs_integral_sub_integral_le_of_forall_smul_le hmin hφ
            (fun y y' ↦ (le_abs_self _).trans (ih y y')) x x'
      _ = (1 - α) ^ (n + 1) := by ring

private theorem tvDist_pow_comp_sub_pow_comp_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P] {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (μ μ' : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    tvDist ((P ^ n : Kernel E E) ∘ₘ μ) ((P ^ n : Kernel E E) ∘ₘ μ') ≤ 2 * (1 - α) ^ n := by
  have hmass : ((P ^ n) ∘ₘ μ) univ = ((P ^ n) ∘ₘ μ') univ := by simp
  apply (tvDist_le_two_mul_iff hmass).2
  intro A hA
  have h : |((P ^ n) ∘ₘ μ).real A - ((P ^ n) ∘ₘ μ').real A| ≤ (1 - α) ^ n := by
    rw [Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _),
      Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
    have hm := ((P ^ n).measurable_coe hA).ennreal_toReal
    have hbound := abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le
      (μ := μ) (ν := μ') (by simp) hm.aestronglyMeasurable hm.aestronglyMeasurable
      (fun x y ↦ (le_abs_self _).trans
        (abs_pow_apply_real_sub_pow_apply_real_le_of_forall_smul_le P hmin hA n x y))
    have htv : tvDist μ μ' / 2 ≤ 1 := by
      have h := tvDist_le_of_le_of_le (show (0 : Measure E) ≤ μ from bot_le)
        (show (0 : Measure E) ≤ μ' from bot_le)
      simp at h
      linarith
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    have hD : 0 ≤ (1 - α) ^ n :=
      (abs_nonneg _).trans (abs_pow_apply_real_sub_pow_apply_real_le_of_forall_smul_le P hmin
        hA n x x)
    exact hbound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left htv hD)
  linarith [(abs_le.1 h).2]

/-- If each row of a Markov kernel dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then the `n`-step laws of any two initial probabilities differ on every
set by at most `(1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (μ μ' : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) (A : Set E) :
    |((P ^ n) ∘ₘ μ).real A - ((P ^ n) ∘ₘ μ').real A| ≤ (1 - α) ^ n := by
  have hmass : ((P ^ n) ∘ₘ μ) univ = ((P ^ n) ∘ₘ μ') univ := by simp
  have hbound := abs_measureReal_sub_le_tvDist_div_two hmass A
  linarith [tvDist_pow_comp_sub_pow_comp_le_of_forall_smul_le P hmin μ μ' n]

/-- If each row of a Markov kernel `P` dominates `ENNReal.ofReal α • ν` for a probability
measure `ν`, then `|Pⁿ(x, A) - Pⁿ(x', A)| ≤ (1 - α)ⁿ` for every set `A`. -/
theorem Kernel.abs_pow_apply_measureReal_sub_pow_apply_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P] {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) (n : ℕ) (x x' : E) (A : Set E) :
    |((P ^ n) x).real A - ((P ^ n) x').real A| ≤ (1 - α) ^ n := by
  simpa only [Measure.dirac_bind (P ^ n).measurable] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le
      hmin (Measure.dirac x) (Measure.dirac x') n A

/-- **Doeblin's theorem**, existence and uniqueness: a Markov kernel minorized everywhere by
`ENNReal.ofReal α • ν`, with `0 < α` and `ν` a probability measure, has exactly one invariant
  probability. -/
theorem Kernel.existsUnique_invariant_probability_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  exact P.existsUnique_invariant_probability_of_drift (ν := ν) (V := fun _ ↦ 0)
    (ρ := 0) (C := 0) (R := 1)
    measurable_const le_rfl zero_lt_one le_rfl hα (by norm_num)
    (fun _ ↦ by simp) (fun x _ ↦ hmin x)

/-- **Doeblin's theorem**, setwise rate. Suppose every row of a Markov kernel dominates
`ENNReal.ofReal α • ν` for a probability measure `ν`. For every invariant probability `π`,
initial probability `μ`, step `n` and set `A`, `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`. -/
theorem Kernel.abs_pow_comp_measureReal_sub_measureReal_le_of_forall_smul_le
    (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (A : Set E) :
    |((P ^ n) ∘ₘ μ).real A - π.real A| ≤ (1 - α) ^ n := by
  simpa only [hπ.pow_comp n] using
    P.abs_pow_comp_measureReal_sub_pow_comp_measureReal_le_of_forall_smul_le hmin μ π n A

/-- **Doeblin's theorem**, total variation rate. Suppose every row of a Markov kernel
dominates `ENNReal.ofReal α • ν` for a probability measure `ν`. For every invariant
probability `π`, initial probability `μ` and step `n`, `tvDist (μ Pⁿ) π ≤ 2 * (1 - α)ⁿ`. -/
theorem Kernel.tvDist_pow_comp_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ}
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    tvDist ((P ^ n) ∘ₘ μ) π ≤ 2 * (1 - α) ^ n := by
  simpa only [hπ.pow_comp n] using
    tvDist_pow_comp_sub_pow_comp_le_of_forall_smul_le P hmin μ π n

end ProbabilityTheory
