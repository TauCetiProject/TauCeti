/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Circle.BinaryExpansion
public import TauCeti.Dynamics.Ergodic.Factor
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Binary expansion of fair digits is uniform on the circle

Under the fair law `TauCeti.fairDigits` on binary digits `ℕ → Fin 2` (independent uniform digits),
binary expansion `TauCeti.binaryExpansion` pushes the law forward to Haar probability on
`UnitAddCircle` (`TauCeti.measurePreserving_binaryExpansion`). So the doubling map `z ↦ 2 • z`
with Haar probability is a measure-theoretic factor of the one-sided fair Bernoulli shift
(`TauCeti.isFactorMap_binaryExpansion`).

The proof compares Fourier coefficients. Write a nonzero frequency as `n = 2 ^ k * m` with `m`
odd. Flipping the digit `k` preserves the fair law and moves binary expansion by `± 2^(-(k+1))`,
which multiplies the character `fourier n` by `exp (± π i m) = -1`. So the integral of
`fourier n` against the pushforward equals its own negative and vanishes, as for Haar
probability; a probability on the circle is determined by its Fourier coefficients
(`MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace TauCeti

/-- The fair law on binary digits: independent digits, uniform on `Fin 2`. -/
noncomputable abbrev fairDigits : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ (uniformOn univ : Measure (Fin 2))

/-- Flip the binary digit at position `k`. -/
private def flipDigit (k : ℕ) (x : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun i ↦ if i = k then Fin.rev (x i) else x i

/-- Flipping a digit preserves the fair law. -/
private theorem measurePreserving_flipDigit (k : ℕ) :
    MeasurePreserving (flipDigit k) fairDigits fairDigits := by
  have hf (i : ℕ) : Measurable fun d : Fin 2 ↦ if i = k then Fin.rev d else d :=
    measurable_of_finite _
  refine ⟨.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i), ?_⟩
  change Measure.map (fun x i ↦ (fun d : Fin 2 ↦ if i = k then Fin.rev d else d) (x i))
    fairDigits = fairDigits
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ (uniformOn univ : Measure (Fin 2))) hf]
  congr 1
  funext i
  by_cases hik : i = k
  · simp only [hik, ↓reduceIte]
    exact ((Fin.revPerm (n := 2)).measurePreserving_uniformOn_univ .of_discrete).map_eq
  · simp [hik]

/-- Flipping the digit `k` moves the binary expansion by `± 2^(-(k+1))`. -/
private theorem ofDigits_flipDigit (k : ℕ) (x : ℕ → Fin 2) :
    Real.ofDigits (flipDigit k x) = Real.ofDigits x + (1 - 2 * (x k : ℝ)) / 2 ^ (k + 1) := by
  have key : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
  have h : Real.ofDigitsTerm (flipDigit k x) =
      Real.ofDigitsTerm x + Pi.single k ((1 - 2 * (x k : ℝ)) / 2 ^ (k + 1)) := by
    funext i
    by_cases hik : i = k
    · subst hik
      rcases key (x i) with hx | hx
      · simp only [Real.ofDigitsTerm, flipDigit, ↓reduceIte, hx, Pi.add_apply, Pi.single_eq_same]
        norm_num
      · simp only [Real.ofDigitsTerm, flipDigit, ↓reduceIte, hx, Pi.add_apply, Pi.single_eq_same]
        norm_num
        ring
    · simp [Real.ofDigitsTerm, flipDigit, hik]
  rw [Real.ofDigits, Real.ofDigits, h]
  simp only [Pi.add_apply]
  rw [Summable.tsum_add Real.summable_ofDigitsTerm
    (hasSum_pi_single k _).summable, tsum_pi_single]

/-- `exp (π i j) = -1` for odd `j`. -/
private theorem exp_pi_mul_I_mul_odd {j : ℤ} (hj : Odd j) :
    Complex.exp (π * Complex.I * j) = -1 := by
  obtain ⟨l, rfl⟩ := hj
  have h : (π * Complex.I * ((2 * l + 1 : ℤ) : ℂ)) = l * (2 * π * Complex.I) + π * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Flipping the digit `k` negates the character of frequency `2 ^ k * m` with `m` odd. -/
private theorem fourier_binaryExpansion_flipDigit {k : ℕ} {m : ℤ} (hm : Odd m)
    (x : ℕ → Fin 2) :
    AddCircle.fourier (2 ^ k * m) (binaryExpansion (flipDigit k x)) =
      -AddCircle.fourier (2 ^ k * m) (binaryExpansion x) := by
  have key : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
  rw [binaryExpansion_apply, binaryExpansion_apply, AddCircle.fourier_coe_apply,
    AddCircle.fourier_coe_apply,
    ofDigits_flipDigit]
  obtain ⟨j, hj, hjm⟩ : ∃ j : ℤ, Odd j ∧ (j : ℂ) = m * (1 - 2 * ((x k : ℕ) : ℂ)) := by
    rcases key (x k) with hx | hx
    · exact ⟨m, hm, by simp [hx]⟩
    · exact ⟨-m, hm.neg, by simp [hx]; ring⟩
  have h : 2 * π * Complex.I * ((2 ^ k * m : ℤ) : ℂ) *
        ((Real.ofDigits x + (1 - 2 * ((x k : ℕ) : ℝ)) / 2 ^ (k + 1) : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      2 * π * Complex.I * ((2 ^ k * m : ℤ) : ℂ) * ((Real.ofDigits x : ℝ) : ℂ) / ((1 : ℝ) : ℂ) +
        π * Complex.I * j := by
    rw [hjm]
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, exp_pi_mul_I_mul_odd hj, mul_neg_one]

/-- Every nonconstant character integrates to zero against the binary expansion of fair
digits. -/
theorem integral_fourier_binaryExpansion_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x, AddCircle.fourier n (binaryExpansion x) ∂fairDigits = 0 := by
  obtain ⟨k, m, hm, rfl⟩ : ∃ k : ℕ, ∃ m : ℤ, Odd m ∧ n = 2 ^ k * m := by
    obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hn)
    have hm' : Odd (m : ℤ) := by exact_mod_cast hm
    rcases Int.natAbs_eq n with h' | h'
    · exact ⟨k, m, hm', by rw [h', h]; push_cast; ring⟩
    · exact ⟨k, -m, hm'.neg, by rw [h', h]; push_cast; ring⟩
  have hmp := measurePreserving_flipDigit k
  have hc : Continuous fun x ↦ AddCircle.fourier (2 ^ k * m) (binaryExpansion x) :=
    (map_continuous _).comp continuous_binaryExpansion
  have h : ∫ x, AddCircle.fourier (2 ^ k * m) (binaryExpansion x) ∂fairDigits =
      ∫ x, AddCircle.fourier (2 ^ k * m) (binaryExpansion (flipDigit k x)) ∂fairDigits := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable
  simp only [fourier_binaryExpansion_flipDigit hm, integral_neg] at h
  linear_combination h / 2

/-- **Binary expansion of fair digits is uniform.** Binary expansion pushes the fair law on
binary digits forward to Haar probability on the circle. -/
theorem measurePreserving_binaryExpansion :
    MeasurePreserving binaryExpansion fairDigits AddCircle.haarAddCircle := by
  have hmeas : Measurable binaryExpansion := continuous_binaryExpansion.measurable
  refine ⟨hmeas, ?_⟩
  have hP : IsProbabilityMeasure (fairDigits.map binaryExpansion) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have h := ProbabilityMeasure.ext_of_forall_integral_fourier_eq
    (μ := ⟨fairDigits.map binaryExpansion, hP⟩) (ν := ⟨AddCircle.haarAddCircle, inferInstance⟩)
    fun n ↦ by
      simp only [ProbabilityMeasure.coe_mk]
      rw [integral_map hmeas.aemeasurable (map_continuous _).aestronglyMeasurable,
        AddCircle.integral_fourier_haarAddCircle]
      split_ifs with hn
      · simp [hn]
      · exact integral_fourier_binaryExpansion_eq_zero hn
  exact congrArg Subtype.val h

/-- **Check: the doubling map is a factor of the fair Bernoulli shift.** Binary expansion is a
factor map from the one-sided shift on fair binary digits to the doubling map `z ↦ 2 • z` on the
circle with Haar probability. -/
theorem isFactorMap_binaryExpansion :
    IsFactorMap binaryExpansion (SymbolicDynamics.FullShift.shift (1 : ℕ))
      (fun z : UnitAddCircle ↦ 2 • z) fairDigits AddCircle.haarAddCircle :=
  ⟨measurePreserving_binaryExpansion, .of_forall fun x ↦ semiconj_binaryExpansion x⟩

end TauCeti
