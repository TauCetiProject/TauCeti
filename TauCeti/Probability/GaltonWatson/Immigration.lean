/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Process

/-!
# Galton–Watson processes with immigration

A Galton–Watson process with offspring law `ν` and immigration law `ρ`, both measures on `ℕ`,
is the Markov chain on `ℕ` in which each generation consists of the offspring of the previous
one, every individual having children independently with law `ν`, together with an independent
number of immigrants with law `ρ`. The process starts with no individuals. Its transition kernel
`MeasureTheory.Measure.immigrationKernel ν ρ` sends `n` to `ν.convolutionPower n ∗ ρ`; without
immigration (`ρ = dirac 0`) it is the generation kernel `MeasureTheory.Measure.gwKernel ν` of the
Galton–Watson process.

The immigrants of a generation are counted after the reproduction of that generation: from the
state `n`, the `n` individuals reproduce and the immigrants are added to their offspring, so that
they first reproduce in the following generation.

Write `m` for the offspring mean and `E Y` for the mean number of immigrants per generation. The
mean of generation `n` is `E Y (1 + m + ⋯ + m ^ (n - 1))`, in `[0, ∞]` for all laws, and as a
real number when `m` is finite. If every individual has exactly `a` children and exactly `b`
immigrants arrive in each generation, the process is deterministic, equal to
`b (1 + a + ⋯ + a ^ (n - 1))` in generation `n`.

## Main definitions

* `MeasureTheory.Measure.immigrationKernel ν ρ`: the kernel `n ↦ ν.convolutionPower n ∗ ρ` on
  `ℕ`, a Markov kernel when `ν` and `ρ` are probability measures.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration ν ρ Z μ`: the path of `Z` has the law of the
  chain with kernel `immigrationKernel ν ρ` started at `0`.

## Main results

* `MeasureTheory.Measure.immigrationKernel_dirac_zero`: without immigration the kernel is the
  generation kernel of the Galton–Watson process.
* `MeasureTheory.Measure.lintegral_immigrationKernel_pow_apply`: from `j` individuals, the mean
  after `n` generations is `j m ^ n + E Y (1 + m + ⋯ + m ^ (n - 1))` in `[0, ∞]`.
* `MeasureTheory.Measure.integral_immigrationKernel_pow_apply`: the same mean as a real number,
  when `m` and `E Y` are finite.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.lintegral_eq`,
  `MeasureTheory.Measure.IsGaltonWatsonImmigration.integral_eq`: the mean of generation `n` of
  the process with immigration.
* `MeasureTheory.Measure.IsGaltonWatsonImmigration.ae_eq_of_dirac`: with deterministic offspring
  and immigration, generation `n` is `b (1 + a + ⋯ + a ^ (n - 1))` almost surely.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 12.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν ρ : Measure ℕ}

/-! ### The kernel -/

/-- The generation kernel of a Galton–Watson process with offspring law `ν` and immigration law
`ρ`: from a generation of `n` individuals, each of whom has children independently with law `ν`,
the next generation consists of their offspring together with an independent number of
immigrants with law `ρ`, so it has the law `ν.convolutionPower n ∗ ρ`. -/
def immigrationKernel (ν ρ : Measure ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n => ν.convolutionPower n ∗ ρ

@[simp]
theorem immigrationKernel_apply (ν ρ : Measure ℕ) (n : ℕ) :
    ν.immigrationKernel ρ n = ν.convolutionPower n ∗ ρ := (rfl)

instance [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    IsMarkovKernel (ν.immigrationKernel ρ) :=
  ⟨fun n => by rw [immigrationKernel_apply]; infer_instance⟩

/-- Without immigration, the kernel of the process with immigration is the generation kernel of
the Galton–Watson process. -/
@[simp]
theorem immigrationKernel_dirac_zero (ν : Measure ℕ) :
    ν.immigrationKernel (dirac 0) = ν.gwKernel := by
  ext1 n
  rw [immigrationKernel_apply, conv_dirac_zero, gwKernel_apply]

/-- With exactly `b` immigrants in every generation, a step of the process with immigration is a
step of the Galton–Watson process followed by the addition of `b` individuals. -/
theorem immigrationKernel_dirac_apply (ν : Measure ℕ) (b n : ℕ) :
    ν.immigrationKernel (dirac b) n = (ν.gwKernel n).map (· + b) := by
  rw [immigrationKernel_apply, conv_dirac, gwKernel_apply]

/-- If every individual has exactly `a` children and exactly `b` immigrants arrive, a generation of
`n` individuals is followed by one of `n * a + b` individuals. -/
theorem immigrationKernel_dirac_dirac (a b : ℕ) :
    (dirac a).immigrationKernel (dirac b) =
      Kernel.deterministic (fun n => n * a + b) (measurable_of_countable _) := by
  ext1 n
  rw [immigrationKernel_dirac_apply, gwKernel_dirac, map_dirac' (measurable_of_countable _),
    Kernel.deterministic_apply]

/-! ### Means -/

section Mean

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- From `j` individuals, the mean size of the next generation is `j m + E Y`, in `[0, ∞]`, where
`m` is the offspring mean and `E Y` the mean number of immigrants. -/
theorem lintegral_immigrationKernel_apply (j : ℕ) :
    ∫⁻ k, (k : ℝ≥0∞) ∂ν.immigrationKernel ρ j =
      j * ν.offspringMean + ∫⁻ k, (k : ℝ≥0∞) ∂ρ := by
  rw [immigrationKernel_apply, lintegral_conv (measurable_of_countable _)]
  have hx (x : ℕ) : ∫⁻ y, ((x + y : ℕ) : ℝ≥0∞) ∂ρ = x + ∫⁻ y, (y : ℝ≥0∞) ∂ρ := by
    simp only [Nat.cast_add]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp only [hx]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← gwKernel_apply, lintegral_gwKernel_apply]

/-- From `j` individuals, the mean size of generation `n` is
`j m ^ n + E Y (1 + m + ⋯ + m ^ (n - 1))`, in `[0, ∞]`, for all offspring and immigration laws;
here `0 ^ 0 = 1`. -/
@[simp]
theorem lintegral_immigrationKernel_pow_apply (n j : ℕ) :
    ∫⁻ k, (k : ℝ≥0∞) ∂(ν.immigrationKernel ρ ^ n) j =
      j * ν.offspringMean ^ n + (∫⁻ k, (k : ℝ≥0∞) ∂ρ) * ∑ i ∈ range n, ν.offspringMean ^ i := by
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, pow_one,
      Kernel.lintegral_comp _ _ _ (measurable_of_countable _)]
    simp only [lintegral_immigrationKernel_apply]
    rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ (measurable_of_countable _),
      ih, lintegral_const, measure_univ, mul_one, Nat.add_comm 1 n, geom_sum_succ]
    ring

/-- From `j` individuals, the mean size of generation `n`, as a real integral, is
`j m ^ n + E Y (1 + m + ⋯ + m ^ (n - 1))` when the offspring and immigration means are finite;
here `0 ^ 0 = 1`. -/
theorem integral_immigrationKernel_pow_apply (hν : Integrable (fun k : ℕ => (k : ℝ)) ν)
    (hρ : Integrable (fun k : ℕ => (k : ℝ)) ρ) (n j : ℕ) :
    ∫ k, (k : ℝ) ∂(ν.immigrationKernel ρ ^ n) j =
      j * (∫ k, (k : ℝ) ∂ν) ^ n + (∫ k, (k : ℝ) ∂ρ) * ∑ i ∈ range n, (∫ k, (k : ℝ) ∂ν) ^ i := by
  have hm : ν.offspringMean ≠ ∞ := (offspringMean_lt_top_iff.mpr hν).ne
  have hY : ρ.offspringMean ≠ ∞ := (offspringMean_lt_top_iff.mpr hρ).ne
  rw [integral_natCast_eq_toReal_lintegral, lintegral_immigrationKernel_pow_apply]
  simp only [integral_natCast_eq_toReal_lintegral, ← offspringMean_def]
  have hsum : ∑ i ∈ range n, ν.offspringMean ^ i ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top hm
  rw [ENNReal.toReal_add (by finiteness) (ENNReal.mul_ne_top hY hsum), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top hm]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast]

end Mean

/-! ### Galton–Watson processes with immigration -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- `Z` is a **Galton–Watson process with immigration**, with offspring law `ν` and immigration
law `ρ`: the path `ω ↦ (Z n ω)ₙ` has the law of the Markov chain with kernel
`ν.immigrationKernel ρ` started at `0`. Each generation `Z (n + 1)` consists of the offspring of
the `Z n` individuals of generation `n`, independently with law `ν`, together with an independent
number of immigrants with law `ρ`. -/
def IsGaltonWatsonImmigration (ν ρ : Measure ℕ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (Z : ℕ → Ω → ℕ) (μ : Measure Ω) : Prop :=
  HasLaw (fun ω n => Z n ω) (markovChainLaw (dirac 0) (ν.immigrationKernel ρ)) μ

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Unfolding of `IsGaltonWatsonImmigration`: the path of `Z` has the law of the chain with kernel
`ν.immigrationKernel ρ` started at `0`. -/
theorem isGaltonWatsonImmigration_iff :
    IsGaltonWatsonImmigration ν ρ Z μ ↔
      HasLaw (fun ω n => Z n ω) (markovChainLaw (dirac 0) (ν.immigrationKernel ρ)) μ :=
  Iff.rfl

/-- The coordinate process on path space, under the path law of the chain started at `0`, is a
Galton–Watson process with immigration. -/
theorem isGaltonWatsonImmigration_coord :
    IsGaltonWatsonImmigration ν ρ (fun n x => x n)
      (markovChainLaw (dirac 0) (ν.immigrationKernel ρ)) :=
  HasLaw.id

/-- The underlying measure of a Galton–Watson process with immigration is a probability
measure. -/
theorem IsGaltonWatsonImmigration.isProbabilityMeasure (h : IsGaltonWatsonImmigration ν ρ Z μ) :
    IsProbabilityMeasure μ :=
  HasLaw.isProbabilityMeasure h

/-- Generation `n` of a Galton–Watson process with immigration has the law
`(ν.immigrationKernel ρ ^ n) 0` of the chain started with no individuals. -/
theorem IsGaltonWatsonImmigration.hasLaw (h : IsGaltonWatsonImmigration ν ρ Z μ) (n : ℕ) :
    HasLaw (Z n) ((ν.immigrationKernel ρ ^ n) 0) μ := by
  have h' := HasLaw.eval_markovChainLaw (dirac 0) (ν.immigrationKernel ρ)
    (isGaltonWatsonImmigration_iff.1 h) n
  rwa [dirac_bind (Kernel.measurable _)] at h'

/-- The mean of generation `n` of a Galton–Watson process with immigration is
`E Y (1 + m + ⋯ + m ^ (n - 1))`, in `[0, ∞]`, for all offspring and immigration laws. -/
theorem IsGaltonWatsonImmigration.lintegral_eq (h : IsGaltonWatsonImmigration ν ρ Z μ) (n : ℕ) :
    ∫⁻ ω, (Z n ω : ℝ≥0∞) ∂μ =
      (∫⁻ k, (k : ℝ≥0∞) ∂ρ) * ∑ i ∈ range n, ν.offspringMean ^ i := by
  rw [(h.hasLaw n).lintegral_comp (measurable_of_countable _).aemeasurable,
    lintegral_immigrationKernel_pow_apply, Nat.cast_zero, zero_mul, zero_add]

/-- The mean of generation `n` of a Galton–Watson process with immigration whose offspring mean is
finite, as a real integral, is `E Y (1 + m + ⋯ + m ^ (n - 1))`. The number of immigrants need not
be integrable: if its mean is infinite, both sides are the junk value `0`. -/
theorem IsGaltonWatsonImmigration.integral_eq (h : IsGaltonWatsonImmigration ν ρ Z μ)
    (hν : Integrable (fun k : ℕ => (k : ℝ)) ν) (n : ℕ) :
    ∫ ω, (Z n ω : ℝ) ∂μ = (∫ k, (k : ℝ) ∂ρ) * ∑ i ∈ range n, (∫ k, (k : ℝ) ∂ν) ^ i := by
  have hlaw := (h.hasLaw n).integral_comp (f := fun k : ℕ => (k : ℝ))
    (measurable_of_countable _).aestronglyMeasurable
  rw [Function.comp_def] at hlaw
  have hm : ν.offspringMean ≠ ∞ := (offspringMean_lt_top_iff.mpr hν).ne
  rw [hlaw, integral_natCast_eq_toReal_lintegral, lintegral_immigrationKernel_pow_apply,
    Nat.cast_zero, zero_mul, zero_add, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun i _ => ENNReal.pow_ne_top hm, integral_natCast_eq_toReal_lintegral ρ,
    integral_natCast_eq_toReal_lintegral ν]
  simp only [← offspringMean_def, ENNReal.toReal_pow]

/-- If every individual has exactly `a` children and exactly `b` immigrants arrive in every
generation, then almost surely generation `n` has `b (1 + a + ⋯ + a ^ (n - 1))` individuals, for
every `n`. -/
theorem IsGaltonWatsonImmigration.ae_eq_of_dirac {a b : ℕ}
    (h : IsGaltonWatsonImmigration (dirac a) (dirac b) Z μ) :
    ∀ᵐ ω ∂μ, ∀ n, Z n ω = b * ∑ i ∈ range n, a ^ i := by
  set c : ℕ → ℕ := fun n => b * ∑ i ∈ range n, a ^ i
  have horbit (n : ℕ) : (fun k => k * a + b)^[n] 0 = c n := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [c, geom_sum_succ]
      ring
  have hlaw : markovChainLaw (dirac 0) ((dirac a).immigrationKernel (dirac b)) = dirac c := by
    simp only [immigrationKernel_dirac_dirac, markovChainLaw_dirac_deterministic]
    exact congrArg dirac (funext horbit)
  have h' : HasLaw (fun ω n => Z n ω) (dirac c) μ := hlaw ▸ isGaltonWatsonImmigration_iff.1 h
  filter_upwards [h'.ae_eq_of_dirac] with ω hω n
  exact congrFun hω n

end Process

end MeasureTheory.Measure
