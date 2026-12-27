/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.GaltonWatson.TotalProgeny
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Geometric.ConvolutionPower
import TauCeti.Probability.GaltonWatson.Duality

/-!
# Geometric offspring and binary splitting

Two offspring laws whose total progeny `T` is computed by the Catalan numbers `Cⱼ`.

* **Geometric offspring** `ν {k} = (1 - p) ^ k p` with `p ≠ 0`:
  `P(T = j + 1) = Cⱼ p ^ (j + 1) (1 - p) ^ j`.
* **Binary splitting** `ν = (1 - a) δ₀ + a δ₂`, in which an individual has two children with
  probability `a` and none otherwise: `P(T = 2 j + 1) = Cⱼ a ^ j (1 - a) ^ (j + 1)`, and `T` is
  never even.

For `a = 1 - p` the two laws agree: with geometric offspring, `T` has the law of the number of
childless individuals in binary splitting, which is `j + 1` when the total progeny is `2 j + 1`.

For binary splitting the extinction probability is also explicit, `q = (1 - a) / max a (1 - a)`,
which is `(1 - a) / a` in the supercritical range `a ≥ 1 / 2` and `1` below it. The duality
principle keeps the family: for `1 / 2 ≤ a < 1`, the process conditioned to die out is binary
splitting with `a` and `1 - a` exchanged.

The binary splitting law is written as Mathlib's `bernoulliMeasure 2 0 a`.

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_geometricMeasure`: the total
  progeny with geometric offspring.
* `MeasureTheory.Measure.extinctionProb_bernoulliMeasure_two_zero`: the extinction probability of
  binary splitting.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_bernoulliMeasure_two_zero`: the dual of
  binary splitting.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure_two_zero`:
  the total progeny of binary splitting at the odd numbers. The even numbers have probability `0`,
  by `IsGaltonWatson.measure_totalProgeny_eq_zero_of_even_of_bernoulliMeasure_two_zero`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 3.7 and 3.13.
* M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl. Probab.
  6 (1969), 682–686.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-! ### Geometric offspring -/

/-- **The total progeny with geometric offspring.** For a Galton–Watson process whose offspring law
is geometric with success probability `p ≠ 0`, that is `ν {k} = (1 - p) ^ k p`, the total progeny is
`j + 1` with probability `Cⱼ p ^ (j + 1) (1 - p) ^ j`, where `Cⱼ` is the `j`-th Catalan number. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_geometricMeasure {p : I} (hp : p ≠ 0)
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (j : ℕ) :
    μ {ω | totalProgeny (fun n => Z n ω) = (j + 1 : ℕ)} =
      ENNReal.ofReal (catalan j * (p : ℝ) ^ (j + 1) * (1 - p) ^ j) := by
  have hdwass := h.natCast_mul_measure_totalProgeny_eq (Nat.le_add_left 1 j)
  have hp0 : (0 : ℝ) < p := by grind
  have hchoose : (j + 1 + j - 1).choose j = (j + 1) * catalan j := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    congr 1
    omega
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 j.succ_ne_zero)
    (ENNReal.natCast_ne_top (j + 1))).1 ?_
  rw [hdwass, ← ofReal_measureReal, geometricMeasure_convolutionPower hp, Nat.add_sub_cancel,
    negativeBinomialMeasure_real_singleton_natCast hp0 p.property.2, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hchoose]
  push_cast
  ring_nf

/-! ### Binary splitting -/

variable {a : I}

/-- **The extinction probability of binary splitting.** If every individual has two children with
probability `a` and none with probability `1 - a`, the process dies out with probability `1` for
`a ≤ 1 / 2` and `(1 - a) / a` for `a ≥ 1 / 2`. -/
theorem extinctionProb_bernoulliMeasure_two_zero (a : I) :
    (bernoulliMeasure 2 0 a).extinctionProb = (1 - a : ℝ) / max (a : ℝ) (1 - a) := by
  have ha0 := a.property.1
  have ha1 := a.property.2
  have hpgf (s : ℝ) : pgf id (bernoulliMeasure 2 0 a) s = a * s ^ 2 + (1 - a) := by
    simp [pgf_def, integral_bernoulliMeasure]
  have hm : 0 < max (a : ℝ) (1 - a) := by
    rcases ha0.eq_or_lt with h | h
    · simp [← h]
    · exact lt_max_of_lt_left h
  refine isLeast_extinctionProb.unique ⟨⟨div_nonneg (sub_nonneg.2 ha1) hm.le,
    (div_le_one hm).2 (le_max_right _ _), ?_⟩, ?_⟩
  · rw [hpgf]
    rcases max_cases (a : ℝ) (1 - a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hm ⊢ <;> field_simp <;> ring
  · rintro s ⟨hs0, -, hs⟩
    rw [hpgf] at hs
    -- the fixed points are `1` and the root of `a s = 1 - a`
    have hfac : (s - 1) * (a * s - (1 - a)) = 0 := by linear_combination hs
    rw [div_le_iff₀ hm]
    rcases mul_eq_zero.1 hfac with h | h
    · rw [sub_eq_zero.1 h, one_mul]
      exact le_max_right _ _
    · nlinarith [le_max_left (a : ℝ) (1 - a)]

/-- In the range `a ≥ 1 / 2`, binary splitting dies out with probability `(1 - a) / a`. -/
theorem extinctionProb_bernoulliMeasure_two_zero_of_half_le (ha : 1 / 2 ≤ (a : ℝ)) :
    (bernoulliMeasure 2 0 a).extinctionProb = (1 - a : ℝ) / a := by
  rw [extinctionProb_bernoulliMeasure_two_zero, max_eq_left (by linarith)]

/-- **The dual of binary splitting.** For `1 / 2 ≤ a < 1`, binary splitting with probability `a`,
conditioned to die out, is binary splitting with probability `1 - a`. For `a = 1` the process never
dies out, and the conditioned measure is `0`. -/
theorem IsGaltonWatson.cond_extinct_bernoulliMeasure_two_zero (ha : 1 / 2 ≤ (a : ℝ)) (ha1 : a ≠ 1)
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) :
    IsGaltonWatson (bernoulliMeasure 2 0 (σ a)) Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have hq := extinctionProb_bernoulliMeasure_two_zero_of_half_le ha
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1' : (0 : ℝ) < 1 - a := by grind
  refine h.cond_extinct (hq ▸ div_pos ha1' ha0) fun k => ?_
  rw [hq]
  obtain rfl | rfl | hk : k = 0 ∨ k = 2 ∨ (k ≠ 0 ∧ k ≠ 2) := by omega
  · simp [field]
  · norm_num [field]
  · simp [hk.1.symm, hk.2.symm]

/-- The sum of `k` independent offspring numbers of binary splitting is twice a `Bin(k, a)`
variable. -/
private theorem convolutionPower_bernoulliMeasure_two_zero (a : I) (k : ℕ) :
    (bernoulliMeasure 2 0 a).convolutionPower k = (binomial k a).map (· * 2) := by
  rw [bernoulliMeasure_convolutionPower_multiples]
  exact congrArg (map · _) (funext fun j => by rw [multiplesHom_apply, smul_eq_mul])

/-- **The total progeny of binary splitting.** If every individual has two children with
probability `a` and none with probability `1 - a`, the total progeny is `2 j + 1` with probability
`Cⱼ a ^ j (1 - a) ^ (j + 1)`, where `Cⱼ` is the `j`-th Catalan number. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure_two_zero
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) (j : ℕ) :
    μ {ω | totalProgeny (fun n => Z n ω) = (2 * j + 1 : ℕ)} =
      ENNReal.ofReal (catalan j * (a : ℝ) ^ j * (1 - a) ^ (j + 1)) := by
  have hdwass := h.natCast_mul_measure_totalProgeny_eq (Nat.le_add_left 1 (2 * j))
  have hpre : (· * 2) ⁻¹' {2 * j + 1 - 1} = ({j} : Set ℕ) := by
    ext i
    simp only [mem_preimage, mem_singleton_iff]
    omega
  -- `(2 j + 1).choose j = (2 j + 1) Cⱼ`
  have hchoose : (2 * j + 1).choose j = (2 * j + 1) * catalan j := by
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < j + 1) ?_
    rw [← Nat.choose_symm_half, ← Nat.add_one_mul_choose_eq, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom]
    ring
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (2 * j).succ_ne_zero)
    (ENNReal.natCast_ne_top (2 * j + 1))).1 ?_
  rw [hdwass, convolutionPower_bernoulliMeasure_two_zero,
    map_apply (by fun_prop) (measurableSet_singleton _), hpre, binomial_singleton, hchoose,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    show 2 * j + 1 - j = j + 1 by omega]
  push_cast
  ring_nf

/-- The total progeny of binary splitting is never even: a finite family tree in which every
individual has two children or none has an odd number of vertices. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_zero_of_even_of_bernoulliMeasure_two_zero
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) {k : ℕ} (hk : Even k) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _)]
    exact markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt zero_lt_one
  have hdwass := h.natCast_mul_measure_totalProgeny_eq hk0
  have hpre : (· * 2) ⁻¹' {k - 1} = (∅ : Set ℕ) := by
    ext i
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    grind
  rw [convolutionPower_bernoulliMeasure_two_zero, map_apply (by fun_prop)
    (measurableSet_singleton _), hpre, measure_empty] at hdwass
  exact (mul_eq_zero.1 hdwass).resolve_left (Nat.cast_ne_zero.2 hk0.ne')

end MeasureTheory.Measure
