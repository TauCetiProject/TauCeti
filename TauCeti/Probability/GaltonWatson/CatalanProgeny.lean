/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Combinatorics.Enumerative.Catalan.FussCatalan
public import TauCeti.Probability.GaltonWatson.TotalProgeny
import TauCeti.MeasureTheory.Measure.Multiples
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.GaltonWatson.VertexCount

/-!
# The total progeny of geometric offspring and of `d`-ary splitting

Two families of offspring laws whose total progeny `T` is computed by the Catalan numbers `Cⱼ` and
the Fuss–Catalan numbers `Nat.fussCatalan d j`.

* **Geometric offspring** `ν {k} = (1 - p) ^ k p` with `p ≠ 0`:
  `P(T = j + 1) = Cⱼ p ^ (j + 1) (1 - p) ^ j`.
* **Splitting into `d ≥ 1` children**, `ν = (1 - a) δ₀ + a δ_d`, in which an individual has `d`
  children with probability `a` and none otherwise:
  `P(T = d j + 1) = fussCatalan d j a ^ j (1 - a) ^ ((d - 1) j + 1)`, and the other finite values
  have probability `0`. For **binary splitting**, `d = 2`, this is
  `P(T = 2 j + 1) = Cⱼ a ^ j (1 - a) ^ (j + 1)`, and `T` is never even.

For `a = 1 - p`, geometric offspring gives `T = j + 1` the probability that binary splitting gives
`T = 2 j + 1`. Informally, a finite family tree with `2 j + 1` vertices in which every individual
has two children or none has `j + 1` childless individuals; this interpretation is not formalized
here.

The splitting law is written as Mathlib's `bernoulliMeasure d 0 a`. The extinction probability of
binary splitting is `MeasureTheory.Measure.extinctionProb_bernoulliMeasure_two_zero`, and its dual
is `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_bernoulliMeasure_two_zero`.

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_geometricMeasure`: the total
  progeny with geometric offspring.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure`: the total
  progeny of `d`-ary splitting at the numbers `d j + 1`. The numbers that are not `1` modulo `d`
  have probability `0`, by
  `IsGaltonWatson.measure_totalProgeny_eq_zero_of_not_modEq_of_bernoulliMeasure`.
* `MeasureTheory.Measure.IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure_two_zero`:
  the total progeny of binary splitting at the odd numbers. The even numbers have probability `0`,
  by `IsGaltonWatson.measure_totalProgeny_eq_zero_of_even_of_bernoulliMeasure_two_zero`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 3.13.
* M. Dwass, *The total progeny in a branching process and a related random walk*, J. Appl. Probab.
  6 (1969), 682–686.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- Dwass's formula with the factor `k` cancelled: if `ν^{*k} {k - 1} = k x` for some `k ≥ 1`, then
the total progeny is `k` with probability `x`. -/
private theorem IsGaltonWatson.measure_totalProgeny_eq_ofReal {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : ν.convolutionPower k {k - 1} = ENNReal.ofReal (k * x)) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} = ENNReal.ofReal x := by
  refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk))
    (ENNReal.natCast_ne_top k)).1 ?_
  rw [h.natCast_mul_measure_totalProgeny_eq hk, hx, ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast]

/-! ### Geometric offspring -/

/-- **The total progeny with geometric offspring.** For a Galton–Watson process whose offspring law
is geometric with success probability `p ≠ 0`, that is `ν {k} = (1 - p) ^ k p`, the total progeny is
`j + 1` with probability `Cⱼ p ^ (j + 1) (1 - p) ^ j`, where `Cⱼ` is the `j`-th Catalan number. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_geometricMeasure {p : I} (hp : p ≠ 0)
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (j : ℕ) :
    μ {ω | totalProgeny (fun n => Z n ω) = (j + 1 : ℕ)} =
      ENNReal.ofReal (catalan j * (p : ℝ) ^ (j + 1) * (1 - p) ^ j) := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  have hj : 1 ≤ j + 1 := Nat.le_add_left 1 j
  refine h.measure_totalProgeny_eq_ofReal hj ?_
  -- the convolution mass is `j + 1` times the law of the number of vertices of the tree
  rw [← natCast_mul_bgwLaw_vertexCount _ hj, bgwLaw_geometricMeasure_vertexCount hp hj,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow hp1, ENNReal.ofReal_natCast, Nat.add_sub_cancel,
    mul_right_comm]

/-! ### Splitting into a fixed number of children -/

variable {a : I}

/-- **The total progeny of `d`-ary splitting.** If every individual has `d ≥ 1` children with
probability `a` and none with probability `1 - a`, the total progeny is `d j + 1` with probability
`fussCatalan d j a ^ j (1 - a) ^ ((d - 1) j + 1)`. For `d = 0` the total progeny is `1`. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure {d : ℕ} (hd : 0 < d)
    (h : IsGaltonWatson (bernoulliMeasure d 0 a) Z μ) (j : ℕ) :
    μ {ω | totalProgeny (fun n => Z n ω) = (d * j + 1 : ℕ)} =
      ENNReal.ofReal (Nat.fussCatalan d j * (a : ℝ) ^ j * (1 - a) ^ ((d - 1) * j + 1)) := by
  refine h.measure_totalProgeny_eq_ofReal (Nat.le_add_left 1 (d * j)) ?_
  have hexp : d * j + 1 - j = (d - 1) * j + 1 := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [Nat.add_sub_cancel, add_mul]
    omega
  -- the sum of `d j + 1` offspring numbers is `d j` when exactly `j` of them are `d`
  have hmass : (bernoulliMeasure d 0 a).convolutionPower (d * j + 1) {j • d} =
      binomial (d * j + 1) a {j} := by
    rw [bernoulliMeasure_convolutionPower_multiples]
    exact map_multiplesHom_apply_singleton_nsmul _ (measurableSet_singleton _)
      fun m hm => Nat.eq_of_mul_eq_mul_right hd hm
  rw [smul_eq_mul, mul_comm j d] at hmass
  rw [Nat.add_sub_cancel, hmass, binomial_singleton, ← Nat.mul_fussCatalan, hexp, Nat.cast_mul]
  simp only [mul_assoc]

/-- The total progeny of `d`-ary splitting is almost surely `1` modulo `d` or infinite: a number
that is not `1` modulo `d` has probability `0`. Informally, a finite family tree in which every
individual has `d` children or none has `d j + 1` vertices, where `j` is the number of individuals
with children. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_zero_of_not_modEq_of_bernoulliMeasure {d : ℕ}
    (h : IsGaltonWatson (bernoulliMeasure d 0 a) Z μ) {k : ℕ} (hk : ¬ k ≡ 1 [MOD d]) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [(isGaltonWatson_iff.1 h).measure_eq (measurableSet_totalProgeny_eq _)]
    exact markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt zero_lt_one
  have hpre : multiplesHom ℕ d ⁻¹' {k - 1} = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => hk ((Nat.modEq_iff_dvd' hk0).2 ⟨i, ?_⟩).symm
    simpa [mul_comm, eq_comm] using hi
  rw [← ENNReal.ofReal_zero]
  refine h.measure_totalProgeny_eq_ofReal hk0 ?_
  rw [bernoulliMeasure_convolutionPower_multiples, map_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre, measure_empty, mul_zero, ENNReal.ofReal_zero]

/-! ### Binary splitting -/

/-- **The total progeny of binary splitting.** If every individual has two children with
probability `a` and none with probability `1 - a`, the total progeny is `2 j + 1` with probability
`Cⱼ a ^ j (1 - a) ^ (j + 1)`, where `Cⱼ` is the `j`-th Catalan number. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_of_bernoulliMeasure_two_zero
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) (j : ℕ) :
    μ {ω | totalProgeny (fun n => Z n ω) = (2 * j + 1 : ℕ)} =
      ENNReal.ofReal (catalan j * (a : ℝ) ^ j * (1 - a) ^ (j + 1)) := by
  simpa using h.measure_totalProgeny_eq_of_bernoulliMeasure two_pos j

/-- The total progeny of binary splitting is never even: a finite family tree in which every
individual has two children or none has an odd number of vertices. -/
theorem IsGaltonWatson.measure_totalProgeny_eq_zero_of_even_of_bernoulliMeasure_two_zero
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) {k : ℕ} (hk : Even k) :
    μ {ω | totalProgeny (fun n => Z n ω) = k} = 0 :=
  h.measure_totalProgeny_eq_zero_of_not_modEq_of_bernoulliMeasure (by grind [Nat.ModEq])

end MeasureTheory.Measure
