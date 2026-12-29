/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.UnitInterval.Quarter

import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Distributions.Geometric.ConvolutionPower
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# The crossing-time law of the Sierpiński gasket

`crossingLaw` is the law `ν` of `2 + G`, where `G` is geometric on `{0, 1, 2, …}` with success
probability `1/4`, so that `ν {k} = (1/4) (3/4)^(k - 2)` for `k ≥ 2` and `ν {0} = ν {1} = 0`.
By Barlow's Lemma 2.16 it is the law of the time the simple random walk on the level-one graph
of the gasket, started at the corner `p₀`, needs to reach `p₁` or `p₂`: the walk first steps to
one of the two neighbours of `p₀`, and solving the first-step equations shows that the number of
further steps is geometric on `{1, 2, …}` with parameter `1/4`; that is, at each of these steps the
conditional probability of finishing, given that the walk has not finished before, is `1/4`. Since
the level-`(n + 1)` graph is made of copies of the level-one graph, the crossing time of the
level-`n` graph is then generation `n` of the Galton–Watson process with offspring law `ν`
(Barlow, Proposition 2.17), which is how this law enters the scaling of the walks on the gasket.

The moments recorded here are the inputs of the Galton–Watson moment formulas and limit
theorems: `ν` has mean `5` (`integral_crossingLaw`, `offspringMean_crossingLaw`), variance `12`
(`variance_crossingLaw`) and moments of every order (`memLp_crossingLaw`), and its generating
function is `Ψ(s) = s² / (4 − 3s)` (`pgf_crossingLaw`), which maps `(-1, 1)` to itself
(`abs_pgf_crossingLaw_lt_one`).

In the Galton–Watson process with offspring law `ν`, `c` individuals have `2 c + k` children with
probability `C(c + k - 1, k) (1/4)^c (3/4)^k`, a negative binomial law shifted by `2 c`
(`gwKernel_crossingLaw`, `gwKernel_crossingLaw_real_singleton`). In particular they have at least
`2 c` children, so generation `n` has at least `2 ^ n * j` individuals when the process starts from
`j` (`ae_two_pow_mul_le_gwKernel_pow_crossingLaw`).

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, Lemma 2.16 and
  Proposition 2.17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.SierpinskiGasket

/-- The crossing-time law `ν` of the gasket: the law of `2 + G` for `G` geometric on
`{0, 1, 2, …}` with success probability `1/4`, so that `ν {k} = (1/4) (3/4)^(k − 2)` for
`k ≥ 2`. -/
def crossingLaw : Measure ℕ :=
  (geometricMeasure unitInterval.quarter).map (· + 2)

theorem crossingLaw_def :
    crossingLaw = (geometricMeasure unitInterval.quarter).map (· + 2) :=
  (rfl)

instance : IsProbabilityMeasure crossingLaw := by
  rw [crossingLaw_def]
  infer_instance

/-- The crossing-time law gives `k + 2` the mass `(3/4)^k (1/4)`. -/
theorem crossingLaw_singleton_add_two (k : ℕ) :
    crossingLaw {k + 2} = ENNReal.ofReal ((3 / 4) ^ k * (1 / 4)) := by
  have hpre : (· + 2) ⁻¹' ({k + 2} : Set ℕ) = {k} := by
    ext j
    simp
  rw [crossingLaw_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hpre, geometricMeasure_singleton unitInterval.quarter_ne_zero]
  norm_num

/-- The crossing-time law gives `k + 2` the mass `(3/4)^k (1/4)`, as a real number. -/
theorem crossingLaw_real_singleton_add_two (k : ℕ) :
    crossingLaw.real {k + 2} = (3 / 4) ^ k * (1 / 4) := by
  rw [measureReal_def, crossingLaw_singleton_add_two, ENNReal.toReal_ofReal (by positivity)]

/-- The crossing-time law gives no mass to `0` and `1`: a crossing takes at least two steps. -/
@[simp]
theorem crossingLaw_singleton_of_lt_two {k : ℕ} (hk : k < 2) : crossingLaw {k} = 0 := by
  have hpre : (· + 2) ⁻¹' ({k} : Set ℕ) = ∅ := by
    ext j
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [crossingLaw_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hpre, measure_empty]

/-- A crossing takes at least two steps. -/
theorem ae_two_le_crossingLaw : ∀ᵐ k ∂crossingLaw, 2 ≤ k :=
  ae_iff_of_countable.2 fun _ hk ↦ not_lt.1 fun h ↦ hk (crossingLaw_singleton_of_lt_two h)

/-- The crossing-time law has mean `5`, in `[0, ∞]`. -/
theorem offspringMean_crossingLaw : crossingLaw.offspringMean = 5 := by
  rw [Measure.offspringMean_def, crossingLaw_def,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [lintegral_add_right _ measurable_const, lintegral_cast_geometricMeasure, lintegral_const,
    measure_univ, mul_one]
  norm_num

/-- The crossing-time law has mean `5`. -/
theorem integral_crossingLaw : ∫ k, (k : ℝ) ∂crossingLaw = 5 := by
  rw [Measure.integral_natCast_eq_toReal_lintegral, ← Measure.offspringMean_def,
    offspringMean_crossingLaw]
  norm_num

/-- The crossing-time law has moments of every finite order. -/
theorem memLp_crossingLaw (q : ℝ≥0) : MemLp (fun k : ℕ => (k : ℝ)) q crossingLaw := by
  have hgeom : MemLp (fun k : ℕ => (k : ℝ)) q
      (geometricMeasure unitInterval.quarter) := by
    rw [geometricMeasure_eq_negativeBinomialMeasure_one _ unitInterval.quarter_ne_zero]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_of_countable _).aemeasurable).1 (memLp_id_map_cast_negativeBinomialMeasure q)
  rw [crossingLaw_def, memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  convert hgeom.add (memLp_const (2 : ℝ)) using 1
  ext k
  simp

/-- The crossing-time law has variance `12`. -/
theorem variance_crossingLaw : Var[fun k : ℕ => (k : ℝ); crossingLaw] = 12 := by
  rw [crossingLaw_def, variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  have h : (fun k : ℕ => (k : ℝ)) ∘ (· + 2) = fun k : ℕ => (k : ℝ) + 2 := by
    ext k
    simp
  rw [h, variance_add_const (measurable_of_countable _).aestronglyMeasurable,
    variance_natCast_geometricMeasure]
  norm_num

/-- The generating function of the crossing-time law is `Ψ(s) = s² / (4 − 3s)`, on the disc of
convergence `|s| < 4/3` of its power series. -/
theorem pgf_crossingLaw {s : ℝ} (hs : |s| < 4 / 3) :
    pgf id crossingLaw s = s ^ 2 / (4 - 3 * s) := by
  have hs' : |(1 - (unitInterval.quarter : ℝ)) * s| < 1 := by
    rw [abs_mul]
    norm_num
    linarith
  have hgeom := pgf_geometricMeasure unitInterval.quarter_ne_zero hs'
  rw [pgf_def, unitInterval.coe_quarter] at hgeom
  rw [crossingLaw_def, pgf_map (measurable_of_countable _).aemeasurable, pgf_def]
  simp only [pow_add]
  rw [integral_mul_const]
  simp only [id_eq] at hgeom
  rw [hgeom]
  field_simp
  ring

/-- The generating function `Ψ` of the crossing-time law maps `(-1, 1)` to itself. -/
theorem abs_pgf_crossingLaw_lt_one {s : ℝ} (hs : |s| < 1) : |pgf id crossingLaw s| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  rw [pgf_crossingLaw (hs.trans (by norm_num)),
    abs_of_nonneg (div_nonneg (sq_nonneg s) (by linarith)),
    div_lt_one (by linarith)]
  nlinarith

/-! ### The Galton–Watson process with offspring law `crossingLaw` -/

/-- The children of `c` individuals are `2 c` in number plus a negative binomial number. -/
theorem gwKernel_crossingLaw (c : ℕ) :
    crossingLaw.gwKernel c = (negativeBinomialMeasure c (1 / 4)).map (2 * c + ·) := by
  rw [Measure.gwKernel_apply, crossingLaw_def]
  simp_rw [Nat.add_comm _ 2]
  rw [Measure.convolutionPower_map_add,
    geometricMeasure_convolutionPower unitInterval.quarter_ne_zero, unitInterval.coe_quarter,
    smul_eq_mul, Nat.mul_comm]

/-- `c` individuals have `2 c + k` children with probability `C(c + k - 1, k) (1/4)^c (3/4)^k`. -/
theorem gwKernel_crossingLaw_real_singleton (c k : ℕ) :
    (crossingLaw.gwKernel c).real {2 * c + k} =
      ((c + k - 1).choose k : ℝ) * (1 / 4) ^ c * (3 / 4) ^ k := by
  have hpre : (2 * c + ·) ⁻¹' ({2 * c + k} : Set ℕ) = {k} := by
    ext
    simp
  rw [gwKernel_crossingLaw, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre,
    negativeBinomialMeasure_real_singleton_natCast (by norm_num) (by norm_num)]
  norm_num

/-- `c` individuals have at least `2 c` children. -/
theorem ae_two_mul_le_gwKernel_crossingLaw (c : ℕ) :
    ∀ᵐ t ∂crossingLaw.gwKernel c, 2 * c ≤ t :=
  Measure.ae_mul_le_gwKernel ae_two_le_crossingLaw c

/-- Generation `n` has at least `2 ^ n * j` individuals when the process starts from `j`. -/
theorem ae_two_pow_mul_le_gwKernel_pow_crossingLaw (n j : ℕ) :
    ∀ᵐ t ∂(crossingLaw.gwKernel ^ n) j, 2 ^ n * j ≤ t :=
  Measure.ae_pow_mul_le_gwKernel_pow ae_two_le_crossingLaw n j

/-- The probability that generation `n + 1` has `t` individuals when the process starts from `j`, as
a sum over the number `c` of individuals of generation `n`. As `c` individuals have at least `2 c`
children, only the `c` with `c ≤ t / 2` contribute. -/
theorem gwKernel_pow_succ_crossingLaw_real_singleton (n j t : ℕ) :
    ((crossingLaw.gwKernel ^ (n + 1)) j).real {t} =
      ∑ c ∈ Finset.range (t / 2 + 1),
        ((crossingLaw.gwKernel ^ n) j).real {c} * (crossingLaw.gwKernel c).real {t} := by
  have hzero (c : ℕ) (hc : c ∉ Finset.range (t / 2 + 1)) :
      (crossingLaw.gwKernel c) {t} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_two_mul_le_gwKernel_crossingLaw c))
    simp only [Finset.mem_range, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hc hx ⊢
    omega
  rw [measureReal_def, Kernel.pow_add_apply_eq_tsum, pow_one,
    tsum_eq_sum (s := Finset.range (t / 2 + 1)) fun c hc ↦ by rw [hzero c hc, mul_zero],
    ENNReal.toReal_sum fun c _ ↦ by finiteness]
  simp only [ENNReal.toReal_mul, measureReal_def]

end TauCeti.SierpinskiGasket
