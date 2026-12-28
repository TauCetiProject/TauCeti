/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.UnitInterval.Quarter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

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
function is `Ψ(s) = s² / (4 − 3s)` for `|s| < 4/3` (`pgf_crossingLaw`), with `Ψ'(1) = 5`
(`deriv_pgf_crossingLaw_one`) and `Ψ''(1) = 32` (`iteratedDeriv_two_pgf_crossingLaw_one`).

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, Lemma 2.16 and
  Proposition 2.17.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology
open unitInterval (quarter coe_quarter quarter_ne_zero)

namespace TauCeti.SierpinskiGasket

/-- The crossing-time law `ν` of the gasket: the law of `2 + G` for `G` geometric on
`{0, 1, 2, …}` with success probability `1/4`, so that `ν {k} = (1/4) (3/4)^(k − 2)` for
`k ≥ 2`. -/
def crossingLaw : Measure ℕ :=
  (geometricMeasure quarter).map (· + 2)

theorem crossingLaw_def :
    crossingLaw = (geometricMeasure quarter).map (· + 2) :=
  (rfl)

instance : IsProbabilityMeasure crossingLaw := by
  rw [crossingLaw_def]
  infer_instance

/-- The crossing-time law gives `k + 2` the mass `(3/4)^k (1/4)`. -/
@[simp]
theorem crossingLaw_singleton_add_two (k : ℕ) :
    crossingLaw {k + 2} = ENNReal.ofReal ((3 / 4) ^ k * (1 / 4)) := by
  have hpre : (· + 2) ⁻¹' ({k + 2} : Set ℕ) = {k} := by
    ext j
    simp
  rw [crossingLaw_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    hpre, geometricMeasure_singleton quarter_ne_zero, coe_quarter]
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

/-- The crossing-time law has mean `5`, in `[0, ∞]`. -/
theorem offspringMean_crossingLaw : crossingLaw.offspringMean = 5 := by
  rw [Measure.offspringMean_def, crossingLaw_def,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [lintegral_add_right _ measurable_const, lintegral_cast_geometricMeasure, coe_quarter,
    lintegral_const, measure_univ, mul_one]
  norm_num

/-- The crossing-time law has mean `5`. -/
theorem integral_crossingLaw : ∫ k, (k : ℝ) ∂crossingLaw = 5 := by
  rw [Measure.integral_natCast_eq_toReal_lintegral, ← Measure.offspringMean_def,
    offspringMean_crossingLaw]
  norm_num

/-- The crossing-time law has moments of every finite order. -/
theorem memLp_crossingLaw (q : ℝ≥0) : MemLp (fun k : ℕ => (k : ℝ)) q crossingLaw := by
  rw [crossingLaw_def, memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  convert (memLp_natCast_geometricMeasure q).add (memLp_const (2 : ℝ)) using 1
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
    variance_natCast_geometricMeasure, coe_quarter]
  norm_num

/-- The generating function of the crossing-time law is `Ψ(s) = s² / (4 − 3s)`, on the disc of
convergence `|s| < 4/3` of its power series. -/
theorem pgf_crossingLaw {s : ℝ} (hs : |s| < 4 / 3) :
    pgf id crossingLaw s = s ^ 2 / (4 - 3 * s) := by
  have hs' : |(1 - (quarter : ℝ)) * s| < 1 := by
    rw [coe_quarter, abs_mul]
    norm_num
    linarith
  have hgeom := pgf_geometricMeasure quarter_ne_zero hs'
  rw [pgf_def] at hgeom
  rw [crossingLaw_def, pgf_map (measurable_of_countable _).aemeasurable, pgf_def]
  simp only [pow_add]
  rw [integral_mul_const]
  simp only [id_eq] at hgeom
  rw [hgeom, coe_quarter]
  field_simp
  ring

private theorem pgf_crossingLaw_eventuallyEq :
    pgf id crossingLaw =ᶠ[𝓝 1] fun s ↦ s ^ 2 / (4 - 3 * s) := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (show |(1 : ℝ)| < 4 / 3 by norm_num)] with s hs using pgf_crossingLaw hs

private theorem hasDerivAt_sq_div {s : ℝ} (hs : 4 - 3 * s ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (4 - 3 * s)) ((8 * s - 3 * s ^ 2) / (4 - 3 * s) ^ 2) s := by
  refine ((hasDerivAt_pow 2 s).fun_div (((hasDerivAt_id' s).const_mul 3).const_sub 4)
    hs).congr_deriv ?_
  norm_num
  ring

/-- `Ψ'(1) = 5`. -/
theorem deriv_pgf_crossingLaw_one : deriv (pgf id crossingLaw) 1 = 5 := by
  rw [pgf_crossingLaw_eventuallyEq.deriv_eq, (hasDerivAt_sq_div (by norm_num)).deriv]
  norm_num

/-- `Ψ''(1) = 32`. -/
theorem iteratedDeriv_two_pgf_crossingLaw_one : iteratedDeriv 2 (pgf id crossingLaw) 1 = 32 := by
  have hderiv : deriv (fun s : ℝ ↦ s ^ 2 / (4 - 3 * s)) =ᶠ[𝓝 1]
      fun s ↦ (8 * s - 3 * s ^ 2) / (4 - 3 * s) ^ 2 := by
    filter_upwards [(isOpen_ne_fun (f := fun s : ℝ ↦ 4 - 3 * s) (g := fun _ ↦ 0) (by fun_prop)
      continuous_const).mem_nhds (by norm_num)] with s hs using (hasDerivAt_sq_div hs).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, pgf_crossingLaw_eventuallyEq.deriv.deriv_eq,
    hderiv.deriv_eq]
  refine (((((hasDerivAt_id' (1 : ℝ)).const_mul 8).fun_sub
    ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3)).fun_div
      ((((hasDerivAt_id' (1 : ℝ)).const_mul 3).const_sub 4).fun_pow 2) (by norm_num)).congr_deriv
        ?_).deriv
  norm_num

end TauCeti.SierpinskiGasket
