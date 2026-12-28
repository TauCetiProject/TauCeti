/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# The offspring law of the crossing times of the Sierpiński gasket

The *crossing law* is the law `ν` of `2 + G`, where `G` is geometric on `{0, 1, 2, …}` with success
probability `1/4`, so that `ν {k} = (1/4) (3/4)^(k-2)` for `k ≥ 2` and `ν {0} = ν {1} = 0`. In
Barlow's lecture notes it is the law of the number of steps that the simple random walk on the
level-`1` graph of the Sierpiński gasket needs to go from the corner `p₀` to one of the two other
corners, and the crossing times of the higher levels are the generations of the branching process
with this offspring law. This file computes its moments and its generating function; it does not
prove these two facts about the walk.

## Main definitions

* `TauCeti.SierpinskiGasket.crossingLaw`: the law `ν`.

## Main results

* `TauCeti.SierpinskiGasket.integral_natCast_crossingLaw`: `ν` has mean `5`.
* `TauCeti.SierpinskiGasket.variance_natCast_crossingLaw`: `ν` has variance `12`.
* `TauCeti.SierpinskiGasket.memLp_natCast_crossingLaw`: `ν` has moments of every order.
* `TauCeti.SierpinskiGasket.pgf_crossingLaw`: the generating function of `ν` is
  `Ψ(s) = s² / (4 - 3 s)` for `|s| < 4/3`, with `Ψ'(1) = 5`
  (`TauCeti.SierpinskiGasket.deriv_pgf_crossingLaw_one`) and `Ψ''(1) = 32`
  (`TauCeti.SierpinskiGasket.iteratedDeriv_two_pgf_crossingLaw_one`).

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, Lemma 2.16 and
  Proposition 2.17.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.SierpinskiGasket

/-- The success probability `1/4`. -/
private def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private theorem coe_quarter : (quarter : ℝ) = 1 / 4 := rfl

private theorem quarter_ne_zero : quarter ≠ 0 := by
  simp [← unitInterval.coe_ne_zero, coe_quarter]

/-- The offspring law `ν` of the crossing times: the law of `2 + G` for `G` geometric on
`{0, 1, 2, …}` with success probability `1/4`. -/
def crossingLaw : Measure ℕ :=
  (geometricMeasure ⟨1 / 4, by norm_num, by norm_num⟩).map (· + 2)

theorem crossingLaw_def :
    crossingLaw = (geometricMeasure ⟨1 / 4, by norm_num, by norm_num⟩).map (· + 2) := (rfl)

private theorem crossingLaw_eq : crossingLaw = (geometricMeasure quarter).map (· + 2) := rfl

instance : IsProbabilityMeasure crossingLaw := by
  rw [crossingLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-! ### Masses -/

/-- `ν {k + 2} = (1/4) (3/4)^k`. -/
@[simp]
theorem crossingLaw_singleton_add_two (k : ℕ) :
    crossingLaw {k + 2} = ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) := by
  have hpre : (· + 2) ⁻¹' {k + 2} = ({k} : Set ℕ) := by ext; simp
  rw [crossingLaw_eq, Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre,
    geometricMeasure_singleton quarter_ne_zero, coe_quarter]
  norm_num [mul_comm]

/-- The crossing law does not charge `{0, 1}`: `ν {k} = 0` for `k < 2`. -/
theorem crossingLaw_singleton_of_lt_two {k : ℕ} (hk : k < 2) : crossingLaw {k} = 0 := by
  have hpre : (· + 2) ⁻¹' {k} = (∅ : Set ℕ) := by ext; simp; omega
  rw [crossingLaw_eq, Measure.map_apply (by fun_prop) (measurableSet_singleton _), hpre,
    measure_empty]

/-! ### Moments -/

/-- The crossing law has moments of every order. -/
theorem memLp_natCast_crossingLaw (p : ℝ≥0) : MemLp (Nat.cast : ℕ → ℝ) p crossingLaw := by
  have h : MemLp (Nat.cast : ℕ → ℝ) p (geometricMeasure quarter) := by
    have hint : 0 ∈ interior (integrableExpSet id ((geometricMeasure quarter).map Nat.cast)) := by
      rw [integrableExpSet_id_map_cast_geometricMeasure quarter_ne_zero, coe_quarter,
        (isOpen_lt (by fun_prop) continuous_const).interior_eq]
      norm_num
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1
      (memLp_of_mem_interior_integrableExpSet hint p)
  rw [crossingLaw_eq, memLp_map_measure_iff .of_discrete (by fun_prop)]
  convert h.add (memLp_const 2) using 1
  ext k
  simp

/-- **The crossing law has mean `5`.** -/
theorem integral_natCast_crossingLaw : ∫ k, (k : ℝ) ∂crossingLaw = 5 := by
  have h : ∫ k, (k : ℝ) ∂geometricMeasure quarter = 3 := by
    rw [← integral_map (φ := (Nat.cast : ℕ → ℝ)) (f := fun x ↦ x) (by fun_prop) (by fun_prop),
      integral_id_map_cast_geometricMeasure, coe_quarter]
    norm_num
  rw [crossingLaw_eq, integral_map (by fun_prop) .of_discrete]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [integral_add integrable_cast_geometricMeasure (integrable_const _), h, integral_const]
  norm_num

/-- **The crossing law has variance `12`.** -/
theorem variance_natCast_crossingLaw : Var[fun k : ℕ ↦ (k : ℝ); crossingLaw] = 12 := by
  rw [crossingLaw_eq, variance_map .of_discrete (by fun_prop)]
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]
  rw [variance_add_const .of_discrete, variance_natCast_geometricMeasure, coe_quarter]
  norm_num

/-! ### The generating function -/

/-- **The generating function of the crossing law** is `Ψ(s) = s² / (4 - 3 s)`, for `|s| < 4/3`. -/
theorem pgf_crossingLaw {s : ℝ} (hs : |s| < 4 / 3) :
    pgf id crossingLaw s = s ^ 2 / (4 - 3 * s) := by
  have hs' : |(1 - (quarter : ℝ)) * s| < 1 := by
    rw [coe_quarter, abs_mul]
    norm_num
    linarith
  have h := pgf_geometricMeasure quarter_ne_zero hs'
  rw [crossingLaw_eq, pgf_map (by fun_prop), pgf_def]
  simp only [pow_add, integral_mul_const]
  rw [pgf_def] at h
  have : 4 - 3 * s ≠ 0 := by linarith [(abs_lt.1 hs).2]
  simp only [id_eq] at h
  rw [h, coe_quarter]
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
