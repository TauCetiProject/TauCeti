/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpectralGap
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Flow
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import TauCeti.Examples.Combinatorics.ElectricalNetwork.BirthDeath
import TauCeti.Examples.Combinatorics.ElectricalNetwork.DirichletEigenvalue
import TauCeti.Examples.Combinatorics.ElectricalNetwork.SaddleLimit

/-!
# The Poincaré inequality from hitting times and the spectral gap on small networks

For a network with spectral gap `γ`, stationary law `π` and principal Dirichlet eigenvalue `λ_B`,
the bounds `1 / max_y E_y τ_z ≤ γ ≤ λ_B / π(B)` are compared with the value of `γ`.

* On the unit edge `01` with a unit loop at `0`, `E_0 τ_1 = 2` and the potential `f = (1, 0)` has
  `∑ x, c x * f x ^ 2 = 2` and energy `1`: the bound
  `TauCeti.ElectricalNetwork.sum_weight_mul_sq_le_iSup_meanHittingTime_mul` is an equality when a
  single vertex lies outside the target.
* On the triangle with conductances `c(0, 1) = 1`, `c(0, 2) = 2` and `c(1, 2) = 3` and a unit loop
  at `2`, the mean hitting times of `2` are `E_0 τ_2 = 16 / 11` and `E_1 τ_2 = 15 / 11`, so the
  spectral gap of the walk is at least `11 / 16 = 0.6875`. For the potential `(1, 0, 0)` the
  Poincaré inequality with the constant `16 / 11` reads `30 / 13 ≤ 48 / 11`.
* On the same triangle the eigenvalue equation has a nonconstant solution only for the roots of
  `72 l² - 204 l + 143`, so `γ = (17 - √3) / 12 ≈ 1.2723`. The upper bound from `B = {2}`, of
  stationary mass `6 / 13`, reads `(17 - √3) / 26 ≤ 1 - 1 / (2 √3)`, that is,
  `0.5872 ≤ 0.7113`.
* On the two-well network `γ` lies in `[0.0030, 0.0031]`, between
  `1 / max_y E_y τ_4 = 5 / 2541 ≈ 0.0020` and `λ_{4} / π {4}`, which lies in `[0.0032, 0.0033]`. So
  the upper bound exceeds `γ` by at most a tenth, and the lower bound is off by a factor of about
  `3 / 2`.

## The hypotheses

* The lower bound `1 ≤ γ * max_y E_y τ_z` fails with a single vertex, where `γ` is the junk value
  `0`.
* The upper bound `γ * π(B) ≤ λ_B` fails on a network that is not connected: with the unit edge `01`
  and an isolated vertex `2`, the gap is `2` and `π {0, 1} = 1`, while `λ_{0, 1}` is the junk value
  `0`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.ElectricalNetworkSpectralGap

open TauCeti ElectricalNetwork
open ElectricalNetworkEscapeProbability (loopEdge loopEdge_cond)
open ElectricalNetworkCapacity (triangle triangle_cond preconnected_triangle
  weight_triangle)
open ElectricalNetworkTwoWell
open ElectricalNetworkFlow (unitEdgeAndPoint unitEdgeAndPoint_cond)

/-! ### Equality in the energy bound -/

/-- **Equality in the energy bound**: on the unit edge with a unit loop at `0`, the potential
`(1, 0)` satisfies `∑ x, c x * f x ^ 2 = E_0 τ_1 * D(f)`. -/
theorem sum_weight_mul_sq_loopEdge :
    ENNReal.ofReal (∑ x, loopEdge.weight x * (![1, 0] : Fin 2 → ℝ) x ^ 2) =
      loopEdge.walk.meanHittingTime (Measure.dirac 0) {1} *
        ENNReal.ofReal (loopEdge.dirichletEnergy ![1, 0]) := by
  rw [ElectricalNetworkHittingTime.meanHittingTime_loopEdge]
  norm_num [weight_eq_sum, loopEdge_cond, dirichletEnergy_def]

/-! ### The weighted triangle -/

/-- On the triangle the mean hitting times of `2` are `16 / 11` from `0` and `15 / 11` from `1`. -/
theorem toReal_meanHittingTime_triangle :
    (fun x => (triangle.walk.meanHittingTime (Measure.dirac x) {2}).toReal) =
      ![16 / 11, 15 / 11, 0] := by
  have hw : ∀ x, 0 < triangle.weight x := by
    intro x
    rw [weight_triangle]
    fin_cases x <;> norm_num
  refine ((Kernel.eq_toReal_meanHittingTime_iff fun x => ?_).2 ⟨by simp, fun x hx => ?_⟩).symm
  · exact (Kernel.reaches_def x 2).1
      (triangle.reaches_walk_of_reachable (preconnected_triangle x 2))
  · simp_rw [measureReal_def, triangle.toReal_walk_apply_singleton (hw x)]
    fin_cases x
    · norm_num [weight_triangle, triangle_cond, Fin.sum_univ_three]
    · norm_num [weight_triangle, triangle_cond, Fin.sum_univ_three]
    · simp at hx

/-- **The spectral gap of the triangle** is at least `11 / 16 = 1 / max_y E_y τ_2`. -/
theorem le_spectralGap_triangle :
    11 / 16 ≤ triangle.walk.spectralGap triangle.stationaryMeasure := by
  have h := triangle.one_le_spectralGap_mul_iSup_meanHittingTime preconnected_triangle 2
  have hT : ⨆ y, triangle.walk.meanHittingTime (Measure.dirac y) {2} ≤
      ENNReal.ofReal (16 / 11) := by
    refine iSup_le fun y => ?_
    rw [← ENNReal.ofReal_toReal (triangle.meanHittingTime_walk_ne_top preconnected_triangle y 2)]
    refine ENNReal.ofReal_le_ofReal ((congrFun toReal_meanHittingTime_triangle y).trans_le ?_)
    fin_cases y <;> norm_num
  have h' := h.trans (mul_le_mul_right hT _)
  rw [← ENNReal.ofReal_mul Kernel.spectralGap_nonneg, ENNReal.one_le_ofReal] at h'
  linarith

/-- On the triangle the weighted sum of squared deviations of the potential `(1, 0, 0)` from its
weighted average is `30 / 13`. -/
theorem sum_weight_mul_sub_sq_triangle :
    ∑ x, triangle.weight x * ((![1, 0, 0] : Fin 3 → ℝ) x -
      (∑ y, triangle.weight y * (![1, 0, 0] : Fin 3 → ℝ) y) / triangle.totalWeight) ^ 2 =
        30 / 13 := by
  norm_num [Fin.sum_univ_three, totalWeight_def, weight_triangle]

/-- The energy of the potential `(1, 0, 0)` on the triangle is `3`, so the Poincaré inequality with
the constant `max_y E_y τ_2 = 16 / 11` bounds `30 / 13` by `48 / 11`. -/
theorem dirichletEnergy_triangle : triangle.dirichletEnergy ![1, 0, 0] = 3 := by
  norm_num [dirichletEnergy_def, Fin.sum_univ_three, triangle_cond]

/-- An eigenvalue of the triangle that is not a root of `72 l² - 204 l + 143` has only constant
eigenfunctions. -/
private theorem eq_of_eigenfunction_triangle {l : ℝ} {f : Fin 3 → ℝ}
    (hl : 72 * l ^ 2 - 204 * l + 143 ≠ 0)
    (h : ∀ x, ∑ y, triangle.cond x y * (f x - f y) = l * triangle.weight x * f x) (x : Fin 3) :
    f x = f 0 := by
  have e0 : 1 * (f 0 - f 1) + 2 * (f 0 - f 2) = l * 3 * f 0 := by
    simpa [triangle_cond, Fin.sum_univ_three, weight_triangle] using h 0
  have e1 : 1 * (f 1 - f 0) + 3 * (f 1 - f 2) = l * 4 * f 1 := by
    simpa [triangle_cond, Fin.sum_univ_three, weight_triangle] using h 1
  have e2 : 2 * (f 2 - f 0) + 3 * (f 2 - f 1) = l * 6 * f 2 := by
    simpa [triangle_cond, Fin.sum_univ_three, weight_triangle] using h 2
  -- The determinant of the system is `-l (72 l² - 204 l + 143)`, so `l * f = 0`.
  have h0 : (72 * l ^ 2 - 204 * l + 143) * (l * f 0) = 0 := by
    linear_combination -((4 - 4 * l) * (5 - 6 * l) - 9) * e0 - (11 - 6 * l) * e1 -
      (11 - 8 * l) * e2
  have h1 : (72 * l ^ 2 - 204 * l + 143) * (l * f 1) = 0 := by
    linear_combination -(11 - 6 * l) * e0 - ((3 - 3 * l) * (5 - 6 * l) - 4) * e1 -
      (11 - 9 * l) * e2
  replace h0 := (mul_eq_zero.1 h0).resolve_left hl
  replace h1 := (mul_eq_zero.1 h1).resolve_left hl
  fin_cases x
  · rfl
  · simp only [Fin.mk_one]
    linarith
  · simp only [Fin.reduceFinMk]
    linarith

/-- **The spectral gap of the triangle** is `(17 - √3) / 12`, the least root of
`72 l² - 204 l + 143`. -/
theorem spectralGap_triangle :
    triangle.walk.spectralGap triangle.stationaryMeasure = (17 - √3) / 12 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (triangle.isLeast_spectralGap_of_preconnected preconnected_triangle).unique
    ⟨⟨![8 * √3 - 4, 9 * √3 - 21, 16 - 10 * √3], ⟨0, 1, fun h => ?_⟩, fun x => ?_⟩, ?_⟩
  · have h17 : √3 = 17 := by
      have h' : 8 * √3 - 4 = 9 * √3 - 21 := by simpa using h
      linarith
    norm_num [h17] at h3
  · fin_cases x <;> simp [triangle_cond, Fin.sum_univ_three, weight_triangle] <;> linarith
  · rintro l ⟨f, ⟨x, y, hxy⟩, h⟩
    by_contra! hlt
    have hq : 0 < 72 * l ^ 2 - 204 * l + 143 := by
      have h0 := Real.sqrt_nonneg 3
      nlinarith
    have hc := eq_of_eigenfunction_triangle hq.ne' h
    exact hxy ((hc x).trans (hc y).symm)

/-- On the triangle the product `γ * π(B)` for `B = {2}` is `(17 - √3) / 26`. It is compared with
`λ_B` in `spectralGap_mul_measureReal_lt_dirichletEigenvalue_triangle`. -/
theorem spectralGap_mul_measureReal_triangle :
    triangle.walk.spectralGap triangle.stationaryMeasure * triangle.stationaryMeasure.real {2} =
      (17 - √3) / 26 := by
  rw [spectralGap_triangle, measureReal_stationaryMeasure_singleton]
  norm_num [weight_triangle, totalWeight_def, Fin.sum_univ_three]
  ring

/-- On the triangle `(17 - √3) / 26 < 1 - 1 / (2 √3)`: the bound `γ * π(B) ≤ λ_B` for `B = {2}` is
strict. -/
theorem spectralGap_mul_measureReal_lt_dirichletEigenvalue_triangle :
    triangle.walk.spectralGap triangle.stationaryMeasure * triangle.stationaryMeasure.real {2} <
      triangle.dirichletEigenvalue {2} := by
  rw [spectralGap_mul_measureReal_triangle, ElectricalNetworkCapacity.dirichletEigenvalue_triangle]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [lt_sub_comm, div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### The two-well network -/

/-- In the two-well network the largest mean hitting time of the well `4` is
`E_0 τ_4 = 2541 / 5`. -/
theorem iSup_meanHittingTime_twoWell :
    ⨆ y, twoWell.walk.meanHittingTime (Measure.dirac y) {4} = ENNReal.ofReal (2541 / 5) := by
  rw [← meanHittingTime_twoWell_zero_four, ← saddle_one_div_twenty,
    iSup_meanHittingTime_saddle (by norm_num)]

/-- An eigenvalue of the two-well network below `3 / 1000` has only constant eigenfunctions. -/
private theorem eq_of_eigenfunction_twoWell {l : ℝ} {f : Fin 5 → ℝ} (hl : l < 3 / 1000)
    (h : ∀ x, ∑ y, twoWell.cond x y * (f x - f y) = l * twoWell.weight x * f x) (x : Fin 5) :
    f x = f 0 := by
  have e0 : f 0 - f 1 = l * 11 * f 0 := by
    simpa [twoWell_cond, Fin.sum_univ_five, weight_twoWell] using h 0
  have e1 : f 1 - f 0 + 1 / 20 * (f 1 - f 2) = l * (21 / 20) * f 1 := by
    simpa [twoWell_cond, Fin.sum_univ_five, weight_twoWell] using h 1
  have e2 : 1 / 20 * (f 2 - f 1) + 1 / 20 * (f 2 - f 3) = l * (1 / 10) * f 2 := by
    simpa [twoWell_cond, Fin.sum_univ_five, weight_twoWell] using h 2
  have e3 : 1 / 20 * (f 3 - f 2) + (f 3 - f 4) = l * (21 / 20) * f 3 := by
    simpa [twoWell_cond, Fin.sum_univ_five, weight_twoWell] using h 3
  have e4 : f 4 - f 3 = l * 21 * f 4 := by
    simpa [twoWell_cond, Fin.sum_univ_five, weight_twoWell] using h 4
  -- Along the path the equations at `0, 1, 2, 3` determine `f` from `f 0`.
  have h1 : f 1 = (1 - 11 * l) * f 0 := by linarith
  have h2 : f 2 = (1 - 252 * l + 231 * l ^ 2) * f 0 := by
    rw [h1] at e1
    linear_combination -20 * e1
  have h3 : f 3 = (1 - 495 * l + 966 * l ^ 2 - 462 * l ^ 3) * f 0 := by
    rw [h1, h2] at e2
    linear_combination -20 * e2
  have h4 : f 4 = (1 - 2541 / 5 * l + 3045 / 2 * l ^ 2 - 7497 / 5 * l ^ 3 +
      4851 / 10 * l ^ 4) * f 0 := by
    rw [h2, h3] at e3
    linear_combination -e3
  -- The equation at `4` says that this polynomial times `l * f 0` is `0`. The polynomial is
  -- positive for `l < 3 / 1000`, so `l * f 0 = 0`, which leaves only the constants.
  have hp : 0 < 171 / 5 - 112287 / 10 * l + 330099 / 10 * l ^ 2 - 63945 / 2 * l ^ 3 +
      101871 / 10 * l ^ 4 := by
    have h4 : 0 ≤ l ^ 4 := by positivity
    nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 hl.le), sq_nonneg l]
  have hlf : l * f 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hp.ne'
    rw [h3, h4] at e4
    linear_combination -e4
  fin_cases x
  · rfl
  · simp only [Fin.mk_one]
    linear_combination h1 - 11 * hlf
  · simp only [Fin.reduceFinMk]
    linear_combination h2 + (-252 + 231 * l) * hlf
  · simp only [Fin.reduceFinMk]
    linear_combination h3 + (-495 + 966 * l - 462 * l ^ 2) * hlf
  · simp only [Fin.reduceFinMk]
    linear_combination h4 + (-2541 / 5 + 3045 / 2 * l - 7497 / 5 * l ^ 2 +
      4851 / 10 * l ^ 3) * hlf

/-- **The spectral gap of the two-well network** lies in `[0.0030, 0.0031]`. -/
theorem spectralGap_twoWell_mem_Icc :
    twoWell.walk.spectralGap twoWell.stationaryMeasure ∈ Set.Icc (0.0030 : ℝ) 0.0031 := by
  constructor
  · by_contra! hlt
    obtain ⟨f, ⟨x, y, hxy⟩, h⟩ :=
      (twoWell.isLeast_spectralGap_of_preconnected preconnected_twoWell).1
    have hc := eq_of_eigenfunction_twoWell (hlt.trans_eq (by norm_num)) h
    exact hxy ((hc x).trans (hc y).symm)
  · -- The Rayleigh quotient of the equilibrium potential of the two wells.
    have h := twoWell.spectralGap_mul_sum_weight_mul_sub_sq_le_dirichletEnergy
      (twoWell.hitBefore {0} {4})
    have hcap := twoWell.capacity_eq_dirichletEnergy (A := {0}) (B := {4}) (by simp)
    rw [Finset.coe_singleton, Finset.coe_singleton, capacity_twoWell_zero_four] at hcap
    rw [← hcap, hitBefore_twoWell] at h
    norm_num [Fin.sum_univ_five, totalWeight_def, weight_twoWell] at h
    norm_num
    linarith

/-- The stationary mass of the well `4` is `35 / 57`. -/
theorem measureReal_stationaryMeasure_twoWell_four :
    twoWell.stationaryMeasure.real {4} = 35 / 57 := by
  rw [measureReal_stationaryMeasure_singleton]
  norm_num [weight_twoWell, totalWeight_def, Fin.sum_univ_five]

/-- **The upper bound `λ_B / π(B)`** on the spectral gap of the two-well network, for `B = {4}`,
lies in `[0.0032, 0.0033]`. -/
theorem dirichletEigenvalue_div_measureReal_twoWell_mem_Icc :
    twoWell.dirichletEigenvalue {4} / twoWell.stationaryMeasure.real {4} ∈
      Set.Icc (0.0032 : ℝ) 0.0033 := by
  rw [measureReal_stationaryMeasure_twoWell_four]
  constructor
  · -- The mean time to cross from `0` to `4` bounds the eigenvalue below by `5 / 2541`.
    have h := one_le_dirichletEigenvalue_mul_meanHittingTime_saddle
      (e := 1 / 20) (by norm_num)
    rw [saddle_one_div_twenty, meanHittingTime_twoWell_zero_four,
      ← ENNReal.ofReal_mul (twoWell.dirichletEigenvalue_nonneg _), ENNReal.one_le_ofReal] at h
    norm_num
    linarith
  · -- The Rayleigh quotient of the equilibrium potential of the two wells.
    have h := dirichletEigenvalue_mul_sum_weight_mul_hitBefore_singleton_sq_le_capacity
      (N := twoWell) (B := {4}) 0
    rw [Finset.coe_singleton, hitBefore_twoWell, capacity_twoWell_zero_four] at h
    norm_num [Fin.sum_univ_five, weight_twoWell] at h
    norm_num
    linarith

/-! ### The hypotheses -/

/-- **Non-example: one vertex.** On a network with a single vertex the spectral gap times the
largest mean hitting time is `0`, so it is not at least `1`. -/
theorem spectralGap_mul_iSup_meanHittingTime_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] [MeasurableSpace V] [MeasurableSingletonClass V] (N : ElectricalNetwork V)
    (z : V) :
    ENNReal.ofReal (N.walk.spectralGap N.stationaryMeasure) *
      ⨆ y, N.walk.meanHittingTime (Measure.dirac y) {z} = 0 := by
  have h (y : V) : N.walk.meanHittingTime (Measure.dirac y) {z} = 0 :=
    Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton z) (Subsingleton.elim y z)
  simp [h]

/-- The spectral gap of the unit edge `01` with an isolated vertex `2` is `2`: the walk alternates
between `0` and `1`, which carry the stationary law. -/
theorem spectralGap_unitEdgeAndPoint :
    unitEdgeAndPoint.walk.spectralGap unitEdgeAndPoint.stationaryMeasure = 2 := by
  have hvar (f : Fin 3 → ℝ) :
      Var[f; unitEdgeAndPoint.stationaryMeasure] = (f 0 - f 1) ^ 2 / 4 := by
    rw [variance_stationaryMeasure]
    simp [Fin.sum_univ_three, totalWeight_def, weight_eq_sum, unitEdgeAndPoint_cond]
    ring
  refine Kernel.spectralGap_eq_of_dirichletForm_eq_mul_variance ⟨![1, 0, 0], ?_⟩ fun f => ?_
  · norm_num [hvar]
  · rw [hvar, dirichletForm_walk, dirichletEnergy_def]
    simp [Fin.sum_univ_three, totalWeight_def, weight_eq_sum, unitEdgeAndPoint_cond]
    ring

/-- With the isolated vertex `2` as the only vertex outside `B = {0, 1}`, the principal Dirichlet
eigenvalue is the junk value `0`. -/
theorem dirichletEigenvalue_unitEdgeAndPoint :
    unitEdgeAndPoint.dirichletEigenvalue {0, 1} = 0 := by
  refine unitEdgeAndPoint.dirichletEigenvalue_eq_zero_of_forall_weight_eq_zero fun x hx => ?_
  fin_cases x <;> simp [weight_eq_sum, Fin.sum_univ_three, unitEdgeAndPoint_cond] at hx ⊢

/-- **Non-example: a network that is not connected.** On the unit edge `01` with an isolated vertex
`2`, the bound `γ * π(B) ≤ λ_B` fails for `B = {0, 1}`: the left side is `2`, while `λ_B = 0`
(`dirichletEigenvalue_unitEdgeAndPoint`). -/
theorem spectralGap_mul_measureReal_unitEdgeAndPoint :
    unitEdgeAndPoint.walk.spectralGap unitEdgeAndPoint.stationaryMeasure *
      unitEdgeAndPoint.stationaryMeasure.real {0, 1} = 2 := by
  rw [spectralGap_unitEdgeAndPoint, ← Finset.coe_pair, ← sum_measureReal_singleton,
    Finset.sum_pair zero_ne_one]
  norm_num [measureReal_stationaryMeasure_singleton, Fin.sum_univ_three, totalWeight_def,
    weight_eq_sum, unitEdgeAndPoint_cond]

end TauCeti.Examples.ElectricalNetworkSpectralGap
