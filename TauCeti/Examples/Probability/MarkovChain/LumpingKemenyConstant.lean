/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.KemenyConstant

/-!
# Lumping and Kemeny's constant: checks

Worked values of `trace Z` for a chain and a lumped chain, for
`ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`.

* The walk on the cycle of length `6`, lumped by the distance from `0` onto the reflecting path on
  `4` sites: `35 / 6` and `19 / 6`; the difference `8 / 3` is at least `1`.
* The walk on the cube `{0, 1}³`, lumped by the number of ones onto the Ehrenfest chain: `29 / 4`
  and `11 / 4`; the difference `9 / 2` is at least `2`. The vertices are numbered by their binary
  digits.
* A periodic chain that is not reversible: the walk on `ℤ / 4` stepping `+1` with probability
  `2 / 3` and `-1` with probability `1 / 3`, lumped by parity: `23 / 10` and `1 / 2`; the difference
  `9 / 5` is at least `1`.
* The map has to be surjective, and irreducibility, or the invertibility of `1 - P + Π`, is needed:
  for the bound, and for the invertibility to pass to the lumped chain.

The matrices have rational entries, so an inverse of `1 - P + Π` is checked by a finite computation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal NNRat Matrix

namespace TauCeti.Examples.LumpingKemenyConstant

variable {m n : ℕ}

/-- The Markov chain on `Fin n` with a given matrix of rational transition probabilities. -/
def chain (A : Matrix (Fin n) (Fin n) ℚ≥0) (hA : ∀ i, ∑ j, A i j = 1) : Kernel (Fin n) (Fin n) :=
  Matrix.rowStochastic.toKernel ⟨A.map ((↑) : ℚ≥0 → ℝ≥0), Matrix.mem_rowStochastic_iff_sum.2
    ⟨fun _ _ ↦ zero_le, fun i ↦ by
      simpa using congrArg (NNRat.castHom ℝ≥0) (hA i)⟩⟩

variable {A : Matrix (Fin n) (Fin n) ℚ≥0} {hA : ∀ i, ∑ j, A i j = 1}

instance : IsMarkovKernel (chain A hA) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

theorem chain_apply_singleton (i j : Fin n) : chain A hA i {j} = ((A i j : ℝ≥0) : ENNReal) := by
  simp [chain]

theorem transitionMatrix_chain (i j : Fin n) : (chain A hA).transitionMatrix i j = A i j := by
  rw [Kernel.transitionMatrix_apply, measureReal_def, chain_apply_singleton, ENNReal.coe_toReal]
  norm_cast

/-- The block-transition identity for rational matrices. -/
theorem isLumping_chain {B : Matrix (Fin m) (Fin m) ℚ≥0} {hB : ∀ i, ∑ j, B i j = 1}
    {f : Fin n → Fin m} (h : ∀ i t, ∑ j with f j = t, A i j = B (f i) t) :
    (chain A hA).IsLumping f (chain B hB) := by
  refine Kernel.isLumping_def.2 fun i t ↦ ?_
  have hfib : (↑(Finset.univ.filter fun j ↦ f j = t) : Set (Fin n)) = f ⁻¹' {t} := by
    ext j
    simp
  rw [chain_apply_singleton, ← h i t, ← hfib, ← sum_measure_singleton]
  simp only [chain_apply_singleton]
  rw [← ENNReal.ofNNReal_finsetSum]
  exact congrArg _ (map_sum (NNRat.castHom ℝ≥0) _ _).symm

/-- If `N` is a rational right inverse of `1 - P + Π`, with `Π` for the point mass at `0`, then
`1 - P + Π` is invertible and `trace Z = trace N - 1`. -/
theorem trace_chain {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ≥0} {hA : ∀ i, ∑ j, A i j = 1}
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) {q : ℚ}
    (h : ∀ i j, ∑ k, ((if i = k then 1 else 0) - (A i k : ℚ) + if k = 0 then 1 else 0) * N k j =
      if i = j then 1 else 0) (hq : ∑ i, N i i = q + 1) :
    IsUnit (1 - (chain A hA).transitionMatrix + (Measure.dirac 0).stationaryMatrix) ∧
      ((chain A hA).fundamentalMatrix (Measure.dirac 0)).trace = q := by
  set M := 1 - (chain A hA).transitionMatrix + (Measure.dirac 0).stationaryMatrix with hM
  have hcast (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℚ) : ℝ) = if p then 1 else 0 := by
    split_ifs <;> simp
  have hMN : M * N.map ((↑) : ℚ → ℝ) = 1 := by
    ext i j
    have := congrArg ((↑) : ℚ → ℝ) (h i j)
    push_cast at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ (this.trans (hcast _))
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hM, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, transitionMatrix_chain,
      Measure.stationaryMatrix_apply, measureReal_def, Measure.dirac_apply]
    simp only [hcast, Matrix.map_apply, Set.indicator, Set.mem_singleton_iff,
      eq_comm (a := (0 : Fin _)), Pi.one_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero]
  refine ⟨IsUnit.of_mul_eq_one _ hMN, ?_⟩
  have hN : ∑ i, (N i i : ℝ) = q + 1 := by exact_mod_cast congrArg ((↑) : ℚ → ℝ) hq
  rw [Kernel.fundamentalMatrix_def, ← hM, Matrix.inv_eq_right_inv hMN, Matrix.trace_sub]
  simp [Matrix.trace, hN]

/-! ### The cycle of length `6` onto the reflecting path -/

/-- The simple random walk on the cycle of length `6`. -/
def cycle : Kernel (Fin 6) (Fin 6) :=
  chain (fun i j ↦ if j = i + 1 ∨ i = j + 1 then 1 / 2 else 0) (by decide +kernel)

/-- The simple random walk on the path `0 — 1 — 2 — 3`, reflected at both ends. -/
def path : Kernel (Fin 4) (Fin 4) :=
  chain !![0, 1, 0, 0; 1 / 2, 0, 1 / 2, 0; 0, 1 / 2, 0, 1 / 2; 0, 0, 1, 0] (by decide +kernel)

/-- The distance from `0` on the cycle of length `6`. -/
def dist : Fin 6 → Fin 4 := ![0, 1, 2, 3, 2, 1]

theorem isLumping_cycle : cycle.IsLumping dist path :=
  isLumping_chain (by decide +kernel)

theorem trace_cycle : (cycle.fundamentalMatrix (Measure.dirac 0)).trace = 35 / 6 := by
  have h := (trace_chain (q := 35 / 6) (A := fun i j : Fin 6 ↦ if j = i + 1 ∨ i = j + 1 then 1 / 2
    else 0) (hA := by decide +kernel) (fun i j ↦
      (![35 / 36, 5 / 36, -13 / 36, -19 / 36, -13 / 36, 5 / 36] : Fin 6 → ℚ) (j - i) -
      (![35 / 36, 5 / 36, -13 / 36, -19 / 36, -13 / 36, 5 / 36] : Fin 6 → ℚ) j + 1 / 6)
    (by decide +kernel) (by decide +kernel)).2
  exact h.trans (by norm_num)

theorem trace_path : (path.fundamentalMatrix (Measure.dirac 0)).trace = 19 / 6 :=
  (trace_chain (q := 19 / 6) !![1 / 6, 1 / 3, 1 / 3, 1 / 6; -2 / 3, 2 / 3, 2 / 3, 1 / 3;
    -7 / 6, -1 / 3, 5 / 3, 5 / 6; -4 / 3, -2 / 3, 4 / 3, 5 / 3]
    (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

/-! ### The cube onto the Ehrenfest chain -/

/-- The number of ones among the three binary digits. -/
def ones : Fin 8 → Fin 4 := ![0, 1, 1, 2, 1, 2, 2, 3]

/-- The transition probabilities of the walk on the cube: flip one of the three digits. -/
def cubeMatrix : Matrix (Fin 8) (Fin 8) ℚ≥0 := fun i j ↦ if ones (i ^^^ j) = 1 then 1 / 3 else 0

/-- The simple random walk on the cube `{0, 1}³`. -/
def cube : Kernel (Fin 8) (Fin 8) := chain cubeMatrix (by decide +kernel)

/-- The Ehrenfest chain with three balls. -/
def ehrenfest : Kernel (Fin 4) (Fin 4) :=
  chain !![0, 1, 0, 0; 1 / 3, 0, 2 / 3, 0; 0, 2 / 3, 0, 1 / 3; 0, 0, 1, 0] (by decide +kernel)

theorem isLumping_cube : cube.IsLumping ones ehrenfest :=
  isLumping_chain (by decide +kernel)

theorem trace_cube : (cube.fundamentalMatrix (Measure.dirac 0)).trace = 29 / 4 :=
  (trace_chain (q := 29 / 4) (fun i j ↦
    (![29 / 32, 1 / 32, -7 / 32, -11 / 32] : Fin 4 → ℚ) (ones (i ^^^ j)) -
      (![29 / 32, 1 / 32, -7 / 32, -11 / 32] : Fin 4 → ℚ) (ones j) + 1 / 8)
    (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

theorem trace_ehrenfest : (ehrenfest.fundamentalMatrix (Measure.dirac 0)).trace = 11 / 4 :=
  (trace_chain (q := 11 / 4) !![1 / 8, 3 / 8, 3 / 8, 1 / 8; -3 / 4, 3 / 4, 3 / 4, 1 / 4;
    -1, 0, 3 / 2, 1 / 2; -9 / 8, -3 / 8, 9 / 8, 11 / 8]
    (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

/-! ### A periodic chain that is not reversible -/

/-- The walk on `ℤ / 4` stepping `+1` with probability `2 / 3` and `-1` with probability `1 / 3`. -/
def rotation : Kernel (Fin 4) (Fin 4) :=
  chain (fun i j ↦ if j = i + 1 then 2 / 3 else if i = j + 1 then 1 / 3 else 0) (by decide +kernel)

/-- The chain that exchanges two states. -/
def exchange : Kernel (Fin 2) (Fin 2) := chain !![0, 1; 1, 0] (by decide +kernel)

theorem isLumping_rotation : rotation.IsLumping ![0, 1, 0, 1] exchange :=
  isLumping_chain (by decide +kernel)

theorem trace_rotation : (rotation.fundamentalMatrix (Measure.dirac 0)).trace = 23 / 10 :=
  (trace_chain (q := 23 / 10) (fun i j ↦
    (![23 / 40, 1 / 40, -13 / 40, -11 / 40] : Fin 4 → ℚ) (j - i) -
      (![23 / 40, 1 / 40, -13 / 40, -11 / 40] : Fin 4 → ℚ) j + 1 / 4)
    (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

theorem trace_exchange : (exchange.fundamentalMatrix (Measure.dirac 0)).trace = 1 / 2 :=
  (trace_chain (q := 1 / 2) !![1 / 2, 1 / 2; 0, 1]
    (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

/-! ### The hypotheses -/

/-- The uniform chain on two states. -/
def uniform : Kernel (Fin 2) (Fin 2) := chain (fun _ _ ↦ 1 / 2) (by decide +kernel)

/-- A chain on three states that is uniform on the closed class `{0, 1}`. -/
def extended : Kernel (Fin 3) (Fin 3) :=
  chain !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 1 / 4, 0, 3 / 4] (by decide +kernel)

/-- The map has to be surjective: for the inclusion of `{0, 1}` in `{0, 1, 2}` the block-transition
identity holds, but `5 + (2 - 3) / 2 > 1`. -/
theorem not_surjective : uniform.IsLumping ![0, 1] extended ∧
    (uniform.fundamentalMatrix (Measure.dirac 0)).trace = 1 ∧
    (extended.fundamentalMatrix ((Measure.dirac 0).map ![0, 1])).trace = 5 := by
  refine ⟨isLumping_chain (by decide +kernel), ?_, ?_⟩
  · exact (trace_chain (q := 1) !![1 / 2, 1 / 2; -1 / 2, 3 / 2]
      (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)
  · rw [Measure.map_dirac' (measurable_of_finite _)]
    exact (trace_chain (q := 5) !![1 / 2, 1 / 2, 0; -1 / 2, 3 / 2, 0; -3 / 2, -3 / 2, 4]
      (by decide +kernel) (by decide +kernel)).2.trans (by norm_num)

/-- For the identity kernel on two states `1 - P + Π = Π` is not invertible. -/
theorem not_isUnit_id_two (π : Measure (Fin 2)) :
    ¬IsUnit (1 - (Kernel.id : Kernel (Fin 2) (Fin 2)).transitionMatrix + π.stationaryMatrix) := by
  rw [Kernel.transitionMatrix_id, sub_self, zero_add, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fin_two]
  simp [Measure.stationaryMatrix_apply, mul_comm]

/-- Surjectivity is also needed for the invertibility of `1 - P + Π` to pass to the lumped chain:
the inclusion of one state in the identity kernel on two states. -/
theorem not_surjective_isUnit (ν : Measure (Fin 2)) :
    (Kernel.id : Kernel (Fin 1) (Fin 1)).IsLumping (fun _ ↦ (0 : Fin 2)) Kernel.id ∧
      IsUnit (1 - (Kernel.id : Kernel (Fin 1) (Fin 1)).transitionMatrix +
        (Measure.dirac 0).stationaryMatrix) ∧
      ¬IsUnit (1 - (Kernel.id : Kernel (Fin 2) (Fin 2)).transitionMatrix + ν.stationaryMatrix) := by
  refine ⟨Kernel.isLumping_def.2 fun x t ↦ ?_, ?_, not_isUnit_id_two ν⟩
  · rw [Kernel.id_apply, Kernel.id_apply, Measure.dirac_apply, Measure.dirac_apply]
    rfl
  · rw [Kernel.transitionMatrix_id, sub_self, zero_add, Matrix.isUnit_iff_isUnit_det]
    simp [Measure.stationaryMatrix_apply]

/-- Irreducibility is needed: the identity kernel on two states lumps onto one point, but
`0 + (2 - 1) / 2 > -1`. -/
theorem not_irreducible (π : Measure (Fin 2)) [IsProbabilityMeasure π] :
    (Kernel.id : Kernel (Fin 2) (Fin 2)).IsLumping (fun _ ↦ (0 : Fin 1)) Kernel.id ∧
    ((Kernel.id : Kernel (Fin 1) (Fin 1)).fundamentalMatrix (π.map fun _ ↦ 0)).trace = 0 ∧
    ((Kernel.id : Kernel (Fin 2) (Fin 2)).fundamentalMatrix π).trace = -1 := by
  refine ⟨Kernel.isLumping_def.2 fun x t ↦ by simp [Kernel.id_apply, Subsingleton.elim t 0],
    ?_, ?_⟩
  · rw [Kernel.fundamentalMatrix_def, Kernel.transitionMatrix_id]
    simp [Matrix.trace]
  · rw [Kernel.fundamentalMatrix_of_not_isUnit (not_isUnit_id_two π)]
    simp [Matrix.trace, Measure.stationaryMatrix_apply]

end TauCeti.Examples.LumpingKemenyConstant
