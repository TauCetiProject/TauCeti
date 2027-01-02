/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Combinatorics.Optimization.Qubit.Mixer
public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.BigOperators.Field
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.KemenyConstant.Basic

/-!
# The simple random walk on the hypercube

One step of the *simple random walk* `TauCeti.Probability.hypercubeStep n` on the hypercube
`Fin n → Bool` flips a uniform coordinate. The walk changes the parity of the number of ones at
every step, so it is periodic; the lazy walk `TauCeti.Probability.hypercubeWalk n` is its lazy
version.

Its transition matrix is `n⁻¹ A`, where `A` is the adjacency matrix of the hypercube, which is the
transverse-field mixer `TauCeti.mixer (Fin n)`. The products of spins `x ↦ ∏ i ∈ S, spin x i`, one
for each set `S` of coordinates, are eigenfunctions with eigenvalues `1 - 2 |S| / n`, so `1 - 2k/n`
is an eigenvalue of multiplicity `n.choose k`, and the eigenvalue formula for the trace of the
fundamental matrix gives Kemeny's constant `(n/2) ∑_{k=1}^n (n choose k) / k`.

## Main definitions

* `TauCeti.Probability.hypercubeStep n`: the transition kernel of the walk.

## Main statements

* `TauCeti.Probability.hypercubeStep_apply`: one step from `x` flips a uniform coordinate.
* `TauCeti.Probability.hypercubeWalk_eq_lazyKernel`: the lazy walk is the lazy version of the walk.
* `TauCeti.Probability.isReversible_hypercubeStep`: the walk is reversible for the uniform law.
* `TauCeti.Probability.transitionMatrix_hypercubeStep_mulVec_prod_spin`: the eigenfunctions.
* `TauCeti.Probability.charpoly_transitionMatrix_hypercubeStep`: the characteristic polynomial is
  `∏_{k=0}^n (X - (1 - 2k/n)) ^ (n choose k)`.
* `TauCeti.Probability.trace_fundamentalMatrix_hypercubeStep`: Kemeny's constant.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 2.3, and Example 12.16 for
  the eigenfunctions.
-/

public section

open Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Matrix NNReal

namespace TauCeti.Probability

/-- The simple random walk on the hypercube `Fin n → Bool`: at each step a uniform coordinate is
flipped. For `n = 0` there is no coordinate to flip, and the kernel is `0`. -/
noncomputable def hypercubeStep (n : ℕ) : Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.coordinateKernel (fun _ ↦ (n : ℝ≥0)⁻¹) fun _ ↦ Kernel.deterministic not .of_discrete

/-- The simple walk on the hypercube flips each coordinate at rate `1/n`. -/
theorem hypercubeStep_eq_coordinateKernel (n : ℕ) :
    hypercubeStep n = Kernel.coordinateKernel (fun _ ↦ (n : ℝ≥0)⁻¹)
      fun _ ↦ Kernel.deterministic not .of_discrete := (rfl)

/-- One step of the simple walk on the hypercube from `x` flips the coordinate `i`, for a uniform
`i`. -/
@[simp]
theorem hypercubeStep_apply (n : ℕ) (x : Fin n → Bool) :
    hypercubeStep n x = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (bitFlip i x) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [hypercubeStep_eq_coordinateKernel]
  rw [hypercubeStep_eq_coordinateKernel, Kernel.coordinateKernel_apply, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Kernel.deterministic_apply, Measure.map_dirac' (measurable_update x), bitFlip_apply,
    ENNReal.coe_inv (by exact_mod_cast hn), ENNReal.coe_natCast]

instance (n : ℕ) [NeZero n] : IsMarkovKernel (hypercubeStep n) :=
  Kernel.isMarkovKernel_coordinateKernel _ _ (Fin.sum_inv_natCast_eq_one n)

instance (n : ℕ) : IsFiniteKernel (hypercubeStep n) := by
  rw [hypercubeStep_eq_coordinateKernel]
  infer_instance

/-- One step of the simple walk on the hypercube averages a function over the `n` neighbours of the
current vertex. -/
theorem transitionMatrix_hypercubeStep_mulVec {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (hypercubeStep n).transitionMatrix *ᵥ f = fun x ↦ (∑ i, f (bitFlip i x)) / n := by
  rw [Kernel.transitionMatrix_mulVec]
  ext x
  rw [hypercubeStep_apply, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦ .of_finite]
  simp [div_eq_inv_mul]

/-- The transition probabilities of the simple walk on the hypercube: from `x` the walk moves to `y`
with probability `1/n` if `y` differs from `x` in one coordinate, and with probability `0`
otherwise. -/
theorem transitionMatrix_hypercubeStep_apply {n : ℕ} (x y : Fin n → Bool) :
    (hypercubeStep n).transitionMatrix x y = #{i | bitFlip i x = y} / n := by
  have h := congrFun (transitionMatrix_hypercubeStep_mulVec (Pi.single y 1)) x
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h]
  simp only [Pi.single_apply, sum_boole]

/-- The complexified transition matrix of the simple walk on the hypercube is `n⁻¹ A`, where the
transverse-field mixer `A = TauCeti.mixer (Fin n)` is the adjacency matrix of the hypercube. -/
theorem map_transitionMatrix_hypercubeStep (n : ℕ) :
    (hypercubeStep n).transitionMatrix.map (algebraMap ℝ ℂ) = (n : ℂ)⁻¹ • mixer (Fin n) := by
  ext x y
  rw [Matrix.map_apply, transitionMatrix_hypercubeStep_apply, Matrix.smul_apply, mixer_apply]
  simp [div_eq_inv_mul]

/-- For `n ≥ 1`, the walk `hypercubeWalk n` is the lazy version of the simple walk on the
hypercube. -/
theorem hypercubeWalk_eq_lazyKernel (n : ℕ) [NeZero n] :
    hypercubeWalk n = (hypercubeStep n).lazyKernel := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [← Kernel.transitionMatrix_apply, ← Kernel.transitionMatrix_apply,
    transitionMatrix_hypercubeWalk_apply, Kernel.transitionMatrix_lazyKernel, Matrix.smul_apply,
    Matrix.add_apply, transitionMatrix_hypercubeStep_apply, Matrix.one_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- The simple walk on the hypercube is reversible for the uniform law. -/
theorem isReversible_hypercubeStep (n : ℕ) :
    (hypercubeStep n).IsReversible (uniformOn Set.univ) := by
  rw [uniformOn_univ_pi, hypercubeStep_eq_coordinateKernel]
  refine Kernel.isReversible_coordinateKernel _ fun _ ↦
    Kernel.isReversible_iff_singleton.2 fun a b ↦ ?_
  rw [uniformOn_univ_singleton, uniformOn_univ_singleton]
  cases a <;> cases b <;> simp [Kernel.deterministic_apply]

/-- The simple walk on the hypercube is irreducible. -/
instance (n : ℕ) : Kernel.IsIrreducible Measure.count (hypercubeStep n) := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun x y ↦ ?_
  have hstep (x : Fin n → Bool) (i : Fin n) : (hypercubeStep n).Reaches x (bitFlip i x) := by
    refine Kernel.reaches_of_pos ?_
    rw [hypercubeStep_apply]
    simp [pos_iff_ne_zero]
  induction reflTransGen_of_forall_bitFlip hstep x y with
  | refl => exact Kernel.Reaches.refl x
  | tail _ h ih => exact ih.trans h

/-! ### The spectrum and Kemeny's constant -/

/-- **The eigenfunctions of the simple walk on the hypercube.** For every set `S` of coordinates,
the product of the spins over `S` is an eigenfunction, with eigenvalue `1 - 2 |S| / n`. -/
theorem transitionMatrix_hypercubeStep_mulVec_prod_spin {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    (hypercubeStep n).transitionMatrix *ᵥ (fun x ↦ ∏ i ∈ S, spin x i) =
      (1 - 2 * #S / n : ℝ) • fun x ↦ ∏ i ∈ S, spin x i := by
  have hn := NeZero.ne (n : ℝ)
  have hsum : ∑ i : Fin n, (if i ∈ S then -1 else 1 : ℝ) = n - 2 * #S := by
    rw [← sum_add_sum_compl S, sum_congr rfl fun i hi ↦ ite_eq_left hi,
      sum_congr rfl fun i hi ↦ ite_eq_right (mem_compl.1 hi)]
    simp [card_compl, Nat.cast_sub (card_finset_fin_le S)]
    ring
  ext x
  rw [transitionMatrix_hypercubeStep_mulVec]
  simp only [prod_spin_bitFlip, ← sum_mul, hsum, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The characteristic polynomial of the simple walk on the hypercube.** For `n ≥ 1`, the
eigenvalues are the numbers `1 - 2k/n` for `0 ≤ k ≤ n`, and `1 - 2k/n` has multiplicity
`n.choose k`. -/
theorem charpoly_transitionMatrix_hypercubeStep (n : ℕ) [NeZero n] :
    (hypercubeStep n).transitionMatrix.charpoly =
      ∏ k ∈ range (n + 1), (X - C (1 - 2 * k / n : ℝ)) ^ n.choose k := by
  have hn := NeZero.ne (n : ℂ)
  refine map_injective _ (algebraMap ℝ ℂ).injective ?_
  have heig (S : Finset (Fin n)) : ((n : ℂ)⁻¹ • mixer (Fin n)).mulVecLin (mixerEigenbasis _ S) =
      (1 - 2 * #S / n : ℂ) • mixerEigenbasis (Fin n) S := by
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, mixer_mulVec_mixerEigenbasis, smul_smul,
      Fintype.card_fin]
    congr 1
    field_simp
  rw [← Matrix.charpoly_map, map_transitionMatrix_hypercubeStep, ← Matrix.charpoly_mulVecLin,
    LinearMap.charpoly_eq_prod_of_apply_eq_smul _ heig, ← powerset_univ, prod_powerset,
    Polynomial.map_prod, card_univ, Fintype.card_fin]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [prod_powersetCard k univ fun k ↦ X - C (1 - 2 * k / n : ℂ), card_univ, Fintype.card_fin]
  simp

/-- **Kemeny's constant of the simple walk on the hypercube.** For `n ≥ 1` and any probability
measure `π`, the trace of the fundamental matrix is `(n/2) ∑_{k=1}^n (n choose k) / k`. -/
theorem trace_fundamentalMatrix_hypercubeStep {n : ℕ} [NeZero n] (π : Measure (Fin n → Bool))
    [IsProbabilityMeasure π] :
    ((hypercubeStep n).fundamentalMatrix π).trace =
      n / 2 * ∑ k ∈ range n, (n.choose (k + 1) : ℝ) / (k + 1) := by
  have hn := NeZero.ne (n : ℝ)
  rw [Kernel.trace_fundamentalMatrix_eq_sum_of_charpoly_eq (s := range n)
    (μ := fun k ↦ 1 - 2 * (k + 1 : ℕ) / n) (m := fun k ↦ n.choose (k + 1)), mul_sum]
  · refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    field_simp
    ring
  · rw [charpoly_transitionMatrix_hypercubeStep, prod_range_succ', mul_comm]
    simp

end TauCeti.Probability
