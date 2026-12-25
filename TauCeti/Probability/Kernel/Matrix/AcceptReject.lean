/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Basic.ENNReal.Real

/-!
# Accept–reject kernels on a finite state space

Let `ι` be a finite state space, `q` a proposal matrix and `a : ι → ι → ℝ` an acceptance. The
**accept–reject kernel** `TauCeti.acceptRejectKernel q a` moves from `x` to `y ≠ x` with
probability `q x y * a x y`, and stays at `x` with the remaining probability; its transition
matrix is `TauCeti.acceptRejectMatrix q a`. For a nonnegative proposal whose rows sum to at most
`1` and an acceptance with values in `[0, 1]`, it is Markov. The Metropolis–Hastings and
Metropolis kernels are accept–reject kernels.

## Main definitions

* `TauCeti.acceptRejectMatrix q a`: the transition matrix of the accept–reject chain.
* `TauCeti.acceptRejectKernel q a`: the kernel with that transition matrix (negative entries
  clipped to `0`).

## Main results

* `TauCeti.sum_acceptRejectMatrix`: every row of the accept–reject matrix sums to `1`.
* `TauCeti.mul_one_sub_le_acceptRejectMatrix_apply_self`: the probability of staying at a state is
  at least the rejected part of the proposal of any one state.
* `TauCeti.acceptRejectKernel_eq_toKernel`: under the Markov hypotheses, the accept–reject kernel
  is `Matrix.rowStochastic.toKernel` of the positive part of its matrix.
* `TauCeti.isMarkovKernel_acceptRejectKernel`: the accept–reject kernel is Markov.

The definitions are adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Bayes/MonteCarlo/MetropolisHastings.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **accept–reject matrix** of a proposal `q` and an acceptance `a`: off the diagonal,
`q x y * a x y`; the diagonal also carries the probability `1 - ∑ z, q x z * a x z` of a rejected
proposal. -/
def acceptRejectMatrix (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y ↦ q x y * a x y + if x = y then 1 - ∑ z, q x z * a x z else 0

theorem acceptRejectMatrix_apply (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x y : ι) :
    acceptRejectMatrix q a x y = q x y * a x y +
      if x = y then 1 - ∑ z, q x z * a x z else 0 := (rfl)

/-- The diagonal entry of the accept–reject matrix: the accepted proposal to stay at `x` plus the
probability of a rejected proposal. -/
theorem acceptRejectMatrix_apply_self (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x : ι) :
    acceptRejectMatrix q a x x = q x x * a x x + (1 - ∑ z, q x z * a x z) := by
  simp [acceptRejectMatrix_apply]

@[simp]
theorem acceptRejectMatrix_apply_of_ne (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) {x y : ι}
    (h : x ≠ y) : acceptRejectMatrix q a x y = q x y * a x y := by
  simp [acceptRejectMatrix_apply, h]

/-- Every row of the accept–reject matrix sums to `1`. -/
@[simp]
theorem sum_acceptRejectMatrix (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x : ι) :
    ∑ y, acceptRejectMatrix q a x y = 1 := by
  simp [acceptRejectMatrix_apply, Finset.sum_add_distrib]

/-- For a nonnegative row of the proposal summing to at most `1` and an acceptance with values in
`[0, 1]` on that row, the entries of the accept–reject matrix in that row are nonnegative. -/
theorem acceptRejectMatrix_nonneg {q : Matrix ι ι ℝ} {a : ι → ι → ℝ} {x : ι}
    (hq : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (ha₀ : ∀ y, 0 ≤ a x y) (ha₁ : ∀ y, a x y ≤ 1)
    (y : ι) : 0 ≤ acceptRejectMatrix q a x y := by
  have hrow : ∑ z, q x z * a x z ≤ 1 :=
    (Finset.sum_le_sum fun z _ ↦ mul_le_of_le_one_right (hq z) (ha₁ z)).trans hq₁
  rw [acceptRejectMatrix_apply]
  refine add_nonneg (mul_nonneg (hq y) (ha₀ y)) ?_
  split_ifs
  exacts [sub_nonneg.mpr hrow, le_rfl]

/-- For a nonnegative row of the proposal summing to at most `1` and an acceptance that is at most
`1` on that row and nonnegative at `x`, the probability of staying at `x` is at least the rejected
part `q x y * (1 - a x y)` of the proposal of any state `y`. -/
theorem mul_one_sub_le_acceptRejectMatrix_apply_self {q : Matrix ι ι ℝ} {a : ι → ι → ℝ} {x : ι}
    (hq : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (ha₀ : 0 ≤ a x x) (ha₁ : ∀ y, a x y ≤ 1)
    (y : ι) : q x y * (1 - a x y) ≤ acceptRejectMatrix q a x x := by
  have hterm : q x y * (1 - a x y) ≤ ∑ z, q x z * (1 - a x z) :=
    Finset.single_le_sum (f := fun z ↦ q x z * (1 - a x z))
      (fun z _ ↦ mul_nonneg (hq z) (sub_nonneg.mpr (ha₁ z))) (Finset.mem_univ y)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hterm ⊢
  rw [acceptRejectMatrix_apply_self]
  linarith [mul_nonneg (hq x) ha₀]

/-- For a nonnegative proposal whose rows sum to at most `1` and an acceptance with values in
`[0, 1]`, the positive part of the accept–reject matrix is row-stochastic. -/
theorem map_toNNReal_acceptRejectMatrix_mem_rowStochastic {q : Matrix ι ι ℝ} {a : ι → ι → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (ha₀ : ∀ x y, 0 ≤ a x y)
    (ha₁ : ∀ x y, a x y ≤ 1) :
    (acceptRejectMatrix q a).map Real.toNNReal ∈ Matrix.rowStochastic ℝ≥0 ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun x ↦ NNReal.coe_injective ?_⟩
  simp only [Matrix.map_apply, NNReal.coe_sum, NNReal.coe_one,
    Real.coe_toNNReal _ (acceptRejectMatrix_nonneg (hq x) (hq₁ x) (ha₀ x) (ha₁ x) _),
    sum_acceptRejectMatrix]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The **accept–reject kernel** of a proposal `q` and an acceptance `a`, with transition matrix
`acceptRejectMatrix q a` (negative entries, which do not occur under the hypotheses of
`isMarkovKernel_acceptRejectKernel`, are replaced by `0`). -/
def acceptRejectKernel (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) : Kernel ι ι :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y, ENNReal.ofReal (acceptRejectMatrix q a x y) • Measure.dirac y

theorem acceptRejectKernel_apply (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x : ι) :
    acceptRejectKernel q a x = ∑ y, ENNReal.ofReal (acceptRejectMatrix q a x y) • Measure.dirac y :=
  (rfl)

/-- The accept–reject kernel depends only on its transition matrix. -/
theorem acceptRejectKernel_congr_matrix {q q' : Matrix ι ι ℝ} {a a' : ι → ι → ℝ}
    (h : acceptRejectMatrix q a = acceptRejectMatrix q' a') :
    acceptRejectKernel q a = acceptRejectKernel q' a' := by
  ext1 x
  rw [acceptRejectKernel_apply, acceptRejectKernel_apply, h]

@[simp]
theorem acceptRejectKernel_apply_singleton (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x y : ι) :
    acceptRejectKernel q a x {y} = ENNReal.ofReal (acceptRejectMatrix q a x y) := by
  rw [acceptRejectKernel_apply, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- The transition matrix of the accept–reject kernel is the positive part of the accept–reject
matrix. -/
theorem toMatrix_acceptRejectKernel_apply (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) (x y : ι) :
    (acceptRejectKernel q a).toMatrix x y = (acceptRejectMatrix q a x y).toNNReal := by
  rw [Kernel.toMatrix_apply, acceptRejectKernel_apply_singleton, ENNReal.toNNReal_ofReal]

instance (q : Matrix ι ι ℝ) (a : ι → ι → ℝ) : IsFiniteKernel (acceptRejectKernel q a) := by
  have (x : ι) : IsFiniteMeasure (acceptRejectKernel q a x) := by
    have (y : ι) := (Measure.dirac y).smul_finite
      (ENNReal.ofReal_ne_top (r := acceptRejectMatrix q a x y))
    rw [acceptRejectKernel_apply]
    infer_instance
  exact ⟨⟨∑ x, acceptRejectKernel q a x Set.univ,
    ENNReal.sum_lt_top.2 fun _ _ ↦ measure_lt_top _ _,
    fun x ↦ Finset.single_le_sum (f := fun x ↦ acceptRejectKernel q a x Set.univ)
      (fun _ _ ↦ bot_le) (Finset.mem_univ x)⟩⟩

/-- Under the Markov hypotheses, the accept–reject kernel is the kernel
`Matrix.rowStochastic.toKernel` of the positive part of the accept–reject matrix. -/
theorem acceptRejectKernel_eq_toKernel {q : Matrix ι ι ℝ} {a : ι → ι → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (ha₀ : ∀ x y, 0 ≤ a x y)
    (ha₁ : ∀ x y, a x y ≤ 1) :
    acceptRejectKernel q a = Matrix.rowStochastic.toKernel
      ⟨_, map_toNNReal_acceptRejectMatrix_mem_rowStochastic hq hq₁ ha₀ ha₁⟩ := by
  rw [← Kernel.toMatrix_inj, Matrix.rowStochastic.toMatrix_toKernel]
  exact Matrix.ext fun x y ↦ toMatrix_acceptRejectKernel_apply q a x y

/-- For a nonnegative proposal whose rows sum to at most `1` and an acceptance with values in
`[0, 1]`, the accept–reject kernel is Markov. -/
theorem isMarkovKernel_acceptRejectKernel {q : Matrix ι ι ℝ} {a : ι → ι → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (ha₀ : ∀ x y, 0 ≤ a x y)
    (ha₁ : ∀ x y, a x y ≤ 1) : IsMarkovKernel (acceptRejectKernel q a) := by
  rw [acceptRejectKernel_eq_toKernel hq hq₁ ha₀ ha₁]
  infer_instance

/-- For a nonnegative row of the proposal summing to at most `1` and an acceptance with values in
`[0, 1]` on that row, the transition probability from `x` to `y` is the entry of the
accept–reject matrix. -/
theorem acceptRejectKernel_real_singleton {q : Matrix ι ι ℝ} {a : ι → ι → ℝ} {x : ι}
    (hq : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (ha₀ : ∀ y, 0 ≤ a x y) (ha₁ : ∀ y, a x y ≤ 1)
    (y : ι) : (acceptRejectKernel q a x).real {y} = acceptRejectMatrix q a x y := by
  rw [measureReal_def, acceptRejectKernel_apply_singleton,
    ENNReal.toReal_ofReal (acceptRejectMatrix_nonneg hq hq₁ ha₀ ha₁ y)]

end TauCeti
