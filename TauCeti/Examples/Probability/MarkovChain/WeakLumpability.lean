/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.WeakLumpability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples: lumping a three-state chain from its stationary law

By the Burke–Rosenblatt theorem
(`ProbabilityTheory.Kernel.IsReversible.isLumpableFrom_iff_isStronglyLumpable`), a chain reversible
with respect to a law of full support lumps from that law only if it is strongly lumpable. Two
chains on `{0, 1, 2}` with the blocks `{0}` and `{1, 2}` show that neither hypothesis can be
dropped.

* The chain with rows `(1/2, 1/2, 0)`, `(1/2, 1/2, 0)`, `(1, 0, 0)` is reversible with respect to
  `(1/2, 1/2, 0)` and lumps from this law, but it is not strongly lumpable: the states `1` and `2`
  step into the block `{0}` with probabilities `1/2` and `1`. The law does not charge the state `2`.
* The chain with rows `(0, 1/2, 1/2)`, `(1/2, 0, 1/2)`, `(0, 3/4, 1/4)` has the stationary law
  `(1/5, 2/5, 2/5)` of full support. It lumps from this law, because its time reversal satisfies the
  block condition, but it is not strongly lumpable: the states `1` and `2` step into the block `{0}`
  with probabilities `1/2` and `0`. By the theorem, the chain is not reversible.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TauCeti.Examples.WeakLumpability

/-- The block map on three states: `false` is the block `{0}` and `true` is the block `{1, 2}`. -/
def block : Fin 3 → Bool := ![false, true, true]

/-- The block of `false` is `{0}`. -/
theorem block_preimage_false : block ⁻¹' {false} = {0} := by
  ext x
  fin_cases x <;> simp [block]

/-- A kernel that steps from the states `1` and `2` to `0` with different probabilities is not
strongly lumpable along `block`. -/
theorem not_isStronglyLumpable_block {κ : Kernel (Fin 3) (Fin 3)} [IsMarkovKernel κ]
    (h : κ 1 {0} ≠ κ 2 {0}) : ¬κ.IsStronglyLumpable block := by
  rw [Kernel.isStronglyLumpable_iff κ .of_discrete]
  intro hblock
  exact h (by simpa [block_preimage_false] using hblock 1 2 (by simp [block]) false)

/-! ### Full support is needed -/

/-- The transition matrix with rows `(1/2, 1/2, 0)`, `(1/2, 1/2, 0)` and `(1, 0, 0)`. -/
def transientMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 := !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 1, 0, 0]

/-- The matrix `transientMatrix` is row-stochastic. -/
theorem transientMatrix_mem_rowStochastic :
    transientMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by simp, fun i ↦ ?_⟩
  fin_cases i <;> simp [transientMatrix, Fin.sum_univ_three, ← two_mul]

/-- The chain with transition matrix `transientMatrix`: a fair coin on `{0, 1}`, with a transient
state `2` that moves to `0`. -/
def transientChain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨transientMatrix, transientMatrix_mem_rowStochastic⟩

instance : IsMarkovKernel transientChain := by
  unfold transientChain; infer_instance

/-- The transition probabilities of `transientChain` are the entries of `transientMatrix`. -/
@[simp]
theorem transientChain_apply_singleton (i j : Fin 3) :
    transientChain i {j} = transientMatrix i j := by
  simp [transientChain]

/-- The weights `(1/2, 1/2, 0)`. -/
def transientWeights : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 2, 0]

/-- The weights `(1/2, 1/2, 0)` sum to one. -/
theorem sum_transientWeights : ∑ i, (transientWeights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [transientWeights, Fin.sum_univ_three, ← two_mul]

/-- The law `(1/2, 1/2, 0)`, which does not charge the state `2`. -/
def transientLaw : Measure (Fin 3) :=
  (PMF.ofFintype (fun i ↦ (transientWeights i : ℝ≥0∞)) sum_transientWeights).toMeasure

instance : IsProbabilityMeasure transientLaw := by
  unfold transientLaw; infer_instance

/-- The masses of `transientLaw` are the weights `transientWeights`. -/
@[simp]
theorem transientLaw_singleton (i : Fin 3) : transientLaw {i} = transientWeights i := by
  simp [transientLaw, PMF.ofFintype_apply]

/-- The chain `transientChain` is reversible with respect to `transientLaw`. -/
theorem isReversible_transientChain : transientChain.IsReversible transientLaw := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  simp only [transientLaw_singleton, transientChain_apply_singleton]
  norm_cast
  fin_cases x <;> fin_cases y <;> simp [transientMatrix, transientWeights]

/-- The chain `transientChain` lumps from `transientLaw`: the two states charged by the law lie in
different blocks. -/
theorem isLumpableFrom_transientChain : transientChain.IsLumpableFrom block transientLaw := by
  rw [isReversible_transientChain.isLumpableFrom_iff]
  intro x x' hx hx' hxx' t
  have : x = x' := by
    fin_cases x <;> fin_cases x' <;> simp_all [transientWeights, block]
  rw [this]

/-- The chain `transientChain` is not strongly lumpable, so the Burke–Rosenblatt theorem needs a law
of full support. -/
theorem not_isStronglyLumpable_transientChain : ¬transientChain.IsStronglyLumpable block :=
  not_isStronglyLumpable_block (by simp [transientMatrix])

/-! ### Reversibility is needed -/

/-- The transition matrix with rows `(0, 1/2, 1/2)`, `(1/2, 0, 1/2)` and `(0, 3/4, 1/4)`. -/
def irreversibleMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  !![0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2; 0, 3 / 4, 1 / 4]

/-- The matrix `irreversibleMatrix` is row-stochastic. -/
theorem irreversibleMatrix_mem_rowStochastic :
    irreversibleMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by simp, fun i ↦ ?_⟩
  fin_cases i <;> simp [irreversibleMatrix, Fin.sum_univ_three] <;> norm_num

/-- The chain with transition matrix `irreversibleMatrix`. -/
def irreversibleChain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨irreversibleMatrix, irreversibleMatrix_mem_rowStochastic⟩

instance : IsMarkovKernel irreversibleChain := by
  unfold irreversibleChain; infer_instance

/-- The transition probabilities of `irreversibleChain` are the entries of `irreversibleMatrix`. -/
@[simp]
theorem irreversibleChain_apply_singleton (i j : Fin 3) :
    irreversibleChain i {j} = irreversibleMatrix i j := by
  simp [irreversibleChain]

/-- The weights `(1/5, 2/5, 2/5)`. -/
def irreversibleWeights : Fin 3 → ℝ≥0 := ![1 / 5, 2 / 5, 2 / 5]

/-- The values of `irreversibleWeights`. -/
theorem irreversibleWeights_apply (i : Fin 3) :
    irreversibleWeights i = ![1 / 5, 2 / 5, 2 / 5] i :=
  (rfl)

/-- The weights `(1/5, 2/5, 2/5)` sum to one. -/
theorem sum_irreversibleWeights : ∑ i, (irreversibleWeights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [irreversibleWeights, Fin.sum_univ_three]
  norm_num

/-- The stationary law `(1/5, 2/5, 2/5)` of `irreversibleChain`. -/
def irreversibleLaw : Measure (Fin 3) :=
  (PMF.ofFintype (fun i ↦ (irreversibleWeights i : ℝ≥0∞)) sum_irreversibleWeights).toMeasure

instance : IsProbabilityMeasure irreversibleLaw := by
  unfold irreversibleLaw; infer_instance

/-- The masses of `irreversibleLaw` are the weights `irreversibleWeights`. -/
@[simp]
theorem irreversibleLaw_singleton (i : Fin 3) : irreversibleLaw {i} = irreversibleWeights i := by
  simp [irreversibleLaw, PMF.ofFintype_apply]

/-- Integrals against `irreversibleLaw`. -/
theorem integral_irreversibleLaw (f : Fin 3 → ℝ) :
    ∫ i, f i ∂irreversibleLaw = (f 0 + 2 * f 1 + 2 * f 2) / 5 := by
  rw [integral_fintype .of_finite]
  simp [Fin.sum_univ_three, measureReal_def, irreversibleWeights]
  ring

/-- The law `irreversibleLaw` charges every state. -/
theorem irreversibleLaw_singleton_ne_zero (i : Fin 3) : irreversibleLaw {i} ≠ 0 := by
  fin_cases i <;> simp [irreversibleWeights]

/-- The law `irreversibleLaw` is invariant for `irreversibleChain`. -/
theorem invariant_irreversibleChain : irreversibleChain.Invariant irreversibleLaw := by
  rw [irreversibleChain, irreversibleLaw,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  simp only [PMF.ofFintype_apply, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, irreversibleMatrix,
    irreversibleWeights] <;> norm_num

/-- The chain `irreversibleChain` lumps from its stationary law: its time reversal steps from the
states `1` and `2` into the block `{0}` with the same probability `1/4`. -/
theorem isLumpableFrom_irreversibleChain :
    irreversibleChain.IsLumpableFrom block irreversibleLaw := by
  refine Kernel.isLumpableFrom_of_reversal invariant_irreversibleChain fun y y' hy t ↦ ?_
  have hflow (z : Fin 3) : ∫⁻ x in block ⁻¹' {t}, irreversibleChain x {z} ∂irreversibleLaw =
      ((∑ x, if block x = t then irreversibleWeights x * irreversibleMatrix x z else 0 : ℝ≥0) :
        ℝ≥0∞) := by
    rw [← lintegral_indicator .of_discrete, lintegral_fintype, ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : block x = t <;> simp [hx, mul_comm]
  rw [hflow, hflow, irreversibleLaw_singleton, irreversibleLaw_singleton]
  norm_cast
  fin_cases y <;> fin_cases y' <;> cases t <;>
    simp_all [block, Fin.sum_univ_three, irreversibleMatrix, irreversibleWeights] <;> norm_num

/-- The chain `irreversibleChain` is not strongly lumpable. -/
theorem not_isStronglyLumpable_irreversibleChain : ¬irreversibleChain.IsStronglyLumpable block :=
  not_isStronglyLumpable_block (by simp [irreversibleMatrix])

/-- By the Burke–Rosenblatt theorem, `irreversibleChain` is not reversible with respect to its
stationary law, so the theorem needs reversibility. -/
theorem not_isReversible_irreversibleChain : ¬irreversibleChain.IsReversible irreversibleLaw :=
  fun h ↦ not_isStronglyLumpable_irreversibleChain
    ((h.isLumpableFrom_iff_isStronglyLumpable irreversibleLaw_singleton_ne_zero).1
      isLumpableFrom_irreversibleChain)

end TauCeti.Examples.WeakLumpability
