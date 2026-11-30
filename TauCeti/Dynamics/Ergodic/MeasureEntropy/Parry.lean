/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Markov
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Kernel.Invariance
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Parry transition probabilities for finite-type shifts

The positive right Perron eigenvector normalizes the transition matrix row by row.
Products of corresponding left and right eigenvector entries, normalized to sum to one,
give the invariant initial distribution of the resulting Markov kernel.
-/

public section

open scoped Matrix NNReal ENNReal BigOperators

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti

variable {α : Type*} [Fintype α] {A : α → α → Bool}

/-- Positive Perron eigenvectors of a finite-type transition matrix. -/
structure ParryData (A : α → α → Bool) where
  /-- The common Perron eigenvalue. -/
  root : ℝ
  root_pos : 0 < root
  /-- The left Perron eigenvector. -/
  left : α → ℝ
  /-- The right Perron eigenvector. -/
  right : α → ℝ
  left_pos : ∀ i, 0 < left i
  right_pos : ∀ i, 0 < right i
  left_eigen : (sftTransitionMatrix ℝ A)ᵀ *ᵥ left = root • left
  right_eigen : sftTransitionMatrix ℝ A *ᵥ right = root • right

namespace ParryData

variable [Nonempty α]

/-- Every irreducible finite-type transition matrix admits positive Perron data. -/
theorem nonempty (hA : (sftTransitionMatrix ℝ A).IsIrreducible) : Nonempty (ParryData A) := by
  obtain ⟨r, hr, v, hv, hrv⟩ := hA.exists_mulVec_eq_smul
  obtain ⟨s, hs, u, hu, hsu⟩ := hA.transpose.exists_mulVec_eq_smul
  have hr' : spectralRadius ℝ (sftTransitionMatrix ℝ A) = ENNReal.ofReal r :=
    (Matrix.spectralRadius_real_eq_of_nonneg hA.nonneg).trans
      (Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hv hrv)
  have hs' : spectralRadius ℝ (sftTransitionMatrix ℝ A)ᵀ = ENNReal.ofReal s :=
    (Matrix.spectralRadius_real_eq_of_nonneg hA.transpose.nonneg).trans
      (Matrix.spectralRadius_eq_of_mulVec_eq_smul hA.transpose.nonneg hu hsu)
  rw [Matrix.spectralRadius_transpose, hr'] at hs'
  have hrs := (ENNReal.ofReal_eq_ofReal_iff hr.le hs.le).mp hs'
  subst s
  exact ⟨⟨r, hr, u, v, hu, hv, hsu, hrv⟩⟩

variable (P : ParryData A)

/-- The Perron eigenvalue is the spectral radius of the transition matrix. -/
theorem ofReal_root_eq_spectralRadius :
    ENNReal.ofReal P.root = spectralRadius ℝ (sftTransitionMatrix ℝ A) :=
  ((Matrix.spectralRadius_real_eq_of_nonneg (sftTransitionMatrix_nonneg A)).trans
    (Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (sftTransitionMatrix_nonneg A) P.right_pos P.right_eigen)).symm

/-- The normalizing dot product of the two Perron vectors. -/
noncomputable def normalization : ℝ := ∑ i, P.left i * P.right i

/-- The normalizing dot product is strictly positive on a nonempty alphabet. -/
theorem normalization_pos : 0 < P.normalization := by
  unfold normalization
  exact Finset.sum_pos (fun i _ ↦ mul_pos (P.left_pos i) (P.right_pos i)) Finset.univ_nonempty

/-- The real mass of a state in the Parry chain. -/
noncomputable def mass (i : α) : ℝ := P.left i * P.right i / P.normalization

/-- The real transition probability of the Parry chain. -/
noncomputable def transition (i j : α) : ℝ :=
  sftTransitionMatrix ℝ A i j * P.right j / (P.root * P.right i)

/-- Each state has strictly positive stationary mass. -/
theorem mass_pos (i : α) : 0 < P.mass i :=
  div_pos (mul_pos (P.left_pos i) (P.right_pos i)) P.normalization_pos

omit [Nonempty α] in
/-- The Parry transition probabilities are nonnegative. -/
theorem transition_nonneg (i j : α) : 0 ≤ P.transition i j :=
  div_nonneg (mul_nonneg (sftTransitionMatrix_nonneg A i j) (P.right_pos j).le)
    (mul_pos P.root_pos (P.right_pos i)).le

/-- The normalized state masses sum to one. -/
theorem sum_mass : ∑ i, P.mass i = 1 := by
  rw [show (∑ i, P.mass i) = P.normalization / P.normalization by
    simp only [mass, ← Finset.sum_div, normalization]]
  exact div_self P.normalization_pos.ne'

omit [Nonempty α] in
/-- Each normalized transition row sums to one. -/
theorem sum_transition (i : α) : ∑ j, P.transition i j = 1 := by
  have h := congrFun P.right_eigen i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [transition, ← Finset.sum_div, h, div_self (mul_pos P.root_pos (P.right_pos i)).ne']

omit [Nonempty α] in
/-- The relation is precisely the support of the normalized transition matrix. -/
theorem transition_pos_iff (i j : α) : 0 < P.transition i j ↔ A i j := by
  by_cases h : A i j
  · simpa [transition, sftTransitionMatrix_apply, h] using
      div_pos (P.right_pos j) (mul_pos P.root_pos (P.right_pos i))
  · simp [transition, sftTransitionMatrix_apply, h]

/-- The normalized product of the Perron vectors is stationary for the Parry transition. -/
theorem stationary (j : α) : ∑ i, P.mass i * P.transition i j = P.mass j := by
  have hj := congrFun P.left_eigen j
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at hj
  calc
    _ = ∑ i, (sftTransitionMatrix ℝ A i j * P.left i) *
        (P.right j / (P.root * P.normalization)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold mass transition
      field_simp [P.normalization_pos.ne', P.root_pos.ne', (P.right_pos i).ne']
    _ = P.mass j := by
      rw [← Finset.sum_mul, hj, mass]
      field_simp [P.root_pos.ne', P.normalization_pos.ne']

omit [Nonempty α] in
/-- The transition probabilities do not exceed one. -/
theorem transition_le_one (i j : α) : P.transition i j ≤ 1 := by
  classical
  rw [← P.sum_transition i]
  exact Finset.single_le_sum (fun k _ ↦ P.transition_nonneg i k) (Finset.mem_univ j)

omit [Nonempty α] in
private theorem negMulLog_transition (i j : α) :
    Real.negMulLog (P.transition i j) =
      P.transition i j * (Real.log P.root + Real.log (P.right i) - Real.log (P.right j)) := by
  by_cases h : A i j
  · have hlog : Real.log (P.transition i j) =
        Real.log (P.right j) - (Real.log P.root + Real.log (P.right i)) := by
      rw [transition, sftTransitionMatrix_apply, ite_eq_left h, one_mul,
        Real.log_div (P.right_pos j).ne' (mul_pos P.root_pos (P.right_pos i)).ne',
        Real.log_mul P.root_pos.ne' (P.right_pos i).ne']
    simp only [Real.negMulLog_def, hlog]
    ring
  · have hz : P.transition i j = 0 := by simp [transition, sftTransitionMatrix_apply, h]
    rw [hz, Real.negMulLog_zero, zero_mul]

/-- The stationary average of the Parry transition entropy is the logarithm of the Perron root. -/
theorem transitionEntropy :
    ∑ i, P.mass i * ∑ j, Real.negMulLog (P.transition i j) = Real.log P.root := by
  have hrow (i : α) :
      ∑ j, Real.negMulLog (P.transition i j) =
        Real.log P.root + Real.log (P.right i) - ∑ j, P.transition i j * Real.log (P.right j) := by
    simp_rw [P.negMulLog_transition, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.sum_transition, one_mul]
  have hcolumn :
      ∑ i, ∑ j, (P.mass i * P.transition i j) * Real.log (P.right j) =
        ∑ j, P.mass j * Real.log (P.right j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, P.stationary]
  calc
    _ = (∑ i, P.mass i) * Real.log P.root + (∑ i, P.mass i * Real.log (P.right i)) -
        ∑ i, ∑ j, (P.mass i * P.transition i j) * Real.log (P.right j) := by
      simp_rw [hrow, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
      rw [← Finset.sum_mul]
    _ = _ := by rw [hcolumn, P.sum_mass, one_mul, add_sub_cancel_right]

/-- The normalized product of the two eigenvectors as a probability distribution. -/
noncomputable def pmf : PMF α :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (P.mass i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (P.mass_pos i).le), P.sum_mass,
      ENNReal.ofReal_one]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The Parry transition probabilities as a Markov kernel. -/
noncomputable def kernel : Kernel α α :=
  Kernel.ofPMF fun i ↦ PMF.ofFintype (fun j ↦ ENNReal.ofReal (P.transition i j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ P.transition_nonneg i j),
      P.sum_transition, ENNReal.ofReal_one]

instance : IsMarkovKernel P.kernel := by
  unfold kernel
  infer_instance

omit [Nonempty α] in
/-- The kernel has the prescribed Parry transition masses. -/
@[simp]
theorem kernel_apply_singleton (i j : α) :
    P.kernel i {j} = ENNReal.ofReal (P.transition i j) := by
  rw [kernel, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply]

/-- The initial Parry distribution is invariant under the Parry kernel. -/
theorem invariant_toMeasure_pmf : P.kernel.Invariant P.pmf.toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro j
  simp only [tsum_fintype, kernel_apply_singleton, PMF.toMeasure_apply_singleton,
    measurableSet_singleton]
  unfold pmf
  simp only [PMF.ofFintype_apply]
  have hmul (i : α) : ENNReal.ofReal (P.mass i) * ENNReal.ofReal (P.transition i j) =
      ENNReal.ofReal (P.mass i * P.transition i j) :=
    (ENNReal.ofReal_mul (P.mass_pos i).le).symm
  simp_rw [hmul]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (P.mass_pos i).le (P.transition_nonneg i j)), P.stationary]

/-- The stationary one-sided Parry process has entropy equal to the logarithm of the Perron root. -/
theorem measureEntropy_markovChainLaw :
    measureEntropy (markovChainLaw P.pmf.toMeasure P.kernel) (TauCeti.Probability.shift α) =
      ENNReal.ofReal (Real.log P.root) := by
  rw [measureEntropy_markovShift P.invariant_toMeasure_pmf, ← P.transitionEntropy]
  have hi (i j : α) : 0 ≤ Real.negMulLog (P.transition i j) :=
    Real.negMulLog_nonneg (P.transition_nonneg i j) (P.transition_le_one i j)
  have hk (i j : α) : (P.kernel i).real {j} = P.transition i j := by
    rw [Measure.real, P.kernel_apply_singleton, ENNReal.toReal_ofReal (P.transition_nonneg i j)]
  have hp (i : α) : P.pmf.toMeasure {i} = ENNReal.ofReal (P.mass i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmf, PMF.ofFintype_apply]
  simp_rw [hk, hp]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (P.mass_pos i).le (Finset.sum_nonneg fun j _ ↦ hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (P.mass_pos i).le, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hi i j)]

end ParryData

end TauCeti
