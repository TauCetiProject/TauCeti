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
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Parry transition probabilities for finite-type shifts

The positive right Perron eigenvector normalizes the transition matrix row by row.
Products of corresponding left and right eigenvector entries, normalized to sum to one,
give the invariant initial distribution of the resulting Markov kernel.
The stationary mean of the transition entropy and the measure entropy of the
one-sided stationary chain both equal the logarithm of the Perron root.
The Parry weight of an admissible word telescopes to the left Perron entry of its first letter
times the right Perron entry of its last letter (`TauCeti.ParryData.mass_mul_prod_transition`).
For an irreducible relation the Perron vectors are unique up to positive scaling, so the
transition probabilities and state masses do not depend on the chosen Parry data
(`TauCeti.ParryData.transition_eq_of_isIrreducible`, `TauCeti.ParryData.mass_eq_of_isIrreducible`).

## References

* W. Parry, *Intrinsic Markov chains*, Trans. Amer. Math. Soc. 112 (1964), 55–66.
* P. Walters, *An Introduction to Ergodic Theory*, GTM 79, Springer, 1982, Chapter 8.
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
  obtain ⟨u, hu, huA⟩ := hA.exists_vecMul_eq_smul hv hrv
  rw [← Matrix.mulVec_transpose] at huA
  exact ⟨⟨r, hr, u, v, hu, hv, huA, hrv⟩⟩

variable (P : ParryData A)

/-- The Perron eigenvalue is the spectral radius of the transition matrix. -/
theorem ofReal_root_eq_spectralRadius :
    ENNReal.ofReal P.root = spectralRadius ℝ (sftTransitionMatrix ℝ A) :=
  ((Matrix.spectralRadius_real_eq_of_nonneg (sftTransitionMatrix_nonneg A)).trans
    (Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (sftTransitionMatrix_nonneg A) P.right_pos P.right_eigen)).symm

/-- The normalizing dot product of the two Perron vectors. -/
noncomputable def normalization : ℝ := ∑ i, P.left i * P.right i

omit [Nonempty α] in
theorem normalization_def : P.normalization = ∑ i, P.left i * P.right i := by
  unfold normalization
  rfl

/-- The normalizing dot product is strictly positive on a nonempty alphabet. -/
theorem normalization_pos : 0 < P.normalization := by
  unfold normalization
  exact Finset.sum_pos (fun i _ ↦ mul_pos (P.left_pos i) (P.right_pos i)) Finset.univ_nonempty

/-- The real mass of a state in the Parry chain. -/
noncomputable def mass (i : α) : ℝ := P.left i * P.right i / P.normalization

omit [Nonempty α] in
theorem mass_def (i : α) : P.mass i = P.left i * P.right i / P.normalization := by
  unfold mass
  rfl

/-- The real transition probability of the Parry chain. -/
noncomputable def transition (i j : α) : ℝ :=
  sftTransitionMatrix ℝ A i j * P.right j / (P.root * P.right i)

omit [Nonempty α] in
theorem transition_def (i j : α) :
    P.transition i j = sftTransitionMatrix ℝ A i j * P.right j / (P.root * P.right i) := by
  unfold transition
  rfl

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
/-- A forbidden transition has zero Parry probability. -/
theorem transition_eq_zero {i j : α} (h : ¬ A i j) : P.transition i j = 0 := by
  simp [transition, sftTransitionMatrix_apply, h]

omit [Nonempty α] in
/-- The relation is precisely the support of the normalized transition matrix. -/
theorem transition_pos_iff (i j : α) : 0 < P.transition i j ↔ A i j := by
  by_cases h : A i j
  · simpa [transition, sftTransitionMatrix_apply, h] using
      div_pos (P.right_pos j) (mul_pos P.root_pos (P.right_pos i))
  · rw [P.transition_eq_zero h]; simp [h]

/-- The normalized product of the Perron vectors is stationary for the Parry transition. -/
theorem sum_mass_mul_transition (j : α) : ∑ i, P.mass i * P.transition i j = P.mass j := by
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
/-- The entropy contribution of a Parry transition is nonnegative. -/
theorem negMulLog_transition_nonneg (i j : α) : 0 ≤ Real.negMulLog (P.transition i j) :=
  Real.negMulLog_nonneg (P.transition_nonneg i j) (P.transition_le_one i j)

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
  · rw [P.transition_eq_zero h, Real.negMulLog_zero, zero_mul]

/-- The stationary average of the Parry transition entropy is the logarithm of the Perron root. -/
theorem sum_mass_mul_sum_negMulLog_transition :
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
    rw [← Finset.sum_mul, P.sum_mass_mul_transition]
  calc
    _ = (∑ i, P.mass i) * Real.log P.root + (∑ i, P.mass i * Real.log (P.right i)) -
        ∑ i, ∑ j, (P.mass i * P.transition i j) * Real.log (P.right j) := by
      simp_rw [hrow, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
      rw [← Finset.sum_mul]
    _ = _ := by rw [hcolumn, P.sum_mass, one_mul, add_sub_cancel_right]

/-- The Perron root of the transition relation has nonnegative logarithm. -/
theorem log_root_nonneg : 0 ≤ Real.log P.root := by
  rw [← P.sum_mass_mul_sum_negMulLog_transition]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.mass_pos i).le
    (Finset.sum_nonneg fun j _ ↦ P.negMulLog_transition_nonneg i j)

omit [Nonempty α] in
/-- The Parry weight of an admissible word telescopes: it is the left Perron entry of its first
letter times the right Perron entry of its last letter, divided by `root ^ n` times the
normalization. -/
theorem mass_mul_prod_transition {n : ℕ} {w : Fin (n + 1) → α}
    (hw : ∀ i : Fin n, A (w i.castSucc) (w i.succ)) :
    P.mass (w 0) * ∏ i : Fin n, P.transition (w i.castSucc) (w i.succ) =
      P.left (w 0) * P.right (w (Fin.last n)) / (P.root ^ n * P.normalization) := by
  induction n with
  | zero => simp [mass_def]
  | succ n ih =>
    have h := ih (w := Fin.init w) fun i ↦ by
      simpa only [Fin.init, Fin.succ_castSucc] using hw i.castSucc
    simp only [Fin.init, Fin.castSucc_zero] at h
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.succ_castSucc]
    rw [h, transition_def, sftTransitionMatrix_apply, ite_eq_left (hw (Fin.last n)), Fin.succ_last,
      pow_succ]
    have := P.right_pos (w (Fin.last n).castSucc)
    field_simp [P.root_pos.ne']

/-- The right Perron vector is nonzero on a nonempty alphabet. -/
theorem right_ne_zero : P.right ≠ 0 := fun h ↦
  (P.right_pos (Classical.arbitrary α)).ne' (congrFun h _)

/-- The left Perron vector is nonzero on a nonempty alphabet. -/
theorem left_ne_zero : P.left ≠ 0 := fun h ↦
  (P.left_pos (Classical.arbitrary α)).ne' (congrFun h _)

section Uniqueness

variable (hA : (sftTransitionMatrix ℝ A).IsIrreducible) (Q : ParryData A)
include hA

/-- For an irreducible relation, any two Parry data have the same Perron root. -/
theorem root_eq_of_isIrreducible : P.root = Q.root :=
  (hA.eq_of_mulVec_eq_smul_of_nonneg Q.right_pos Q.right_eigen (fun i ↦ (P.right_pos i).le)
    P.right_ne_zero P.right_eigen)

/-- For an irreducible relation, the Parry transition probabilities do not depend on the scaling
of the Perron eigenvectors. -/
theorem transition_eq_of_isIrreducible : P.transition = Q.transition := by
  obtain ⟨c, hc, hQ⟩ := hA.exists_pos_eq_smul_of_mulVec_eq_smul P.right_pos P.right_eigen
    (fun i ↦ (Q.right_pos i).le) Q.right_ne_zero Q.right_eigen
  funext i j
  have := P.right_pos i
  simp only [transition_def, hQ, P.root_eq_of_isIrreducible hA Q, Pi.smul_apply, smul_eq_mul]
  have := Q.root_pos
  field_simp

/-- For an irreducible relation, the Parry state masses do not depend on the scaling of the
Perron eigenvectors. -/
theorem mass_eq_of_isIrreducible : P.mass = Q.mass := by
  obtain ⟨c, hc, hQ⟩ := hA.exists_pos_eq_smul_of_mulVec_eq_smul P.right_pos P.right_eigen
    (fun i ↦ (Q.right_pos i).le) Q.right_ne_zero Q.right_eigen
  obtain ⟨d, hd, hQ'⟩ := hA.transpose.exists_pos_eq_smul_of_mulVec_eq_smul P.left_pos
    P.left_eigen (fun i ↦ (Q.left_pos i).le) Q.left_ne_zero Q.left_eigen
  have hmul (i : α) : Q.left i * Q.right i = (d * c) * (P.left i * P.right i) := by
    rw [hQ, hQ', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  funext i
  rw [mass_def, mass_def, normalization_def, normalization_def, hmul]
  simp_rw [hmul]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (mul_pos hd hc).ne']

end Uniqueness

/-- The normalized product of the two eigenvectors as a probability distribution. -/
noncomputable def pmf : PMF α :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (P.mass i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (P.mass_pos i).le), P.sum_mass,
      ENNReal.ofReal_one]

@[simp]
theorem pmf_apply (i : α) : P.pmf i = ENNReal.ofReal (P.mass i) := by
  rw [pmf, PMF.ofFintype_apply]

/-- For an irreducible relation, the initial Parry distribution does not depend on the scaling of
the Perron eigenvectors. -/
theorem pmf_eq_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible) (Q : ParryData A) :
    P.pmf = Q.pmf :=
  PMF.ext fun i ↦ by rw [pmf_apply, pmf_apply, P.mass_eq_of_isIrreducible hA Q]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

-- Not a simp lemma: `PMF.toMeasure_apply_fintype` rewrites the left-hand side first.
theorem toMeasure_pmf_singleton (i : α) : P.pmf.toMeasure {i} = ENNReal.ofReal (P.mass i) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), P.pmf_apply]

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

omit [Nonempty α] in
/-- The Parry kernel gives no mass to forbidden transitions. -/
theorem kernel_apply_setOf_not_eq_zero (i : α) : P.kernel i {j | ¬ A i j} = 0 := by
  rw [kernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
  refine Set.disjoint_left.2 fun j hj hj' ↦ ?_
  rw [PMF.mem_support_iff, PMF.ofFintype_apply, P.transition_eq_zero hj', ENNReal.ofReal_zero] at hj
  exact hj rfl

/-- For an irreducible relation, the Parry kernel does not depend on the scaling of the Perron
eigenvectors. -/
theorem kernel_eq_of_isIrreducible (hA : (sftTransitionMatrix ℝ A).IsIrreducible)
    (Q : ParryData A) : P.kernel = Q.kernel :=
  Kernel.ext fun i ↦ Measure.ext_iff_singleton.2 fun j ↦ by
    rw [kernel_apply_singleton, kernel_apply_singleton, P.transition_eq_of_isIrreducible hA Q]

/-- The initial Parry distribution is invariant under the Parry kernel. -/
theorem invariant_toMeasure_pmf : P.kernel.Invariant P.pmf.toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro j
  simp only [tsum_fintype, kernel_apply_singleton, toMeasure_pmf_singleton]
  have hmul (i : α) : ENNReal.ofReal (P.mass i) * ENNReal.ofReal (P.transition i j) =
      ENNReal.ofReal (P.mass i * P.transition i j) :=
    (ENNReal.ofReal_mul (P.mass_pos i).le).symm
  simp_rw [hmul]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (P.mass_pos i).le (P.transition_nonneg i j)), P.sum_mass_mul_transition]

/-- The stationary one-sided Parry process has entropy equal to the logarithm of the Perron root. -/
theorem measureEntropy_markovChainLaw :
    measureEntropy (markovChainLaw P.pmf.toMeasure P.kernel) (TauCeti.Probability.shift α) =
      ENNReal.ofReal (Real.log P.root) := by
  rw [measureEntropy_markovShift P.invariant_toMeasure_pmf,
    ← P.sum_mass_mul_sum_negMulLog_transition]
  have hk (i j : α) : (P.kernel i).real {j} = P.transition i j := by
    rw [Measure.real, P.kernel_apply_singleton, ENNReal.toReal_ofReal (P.transition_nonneg i j)]
  simp_rw [hk, P.toMeasure_pmf_singleton]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (P.mass_pos i).le (Finset.sum_nonneg fun j _ ↦ P.negMulLog_transition_nonneg i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (P.mass_pos i).le,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ P.negMulLog_transition_nonneg i j)]

end ParryData

end TauCeti
