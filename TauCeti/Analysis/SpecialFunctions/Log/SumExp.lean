/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite log-sum-exp and the soft maximum

Subtracting a constant before exponentiating and adding it back after taking the logarithm
preserves log-sum-exp on a nonempty finite set. Choosing the maximum makes every exponential
at most one and their sum lie between one and the cardinality. These exact real identities
underlie max-shift stabilization of log-domain algorithms; they assert no floating-point
error bounds. The scaled `TauCeti.softMaximum` has a weighted first derivative and a
covariance Hessian, used in Gaussian comparison.
-/

public section

open Real

namespace Finset

variable {ι : Type*}

/-- Log-sum-exp is unchanged by subtracting a common shift inside the exponentials and
adding it back outside the logarithm. The nonempty hypothesis excludes `log 0`. -/
theorem log_sum_exp_eq_add_log_sum_exp_sub (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    log (∑ i ∈ s, exp (f i)) = c + log (∑ i ∈ s, exp (f i - c)) := by
  have hpos : 0 < ∑ i ∈ s, exp (f i) := sum_pos (fun i _ ↦ exp_pos (f i)) hs
  simp_rw [exp_sub, ← sum_div]
  rw [log_div hpos.ne' (exp_ne_zero c), log_exp, add_sub_cancel]

/-- Subtracting the maximum makes each exponential at most one. -/
theorem exp_sub_sup'_le_one (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : exp (f i - s.sup' hs f) ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr (le_sup' f hi))

/-- The sum of exponentials shifted by their maximum is at most the number of terms. -/
theorem sum_exp_sub_sup'_le_card (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    ∑ i ∈ s, exp (f i - s.sup' hs f) ≤ s.card := by
  simpa using sum_le_sum (fun i hi ↦ s.exp_sub_sup'_le_one hs f hi)

/-- The sum of exponentials shifted by their maximum is at least one: a maximizing term
has exponential one. -/
theorem one_le_sum_exp_sub_sup' (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    1 ≤ ∑ i ∈ s, exp (f i - s.sup' hs f) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_mem_eq_sup' hs f
  simpa [hmax] using single_le_sum (fun j _ ↦ exp_nonneg (f j - s.sup' hs f)) hi

end Finset

namespace TauCeti
open ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

/-- The exponential partition is the sum of exponentials of the scaled coordinates. -/
noncomputable def expPartition (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, Real.exp (β * x i)

/-- The normalized exponential weight of a coordinate. -/
noncomputable def softWeight (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  Real.exp (β * x i) / expPartition β x

/-- The soft maximum is the log of the exponential partition divided by the scale. -/
noncomputable def softMaximum (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (expPartition β x) / β

/-- Computes the exponential partition as a finite sum. -/
@[simp] lemma expPartition_def (β : ℝ) (x : EuclideanSpace ℝ ι) :
    expPartition β x = ∑ i, Real.exp (β * x i) := expPartition.eq_def ..

/-- Computes the normalized weight from the partition. -/
@[simp] lemma softWeight_def (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    softWeight β x i = Real.exp (β * x i) / expPartition β x := softWeight.eq_def ..

/-- Computes the soft maximum from the partition. -/
@[simp] lemma softMaximum_def (β : ℝ) (x : EuclideanSpace ℝ ι) :
    softMaximum β x = Real.log (expPartition β x) / β := softMaximum.eq_def ..

/-- The partition is positive when there is at least one coordinate. -/
lemma expPartition_pos [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < expPartition β x := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every normalized exponential weight is nonnegative. -/
lemma softWeight_nonneg (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : 0 ≤ softWeight β x i := by
  rw [softWeight.eq_def, expPartition.eq_def]
  positivity

/-- The normalized exponential weights sum to one on a nonempty index type. -/
lemma sum_softWeight [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, softWeight β x i = 1 := by
  simpa only [softWeight.eq_def, ← Finset.sum_div, ← expPartition.eq_def] using
    div_self (expPartition_pos β x).ne'

/-- The soft maximum on the empty coordinate space is the zero function. -/
@[simp] lemma softMaximum_eq_zero_of_isEmpty [IsEmpty ι] (β : ℝ) :
    softMaximum (ι := ι) β = 0 := by
  ext x
  simp

/-- The soft maximum is twice continuously differentiable, including for an empty index type. -/
lemma contDiff_softMaximum (β : ℝ) : ContDiff ℝ 2 (softMaximum (ι := ι) β) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [softMaximum_eq_zero_of_isEmpty]; exact contDiff_const
  have hp : ContDiff ℝ 2 (expPartition β : EuclideanSpace ℝ ι → ℝ) :=
    ContDiff.sum fun i _ ↦ (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).exp
  exact (hp.log fun x ↦ (expPartition_pos β x).ne').div_const β

/-- The derivative map of a weighted sum of scaled coordinate exponentials. -/
noncomputable def expSumDerivative (β : ℝ) (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i, (a i * Real.exp (β * x i) * β) • PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i

/-- A weighted sum of scaled coordinate exponentials has derivative `expSumDerivative`. -/
lemma hasFDerivAt_expSum (β : ℝ) (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i, a i * Real.exp (β * z i))
      (expSumDerivative β a x) x := by
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  simpa only [PiLp.proj_apply, smul_smul, mul_assoc] using
    (((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i).hasFDerivAt.const_mul β).exp.const_mul
      (a i))

/-- Evaluating the weighted exponential-sum derivative gives a weighted sum of directions. -/
@[simp] lemma expSumDerivative_apply (β : ℝ) (a : ι → ℝ) (x w : EuclideanSpace ℝ ι) :
    expSumDerivative β a x w = β * ∑ i, a i * Real.exp (β * x i) * w i := by
  simp only [expSumDerivative.eq_def, sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The partition derivative is the exponential-sum derivative with unit coefficients. -/
lemma hasFDerivAt_expPartition (β : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (expPartition β) (expSumDerivative β 1 x) x := by
  have h := hasFDerivAt_expSum β (1 : ι → ℝ) x
  simp only [Pi.one_apply, one_mul] at h
  exact h

/-- At nonzero scale the directional derivative is the soft-weighted sum of the direction. -/
lemma fderiv_softMaximum_apply {β : ℝ} (hβ : β ≠ 0) (x w : EuclideanSpace ℝ ι) :
    fderiv ℝ (softMaximum β) x w = ∑ i, softWeight β x i * w i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have hz := hasFDerivAt_expPartition β x
  have hp := (expPartition_pos β x).ne'
  have he : fderiv ℝ (fun z ↦ softMaximum β z) x =
      β⁻¹ • ((expPartition β x)⁻¹ • expSumDerivative β 1 x) := by
    simpa only [softMaximum.eq_def, div_eq_inv_mul] using ((hz.log hp).const_mul β⁻¹).fderiv
  rw [he]
  simp only [smul_apply, smul_eq_mul, expSumDerivative_apply, Pi.one_apply, one_mul,
    softWeight.eq_def, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hβ, hp]

/-- The soft-maximum Hessian is the scale times the covariance of the two directions
under the normalized exponential weights. -/
lemma iteratedFDeriv_two_softMaximum (β : ℝ)
    (x : EuclideanSpace ℝ ι) (v : Fin 2 → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x v =
      β * ((∑ i, softWeight β x i * v 0 i * v 1 i) -
        (∑ i, softWeight β x i * v 0 i) * (∑ i, softWeight β x i * v 1 i)) := by
  by_cases hβ : β = 0
  · subst β
    have hz : softMaximum (ι := ι) 0 = 0 := funext fun y ↦ by simp
    rw [hz]
    simp
  rcases isEmpty_or_nonempty ι with h | h
  · rw [softMaximum_eq_zero_of_isEmpty]
    simp
  have hz := hasFDerivAt_expPartition β x
  have hp := (expPartition_pos β x).ne'
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (softMaximum β)) x :=
    ((contDiff_softMaximum β).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have heval := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x)
  have hquot := (hasFDerivAt_expSum β (v 1) x).mul ((hasDerivAt_inv hp).comp_hasFDerivAt x hz)
  have hgrad : (fun y ↦ (∑ i, v 1 i * Real.exp (β * y i)) * (expPartition β y)⁻¹) =
      fun y ↦ fderiv ℝ (softMaximum β) y (v 1) := by
    funext y
    rw [fderiv_softMaximum_apply hβ]
    simp only [softWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v 1 i) _
  have hquot : HasFDerivAt (fun y ↦ (∑ i, v 1 i * Real.exp (β * y i)) *
      (expPartition β y)⁻¹) _ x := hquot
  rw [hgrad] at hquot
  have heq := congrArg (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ l (v 0)) (heval.unique hquot)
  simp only [comp_zero, zero_add, flip_apply] at heq
  rw [iteratedFDeriv_two_apply, heq]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, expSumDerivative_apply,
    Pi.one_apply, one_mul, softWeight.eq_def, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_assoc]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

/-- For positive scale the soft maximum exceeds the coordinate maximum by at most
`Real.log (Fintype.card ι) / β`. -/
lemma softMaximum_bounds [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ softMaximum β x ∧
      softMaximum β x ≤ Finset.univ.sup' Finset.univ_nonempty x +
        Real.log (Fintype.card ι) / β := by
  let s : Finset ι := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  have hm : s.sup' hs (fun i ↦ β * x i) = β * s.sup' hs x :=
    (Finset.apply_sup'_eq_sup'_comp hs (β * ·)
      (monotone_mul_left_of_nonneg hβ.le).map_sup).symm
  have hlo := s.one_le_sum_exp_sub_sup' hs (fun i ↦ β * x i)
  have hhi := s.sum_exp_sub_sup'_le_card hs (fun i ↦ β * x i)
  have hlog := s.log_sum_exp_eq_add_log_sum_exp_sub hs (fun i ↦ β * x i) (β * s.sup' hs x)
  rw [hm] at hlo hhi
  constructor
  · rw [softMaximum.eq_def, le_div_iff₀ hβ, mul_comm, expPartition.eq_def, hlog]
    exact le_add_of_nonneg_right (Real.log_nonneg hlo)
  · rw [softMaximum.eq_def, div_le_iff₀ hβ, expPartition.eq_def, hlog, add_mul,
      div_mul_cancel₀ _ hβ.ne', mul_comm _ β]
    simpa only [s, Finset.card_univ] using
      add_le_add (le_refl (β * s.sup' hs x)) (Real.log_le_log (zero_lt_one.trans_le hlo) hhi)

/-- The operator norm of the soft-maximum Hessian is bounded by `2 * β` for `0 ≤ β`. -/
lemma norm_iteratedFDeriv_two_softMaximum_le {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (softMaximum β) x‖ ≤ 2 * β := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_two_softMaximum, Fin.prod_univ_two, norm_mul, Real.norm_of_nonneg hβ]
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, norm_zero]
    positivity
  have hw (a : ι → ℝ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C) :
      ‖∑ i, softWeight β x i * a i‖ ≤ C := by
    simpa only [Metric.mem_closedBall, dist_zero_right, smul_eq_mul] using
      (convex_closedBall (0 : ℝ) C).sum_mem (t := Finset.univ)
        (fun i _ ↦ softWeight_nonneg β x i) (sum_softWeight β x)
        (fun i _ ↦ Metric.mem_closedBall.2 (by simpa only [dist_zero_right] using ha i))
  have hv (k : Fin 2) (i : ι) : ‖v k i‖ ≤ ‖v k‖ := PiLp.norm_apply_le (v k) i
  simp only [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ).trans ?_
  rw [norm_mul]
  have hd := hw (fun i ↦ v 0 i * v 1 i) (‖v 0‖ * ‖v 1‖) fun i ↦ by
    rw [norm_mul]
    gcongr <;> apply hv
  have hp := mul_le_mul (hw _ _ (hv 0)) (hw _ _ (hv 1)) (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hd hp) hβ]

variable [DecidableEq ι]

/-- The coordinate Hessian is the scale times a diagonal weight minus the product of
the corresponding weights. -/
lemma iteratedFDeriv_two_softMaximum_single (β : ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      β * ((if i = j then softWeight β x i else 0) - softWeight β x i * softWeight β x j) := by
  rw [iteratedFDeriv_two_softMaximum]
  by_cases hij : i = j <;> simp [PiLp.single_apply, mul_ite, hij, eq_comm, -softWeight_def]

/-- Nonnegative entry combinations `A i i + A j j - 2 * A i j` give a
nonnegative Hessian contraction. -/
lemma softMaximum_hessian_sum_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i i + A j j - 2 * A i j)
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 (softMaximum β) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  let p := softWeight β x
  have hp : ∑ i, p i = 1 := sum_softWeight β x
  have hweight : softWeight β x = p := rfl
  simp only [iteratedFDeriv_two_softMaximum_single, hweight,
    mul_left_comm _ β, ← Finset.mul_sum]
  refine mul_nonneg hβ ?_
  have hdiag : (∑ i, ∑ j, A i i * (p i * p j)) = ∑ i, A i i * p i := by
    simp only [← mul_assoc, ← Finset.mul_sum, hp, mul_one]
  have hdiag' : (∑ i, ∑ j, A j j * (p i * p j)) = ∑ i, A i i * p i := by
    rw [Finset.sum_comm, ← hdiag]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (p j)]
  have hh : 0 ≤ ∑ i, ∑ j, (A i i + A j j - 2 * A i j) * (p i * p j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hA i j) (mul_nonneg (softWeight_nonneg β x i) (softWeight_nonneg β x j))
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hdiag'] at hh
  simp only [mul_assoc, ← Finset.mul_sum] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  linarith

end TauCeti
