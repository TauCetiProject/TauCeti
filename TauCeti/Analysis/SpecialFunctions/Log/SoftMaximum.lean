/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.Log.SumExp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The soft maximum on finite Euclidean spaces

The log-sum-exp function `TauCeti.softMaximum` has a weighted first derivative and a
covariance Hessian (`TauCeti.iteratedFDeriv_two_softMaximum`). The finite log-sum-exp
shift identities bound its error as an approximation to the coordinate maximum.
-/

public section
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

/-- The partition is zero when there are no coordinates. -/
@[simp] lemma expPartition_eq_zero_of_isEmpty [IsEmpty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    expPartition β x = 0 := by
  rw [expPartition.eq_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

/-- At scale zero the soft maximum is the zero function. -/
@[simp] lemma softMaximum_zero : softMaximum (ι := ι) 0 = 0 := by
  funext x
  rw [softMaximum.eq_def, div_zero, Pi.zero_apply]

/-- The partition is positive when there is at least one coordinate. -/
lemma expPartition_pos [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) : 0 < expPartition β x := by
  rw [expPartition.eq_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every normalized exponential weight is nonnegative. -/
@[simp] lemma softWeight_nonneg (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ softWeight β x i := by
  rw [softWeight.eq_def, expPartition.eq_def]
  positivity

/-- The normalized exponential weights sum to one on a nonempty index type. -/
lemma sum_softWeight [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) : ∑ i, softWeight β x i = 1 := by
  simp_rw [softWeight.eq_def]
  rw [← Finset.sum_div]
  rw [← expPartition.eq_def]
  exact div_self (expPartition_pos β x).ne'

/-- The soft maximum on the empty coordinate space is the zero function. -/
@[simp] lemma softMaximum_eq_zero_of_isEmpty [IsEmpty ι] (β : ℝ) : softMaximum (ι := ι) β = 0 := by
  ext x
  rw [softMaximum.eq_def, expPartition_eq_zero_of_isEmpty, Real.log_zero, zero_div, Pi.zero_apply]

/-- The soft maximum is twice continuously differentiable, including for an empty index type. -/
lemma contDiff_softMaximum (β : ℝ) : ContDiff ℝ 2 (softMaximum (ι := ι) β) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [softMaximum_eq_zero_of_isEmpty]
    exact contDiff_const
  have hp : ContDiff ℝ 2 (expPartition β : EuclideanSpace ℝ ι → ℝ) := by
    rw [funext (expPartition.eq_def β)]
    exact ContDiff.sum fun i _ ↦ (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).exp
  rw [funext (softMaximum.eq_def β)]
  exact (hp.log fun x ↦ (expPartition_pos β x).ne').div_const β

/-- The derivative map of a weighted sum of scaled coordinate exponentials. -/
private noncomputable def expSumDerivative (β : ℝ) (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i, (a i * Real.exp (β * x i) * β) • PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i

/-- A weighted sum of scaled coordinate exponentials has derivative `expSumDerivative`. -/
private lemma hasFDerivAt_expSum (β : ℝ) (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i, a i * Real.exp (β * z i))
      (expSumDerivative β a x) x := by
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  simpa only [PiLp.proj_apply, smul_smul, mul_assoc] using
    (((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i).hasFDerivAt.const_mul β).exp.const_mul
      (a i))

/-- Evaluating the weighted exponential-sum derivative gives a weighted sum of directions. -/
@[simp] private lemma expSumDerivative_apply (β : ℝ) (a : ι → ℝ) (x w : EuclideanSpace ℝ ι) :
    expSumDerivative β a x w = β * ∑ i, a i * Real.exp (β * x i) * w i := by
  rw [expSumDerivative.eq_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The partition derivative is the exponential-sum derivative with unit coefficients. -/
private lemma hasFDerivAt_expPartition (β : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (expPartition β) (expSumDerivative β 1 x) x := by
  rw [funext (expPartition.eq_def β)]
  simpa only [Pi.one_apply, one_mul] using hasFDerivAt_expSum β (1 : ι → ℝ) x

/-- At nonzero scale the derivative of the soft maximum is the weighted sum of coordinate
projections. -/
lemma hasFDerivAt_softMaximum {β : ℝ} (hβ : β ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (softMaximum β) (∑ i, softWeight β x i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simpa only [softMaximum_eq_zero_of_isEmpty, Finset.univ_eq_empty, Finset.sum_empty] using
      (hasFDerivAt_zero (𝕜 := ℝ) (F := ℝ) x)
  have hz := hasFDerivAt_expPartition β x
  have hp := (expPartition_pos β x).ne'
  have hmap : β⁻¹ • ((expPartition β x)⁻¹ • expSumDerivative β 1 x) =
      ∑ i, softWeight β x i • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext w
    simp only [smul_apply, smul_eq_mul, expSumDerivative_apply, Pi.one_apply, one_mul,
      sum_apply, PiLp.proj_apply, softWeight.eq_def, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [hβ, hp]
  rw [← hmap]
  rw [funext (softMaximum.eq_def β)]
  simpa only [div_eq_inv_mul] using (hz.log hp).const_mul β⁻¹

/-- The soft maximum is differentiable at every scale. -/
lemma differentiable_softMaximum (β : ℝ) : Differentiable ℝ (softMaximum (ι := ι) β) := by
  by_cases hβ : β = 0
  · subst β
    rw [softMaximum_zero]
    exact differentiable_const _
  exact fun x ↦ (hasFDerivAt_softMaximum hβ x).differentiableAt

/-- At nonzero scale the directional derivative is the soft-weighted sum of the direction. -/
lemma fderiv_softMaximum_apply {β : ℝ} (hβ : β ≠ 0) (x w : EuclideanSpace ℝ ι) :
    fderiv ℝ (softMaximum β) x w = ∑ i, softWeight β x i * w i := by
  rw [(hasFDerivAt_softMaximum hβ x).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]

/-- The soft-maximum Hessian is the scale times the covariance of the two directions
under the normalized exponential weights. -/
lemma iteratedFDeriv_two_softMaximum (β : ℝ)
    (x : EuclideanSpace ℝ ι) (v : Fin 2 → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x v =
      β * ((∑ i, softWeight β x i * v 0 i * v 1 i) -
        (∑ i, softWeight β x i * v 0 i) * (∑ i, softWeight β x i * v 1 i)) := by
  by_cases hβ : β = 0
  · subst β
    simp [softMaximum_zero]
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
    simp_rw [softWeight.eq_def, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    rw [div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v 1 i) _
  simp only [Pi.mul_def, Function.comp_apply, hgrad] at hquot
  have heq := congrArg (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ l (v 0)) (heval.unique hquot)
  simp only [comp_zero, zero_add, flip_apply] at heq
  rw [iteratedFDeriv_two_apply, heq]
  simp only [add_apply, smul_apply, smul_eq_mul, expSumDerivative_apply,
    Pi.one_apply, one_mul]
  simp_rw [softWeight.eq_def, div_mul_eq_mul_div, ← mul_assoc]
  simp only [← Finset.sum_div]
  have hfirst (w : EuclideanSpace ℝ ι) :
      (∑ i, v 1 i * Real.exp (β * x i) * w i) =
        ∑ i, Real.exp (β * x i) * w i * v 1 i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hsecond : (∑ i, v 1 i * Real.exp (β * x i)) = ∑ i, Real.exp (β * x i) * v 1 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfirst, hsecond]
  field [hp]

/-- At positive scale the largest coordinate is a lower bound for the soft maximum. -/
lemma sup'_le_softMaximum [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ softMaximum β x := by
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty x
  -- Exponentiating the lower bound reduces it to a single term of the partition.
  rw [softMaximum.eq_def, le_div_iff₀ hβ, mul_comm, Real.le_log_iff_exp_le (expPartition_pos β x),
    hmax, expPartition.eq_def]
  exact Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (β * x j)) hi

/-- At nonzero scale the soft maximum is at most the largest coordinate plus
`Real.log (Fintype.card ι) / β`. -/
lemma softMaximum_le_sup'_add_log_card_div [Nonempty ι] {β : ℝ} (hβ₀ : β ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    softMaximum β x ≤ Finset.univ.sup' Finset.univ_nonempty x + Real.log (Fintype.card ι) / β := by
  rcases lt_or_gt_of_ne hβ₀ with hβ | hβ
  · -- At negative scale every partition term is at least the term at the largest coordinate.
    let m := Finset.univ.sup' Finset.univ_nonempty x
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [softMaximum.eq_def, div_le_iff_of_neg hβ, add_mul, div_mul_cancel₀ _ hβ₀]
    -- Collect the scale and cardinality terms into one logarithm.
    rw [mul_comm m β, add_comm, ← Real.log_exp (β * m),
      ← Real.log_mul hc.ne' (Real.exp_pos (β * m)).ne']
    apply Real.log_le_log (mul_pos hc (Real.exp_pos _))
    rw [expPartition.eq_def]
    calc
      _ = ∑ _i : ι, Real.exp (β * m) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonpos_left (Finset.le_sup' x (Finset.mem_univ i)) hβ.le
  -- At positive scale use the shifted partition bound.
  let s : Finset ι := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  have hm : s.sup' hs (fun i ↦ β * x i) = β * s.sup' hs x :=
    (Finset.apply_sup'_eq_sup'_comp hs (β * ·)
      (monotone_mul_left_of_nonneg hβ.le).map_sup).symm
  have hlo := s.one_le_sum_exp_sub_sup' hs (fun i ↦ β * x i)
  have hhi := s.sum_exp_sub_sup'_le_card hs (fun i ↦ β * x i)
  have hlog := s.log_sum_exp_eq_add_log_sum_exp_sub hs (fun i ↦ β * x i) (β * s.sup' hs x)
  rw [hm] at hlo hhi
  -- Clear the positive scale, then subtract the common shift inside the logarithm.
  rw [softMaximum.eq_def, div_le_iff₀ hβ, expPartition.eq_def, hlog, add_mul,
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
  have hp : ‖∑ i, softWeight β x i * v 0 i‖ * ‖∑ i, softWeight β x i * v 1 i‖ ≤
      ‖v 0‖ * ‖v 1‖ := by
    gcongr
    · exact hw _ _ (hv 0)
    · exact hw _ _ (hv 1)
  calc
    _ ≤ β * (‖v 0‖ * ‖v 1‖ + ‖v 0‖ * ‖v 1‖) := by gcongr
    _ = _ := by ring

variable [DecidableEq ι]

/-- The coordinate Hessian is the scale times a diagonal weight minus the product of
the corresponding weights. -/
lemma iteratedFDeriv_two_softMaximum_single (β : ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      β * ((if i = j then softWeight β x i else 0) - softWeight β x i * softWeight β x j) := by
  rw [iteratedFDeriv_two_softMaximum]
  by_cases hij : i = j <;> simp [PiLp.single_apply, mul_ite, hij, eq_comm]

end TauCeti
