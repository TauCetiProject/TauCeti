/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The soft maximum on finite Euclidean spaces

The log-sum-exp function `TauCeti.softMaximum` has a weighted first derivative and a
covariance Hessian (`TauCeti.iteratedFDeriv_two_softMaximum_apply`). Its coordinate entries
give a nonnegative contraction under the entry condition in
`TauCeti.sum_sum_mul_iteratedFDeriv_two_softMaximum_single_nonneg`. The finite
log-sum-exp shift identities bound its error as an approximation to the coordinate maximum.
At positive scale it lies above its tangent hyperplanes
(`TauCeti.sum_softWeight_mul_sub_le_softMaximum_sub`), by Jensen's inequality for `exp`.
The normalized exponential weights `TauCeti.softWeight` are the softmax of the scaled coordinates
(`TauCeti.softWeight_eq_softmax`).

The file also gives the gradient of `z ↦ log (∑ j ∈ s, exp (z j))` on `ι → ℝ` for a finite set
`s`, with no finiteness assumption on `ι` (`Finset.hasFDerivAt_log_sum_exp`); for `s = univ` its
weights are `TauCeti.softmax z`.
-/

public section
namespace TauCeti
open ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

/-- The exponential partition is the sum of exponentials of the scaled coordinates. -/
noncomputable def expPartition (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, Real.exp (β * x i)

/-- `expPartition` sums the exponentials of the scaled coordinates. -/
lemma expPartition_def (β : ℝ) (x : EuclideanSpace ℝ ι) :
    expPartition β x = ∑ i, Real.exp (β * x i) := by rw [expPartition.eq_def]

/-- The normalized exponential weight of a coordinate. -/
noncomputable def softWeight (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  Real.exp (β * x i) / expPartition β x

/-- `softWeight` divides the coordinate exponential by the partition. -/
lemma softWeight_def (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    softWeight β x i = Real.exp (β * x i) / expPartition β x := by rw [softWeight.eq_def]

/-- The soft maximum is the log of the exponential partition divided by the scale. -/
noncomputable def softMaximum (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (expPartition β x) / β

/-- `softMaximum` divides the log partition by the scale. -/
lemma softMaximum_def (β : ℝ) (x : EuclideanSpace ℝ ι) :
    softMaximum β x = Real.log (expPartition β x) / β := by rw [softMaximum.eq_def]

/-- At scale zero the soft maximum is the zero function. -/
@[simp] lemma softMaximum_zero : softMaximum (ι := ι) 0 = 0 := by
  funext x
  rw [softMaximum_def, div_zero, Pi.zero_apply]

/-- The partition is positive when there is at least one coordinate. -/
lemma expPartition_pos [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) : 0 < expPartition β x := by
  rw [expPartition_def]
  exact Finset.univ.sum_exp_pos Finset.univ_nonempty _

/-- Every normalized exponential weight is nonnegative. -/
lemma softWeight_nonneg (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : 0 ≤ softWeight β x i := by
  rw [softWeight_def, expPartition_def]
  positivity

/-- The normalized exponential weights sum to one on a nonempty index type. -/
@[simp] lemma sum_softWeight [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, softWeight β x i = 1 := by
  simp_rw [softWeight_def]
  rw [← Finset.sum_div]
  rw [← expPartition_def]
  exact div_self (expPartition_pos β x).ne'

/-- The normalized exponential weights of the soft maximum are the softmax of the scaled
coordinates. -/
theorem softWeight_eq_softmax (β : ℝ) (x : EuclideanSpace ℝ ι) :
    softWeight β x = softmax (β • WithLp.ofLp x) := by
  funext i
  simp [softWeight_def, expPartition_def, softmax_apply]

/-- The soft maximum on the empty coordinate space is the zero function. -/
@[simp] lemma softMaximum_eq_zero_of_isEmpty [IsEmpty ι] (β : ℝ) : softMaximum (ι := ι) β = 0 := by
  ext x
  simp only [softMaximum_def, expPartition_def, Finset.univ_eq_empty, Finset.sum_empty,
    Real.log_zero, zero_div, Pi.zero_apply]

/-- The soft maximum is continuously differentiable to every order, including for an empty
index type. -/
lemma contDiff_softMaximum {n : WithTop ℕ∞} (β : ℝ) : ContDiff ℝ n (softMaximum (ι := ι) β) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [softMaximum_eq_zero_of_isEmpty]
    exact contDiff_const
  have hp : ContDiff ℝ n (expPartition β : EuclideanSpace ℝ ι → ℝ) := by
    rw [funext (expPartition_def β)]
    exact ContDiff.sum fun i _ ↦ (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).exp
  rw [funext (softMaximum_def β)]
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
  rw [funext (expPartition_def β)]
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
      sum_apply, PiLp.proj_apply, softWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [hβ, hp]
  rw [← hmap]
  rw [funext (softMaximum_def β)]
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

/-- The derivative of the directional derivative of `softMaximum` is the weighted
covariance with the fixed direction, scaled by `β`. -/
lemma hasFDerivAt_fderiv_softMaximum_apply (β : ℝ) (x w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ fderiv ℝ (softMaximum β) y w)
      (β • ((∑ i, (softWeight β x i * w i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
        (∑ i, softWeight β x i * w i) • ∑ i, softWeight β x i • EuclideanSpace.proj (𝕜 := ℝ) i))
      x := by
  by_cases hβ : β = 0
  · subst β
    simpa only [softMaximum_zero, fderiv_zero, Pi.zero_apply, zero_apply, zero_smul] using
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  rcases isEmpty_or_nonempty ι with h | h
  · simpa only [softMaximum_eq_zero_of_isEmpty, fderiv_zero, Pi.zero_apply, zero_apply,
      Finset.univ_eq_empty, Finset.sum_empty, zero_smul, sub_zero, smul_zero] using
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  have hz := hasFDerivAt_expPartition β x
  have hp := (expPartition_pos β x).ne'
  have hquot := (hasFDerivAt_expSum β w x).mul ((hasDerivAt_inv hp).comp_hasFDerivAt x hz)
  have hgrad : (fun y ↦ (∑ i, w i * Real.exp (β * y i)) * (expPartition β y)⁻¹) =
      fun y ↦ fderiv ℝ (softMaximum β) y w := by
    funext y
    rw [fderiv_softMaximum_apply hβ]
    simp_rw [softWeight_def, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    rw [div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) _
  simp only [Pi.mul_def, Function.comp_apply, hgrad] at hquot
  refine hquot.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  -- Evaluate the quotient derivative and normalize it to weighted sums.
  simp only [add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
    expSumDerivative_apply, Pi.one_apply, one_mul]
  simp_rw [softWeight_def, div_mul_eq_mul_div, ← mul_assoc, ← Finset.sum_div,
    mul_comm (w _) (Real.exp _)]
  field [hp]

/-- The soft-maximum Hessian is the scale times the covariance of the two directions
under the normalized exponential weights. -/
@[simp] lemma iteratedFDeriv_two_softMaximum_apply (β : ℝ)
    (x : EuclideanSpace ℝ ι) (v : Fin 2 → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x v =
      β * ((∑ i, softWeight β x i * v 0 i * v 1 i) -
        (∑ i, softWeight β x i * v 0 i) * (∑ i, softWeight β x i * v 1 i)) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (softMaximum β)) x :=
    ((contDiff_softMaximum (n := 2) β).fderiv_right (m := 1) (by norm_num)).differentiable
      (by simp) x
  -- Identify the derivative of the evaluated gradient by uniqueness.
  have heval := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x)
  have heq := congrArg (fun l : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ l (v 0))
    (heval.unique (hasFDerivAt_fderiv_softMaximum_apply β x (v 1)))
  simp only [comp_zero, zero_add, flip_apply] at heq
  rw [iteratedFDeriv_two_apply, heq]
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  rw [mul_comm (∑ i, softWeight β x i * v 1 i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_right_comm]

/-- At positive scale the largest coordinate is a lower bound for the soft maximum. -/
lemma sup'_le_softMaximum [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ softMaximum β x := by
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty x
  have hsum : Real.exp (β * x i) ≤ expPartition β x := by
    rw [expPartition_def]
    exact Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (β * x j)) hi
  have hlog : β * x i ≤ Real.log (expPartition β x) :=
    (Real.le_log_iff_exp_le (expPartition_pos β x)).2 hsum
  rw [softMaximum_def]
  apply (le_div_iff₀ hβ).2
  calc
    Finset.univ.sup' Finset.univ_nonempty x * β = β * x i := by rw [hmax, mul_comm]
    _ ≤ Real.log (expPartition β x) := hlog

/-- At nonzero scale the soft maximum is at most the largest coordinate plus
`Real.log (Fintype.card ι) / β`. -/
lemma softMaximum_le_sup'_add_log_card_div [Nonempty ι] {β : ℝ} (hβ₀ : β ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    softMaximum β x ≤ Finset.univ.sup' Finset.univ_nonempty x + Real.log (Fintype.card ι) / β := by
  let m := Finset.univ.sup' Finset.univ_nonempty x
  have hscale : (m + Real.log (Fintype.card ι) / β) * β =
      β * m + Real.log (Fintype.card ι) := by field_simp
  rw [softMaximum_def]
  rcases lt_or_gt_of_ne hβ₀ with hβ | hβ
  · -- At negative scale every partition term is at least the term at the largest coordinate.
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hexp : (Fintype.card ι : ℝ) * Real.exp (β * m) ≤ expPartition β x := by
      rw [expPartition_def]
      calc
        _ = ∑ _i : ι, Real.exp (β * m) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr <|
          mul_le_mul_of_nonpos_left (Finset.le_sup' x (Finset.mem_univ i)) hβ.le
    apply (div_le_iff_of_neg hβ).2
    calc
      _ = β * m + Real.log (Fintype.card ι) := hscale
      _ = Real.log ((Fintype.card ι : ℝ) * Real.exp (β * m)) := by
        rw [Real.log_mul hc.ne' (Real.exp_pos _).ne']
        simp only [Real.log_exp, add_comm]
      _ ≤ Real.log (expPartition β x) := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hexp
  · -- At positive scale use the shifted partition bound.
    have hm : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β * x i) = β * m :=
      (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (β * ·)
        (monotone_mul_left_of_nonneg hβ.le).map_sup).symm
    have hlo := Finset.univ.one_le_sum_exp_sub_sup' Finset.univ_nonempty (fun i ↦ β * x i)
    have hhi := Finset.univ.sum_exp_sub_sup'_le_card Finset.univ_nonempty (fun i ↦ β * x i)
    rw [hm] at hlo hhi
    apply (div_le_iff₀ hβ).2
    calc
      Real.log (expPartition β x) = β * m + Real.log (∑ i, Real.exp (β * x i - β * m)) := by
        rw [expPartition_def]
        exact Finset.univ.log_sum_exp_eq_add_log_sum_exp_sub Finset.univ_nonempty _ _
      _ ≤ β * m + Real.log (Fintype.card ι) := by
        exact add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hlo)
          (by simpa only [Finset.card_univ] using hhi)) _
      _ = _ := hscale.symm

/-- **Tangent-plane bound for the soft maximum.** At positive scale the soft maximum lies above
its tangent hyperplanes: the increment from `x` to `y` is at least the soft-weighted average of
the coordinate increments `y i - x i`. This is the first-order convexity inequality for
log-sum-exp, whose gradient at `x` is the vector of weights `softWeight β x`
(`TauCeti.hasFDerivAt_softMaximum`). -/
lemma sum_softWeight_mul_sub_le_softMaximum_sub {β : ℝ} (hβ : 0 < β) (x y : EuclideanSpace ℝ ι) :
    ∑ i, softWeight β x i * (y i - x i) ≤ softMaximum β y - softMaximum β x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have hZ := expPartition_pos β x
  set S := ∑ i, softWeight β x i * Real.exp (β * (y i - x i)) with hS
  -- The partition at `y` is the partition at `x` times the weighted mean `S` of the
  -- exponentials of the scaled increments.
  have hy : expPartition β y = expPartition β x * S := by
    simp only [hS, Finset.mul_sum, softWeight_def, expPartition_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← expPartition_def, div_mul_eq_mul_div, mul_div_cancel₀ _ hZ.ne', ← Real.exp_add]
    ring_nf
  have hSpos : 0 < S := by
    have := expPartition_pos β y
    rw [hy] at this
    exact pos_of_mul_pos_right this hZ.le
  -- Jensen's inequality for `exp` with the weights `softWeight β x`.
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := softWeight β x)
    (p := fun i ↦ β * (y i - x i)) (fun i _ ↦ softWeight_nonneg β x i) (sum_softWeight β x)
    (fun i _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hlog : β * ∑ i, softWeight β x i * (y i - x i) ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hSpos, Finset.mul_sum]
    simpa only [mul_left_comm β] using hJ
  rw [softMaximum_def, softMaximum_def, hy, Real.log_mul hZ.ne' hSpos.ne', ← sub_div,
    add_sub_cancel_left, le_div_iff₀ hβ, mul_comm]
  exact hlog

/-- The operator norm of the soft-maximum Hessian is bounded by `2 * β` for `0 ≤ β`. -/
lemma norm_iteratedFDeriv_two_softMaximum_le {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (softMaximum β) x‖ ≤ 2 * β := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_two_softMaximum_apply, Fin.prod_univ_two, norm_mul, Real.norm_of_nonneg hβ]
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
lemma iteratedFDeriv_two_softMaximum_apply_single
    (β : ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      β * ((if i = j then softWeight β x i else 0) - softWeight β x i * softWeight β x j) := by
  rw [iteratedFDeriv_two_softMaximum_apply]
  by_cases hij : i = j <;> simp [PiLp.single_apply, mul_ite, hij, eq_comm]

/-- Nonnegative symmetrized entry combinations `A i i + A j j - (A i j + A j i)` give a
nonnegative Hessian contraction. -/
lemma sum_sum_mul_iteratedFDeriv_two_softMaximum_single_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i i + A j j - (A i j + A j i))
    {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 (softMaximum β) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  let p := softWeight β x
  have hp : ∑ i, p i = 1 := sum_softWeight β x
  simp only [iteratedFDeriv_two_softMaximum_apply_single, mul_left_comm _ β, ← Finset.mul_sum]
  refine mul_nonneg hβ ?_
  have hdiag : (∑ i, ∑ j, A i i * (p i * p j)) = ∑ i, A i i * p i := by
    simp only [← mul_assoc, ← Finset.mul_sum, hp, mul_one]
  have hswap (B : ι → ι → ℝ) :
      (∑ i, ∑ j, B j i * (p i * p j)) = ∑ i, ∑ j, B i j * (p i * p j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (p j)]
  have hdiag' := (hswap fun i _ ↦ A i i).trans hdiag
  have hh : 0 ≤ ∑ i, ∑ j, (A i i + A j j - (A i j + A j i)) * (p i * p j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hA i j) (mul_nonneg (softWeight_nonneg β x i) (softWeight_nonneg β x j))
  -- The two off-diagonal sums coincide by swapping their indices.
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hdiag',
    hswap (fun i j ↦ A i j)] at hh
  simp only [p] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  linarith only [hh]
end TauCeti

/-! ### Log-sum-exp on `ι → ℝ` -/

namespace Finset

open TauCeti

variable {ι : Type*}

/-- **The gradient of log-sum-exp.** The derivative of `z ↦ log (∑ j ∈ s, exp (z j))` on
`ι → ℝ` weights the coordinate projection of each `i ∈ s` by `exp (z i) / ∑ j ∈ s, exp (z j)`;
for `s = univ` these weights are `TauCeti.softmax z`. For empty `s` the sum is `0`, so under
Lean's convention `Real.log 0 = 0` the function is constantly zero and so is its derivative. -/
theorem hasFDerivAt_log_sum_exp (s : Finset ι) (z : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ Real.log (∑ j ∈ s, Real.exp (z j)))
      (∑ i ∈ s, (Real.exp (z i) / ∑ j ∈ s, Real.exp (z j)) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) z := by
  -- `TauCeti.hasFDerivAt_softMaximum` at scale one, read through the restriction `L` of
  -- `ι → ℝ` to the coordinates in `s`.
  let L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ s :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s ↦ ℝ)).symm.toContinuousLinearMap.comp
      (Pi.compRightL ℝ (fun _ : ι ↦ ℝ) (Subtype.val : s → ι))
  have hL (w : ι → ℝ) (i : s) : L w i = w i := by
    simp [L]
  refine (((hasFDerivAt_softMaximum one_ne_zero (L z)).comp_continuousLinearMap L z).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, PiLp.proj_apply, hL,
      ContinuousLinearMap.proj_apply, smul_eq_mul, softWeight_def, expPartition_def, one_mul]
    rw [Finset.sum_coe_sort s fun i ↦ Real.exp (z i), Finset.sum_coe_sort s
      fun i ↦ Real.exp (z i) / (∑ j ∈ s, Real.exp (z j)) * v i]
  · simp only [softMaximum_def, expPartition_def, Function.comp_apply, hL, one_mul, div_one]
    rw [Finset.sum_coe_sort s fun i ↦ Real.exp (w i)]

end Finset
