/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Calculus.Newton
public import TauCeti.Analysis.Normed.Ring.StableSequence
import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The damped Newton method

Newton's method for a system `f x = 0` converges only from starting points close to a zero. The
damped Newton method of Stoer and Bulirsch globalizes it: it keeps the Newton direction
`d = Df(x)⁻¹ f(x)` but shortens the step to `x - 2⁻ⁱ d`, choosing the step length by a
sufficient-decrease test on the merit function `h(x) = ‖f x‖²`.

Let `γ(x) = 1 / (‖Df(x)‖ ‖Df(x)⁻¹‖)` be the reciprocal condition number of the derivative. The step
length `2⁻ʲ` is acceptable at `x` when
`h(x - 2⁻ʲ d) ≤ h(x) - 2⁻ʲ (γ(x) / 4) ‖d‖ ‖Dh(x)‖`. A damped Newton step takes the least acceptable
`j` and moves to the point `x - 2⁻ⁱ d`, `i ≤ j`, of least merit among `x - 2⁻ˡ d`, `l ≤ j`.

The Newton direction is a descent direction of `h`: `Dh(x)(-d) = -2 h(x)`, so at a point where
`Df(x)` is invertible, `x` is stationary for `h` exactly when it is a zero of `f`. Since moreover
`γ(x) ‖d‖ ‖Dh(x)‖ ≤ 2 h(x)`, some step length is always acceptable, and damped Newton sequences
exist from every starting point; along them `h` decreases. If the derivative is continuous and
invertible at a cluster point `z` of such a sequence, one step length is acceptable uniformly near
`z` with a decrease bounded below, so `z` cannot be a point where `h` is positive. When the level
set `{x | h x ≤ h x₀}` is compact this gives global convergence in the sense of cluster points.

The function `f : E → F` maps a real normed space to a real inner product space; only the
convergence theorems need `E` to be complete. Inverses are `ContinuousLinearMap.inverse`, which is
`0` at a noninvertible map, so `newtonDir f x = 0` there and every step length is acceptable.

## Main definitions

The Newton direction `TauCeti.newtonDir` is defined with the Newton map.

* `TauCeti.sqResidual`: the merit function `‖f x‖²`.
* `TauCeti.invCond`: the reciprocal condition number `1 / (‖A‖ ‖A⁻¹‖)`.
* `TauCeti.IsDampedAcceptable`: the acceptance test for the step length `2⁻ʲ`.
* `TauCeti.IsDampedNewtonStep`, `TauCeti.IsDampedNewtonSeq`: damped Newton steps and sequences.

## Main results

* `TauCeti.fderiv_sqResidual_neg_newtonDir`: the descent identity `Dh(x)(-d) = -2 h(x)`.
* `TauCeti.fderiv_sqResidual_eq_zero_iff`: stationary points of `h` are the zeros of `f`.
* `TauCeti.exists_isDampedNewtonSeq`: damped Newton sequences exist from every starting point.
* `TauCeti.IsDampedNewtonSeq.eq_zero_of_mapClusterPt`: a cluster point at which `f` is `C¹` with
  invertible derivative is a zero of `f`.
* `TauCeti.dampedNewton_global`: global convergence on a compact level set.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §5.4.2,
  (5.4.2.2)–(5.4.2.4) and Theorem (5.4.2.5), pp. 309–310.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

section InvCond

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The reciprocal condition number `1 / (‖A‖ ‖A⁻¹‖)` of a continuous linear map, in the operator
norm. It is `0` when `A` is not invertible. For an operator on a single space it is the
reciprocal of `TauCeti.conditionNumber` (`TauCeti.invCond_eq_inv_conditionNumber`); the definition
here also covers maps between two spaces. -/
noncomputable def invCond (A : E →L[𝕜] F) : ℝ :=
  (‖A‖ * ‖A.inverse‖)⁻¹

theorem invCond_def (A : E →L[𝕜] F) : invCond A = (‖A‖ * ‖A.inverse‖)⁻¹ :=
  invCond.eq_def A

theorem invCond_nonneg (A : E →L[𝕜] F) : 0 ≤ invCond A := by
  rw [invCond_def]
  positivity

/-- For an operator on one space, `invCond` is the reciprocal of the condition number in the
normed ring of operators. -/
theorem invCond_eq_inv_conditionNumber (A : E →L[𝕜] E) : invCond A = (conditionNumber A)⁻¹ := by
  rw [invCond_def, conditionNumber_def, ContinuousLinearMap.ringInverse_eq_inverse]

/-- The reciprocal condition number of an invertible map on a nontrivial space is positive. -/
theorem invCond_pos [Nontrivial E] {A : E →L[𝕜] F} (hA : A.IsInvertible) : 0 < invCond A := by
  obtain ⟨e, rfl⟩ := hA
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h₁ : (e : E →L[𝕜] F) ≠ 0 := fun h ↦ hx (e.map_eq_zero_iff.1 (by simpa using congr($h x)))
  have h₂ : (e.symm : F →L[𝕜] E) ≠ 0 := fun h ↦ hx (by simpa using congr($h (e x)))
  rw [invCond_def, ContinuousLinearMap.inverse_equiv]
  exact inv_pos.2 (mul_pos (norm_pos_iff.2 h₁) (norm_pos_iff.2 h₂))

end InvCond

section NewtonDir

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The Newton direction is continuous at a point where `f` is continuous, the derivative is
continuous and the derivative is invertible. -/
theorem continuousAt_newtonDir [CompleteSpace E] {f : E → F} {z : E} (hf : ContinuousAt f z)
    (hc : ContinuousAt (fderiv ℝ f) z) (hinv : (fderiv ℝ f z).IsInvertible) :
    ContinuousAt (newtonDir f) z := by
  rw [funext (newtonDir_def f)]
  exact ((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hc).clm_apply hf

end NewtonDir

section SqResidual

variable {E F : Type*} [NormedAddCommGroup F]

/-- The merit function `h(x) = ‖f x‖²` of the damped Newton method. -/
noncomputable def sqResidual (f : E → F) (x : E) : ℝ :=
  ‖f x‖ ^ 2

theorem sqResidual_def (f : E → F) (x : E) : sqResidual f x = ‖f x‖ ^ 2 :=
  sqResidual.eq_def f x

theorem sqResidual_nonneg (f : E → F) (x : E) : 0 ≤ sqResidual f x := by
  rw [sqResidual_def]
  positivity

@[simp] theorem sqResidual_eq_zero_iff {f : E → F} {x : E} : sqResidual f x = 0 ↔ f x = 0 := by
  simp [sqResidual_def]

theorem sqResidual_pos_iff {f : E → F} {x : E} : 0 < sqResidual f x ↔ f x ≠ 0 := by
  rw [(sqResidual_nonneg f x).lt_iff_ne', ne_eq, sqResidual_eq_zero_iff]

end SqResidual

section Damped

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

theorem differentiableAt_sqResidual {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (sqResidual f) x :=
  hf.hasFDerivAt.norm_sq.differentiableAt

/-- The derivative of the merit function: `Dh(x) v = 2 ⟪f x, Df(x) v⟫`. -/
theorem fderiv_sqResidual {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (sqResidual f) x = 2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x) :=
  hf.hasFDerivAt.norm_sq.fderiv

/-- **Descent of the Newton direction** (Stoer–Bulirsch, (5.4.2.2)): where `Df(x)` is invertible,
`Dh(x)(-d) = -2 h(x)` for the Newton direction `d`. -/
theorem fderiv_sqResidual_neg_newtonDir {f : E → F} {x : E}
    (hinv : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ (sqResidual f) x (-newtonDir f x) = -2 * sqResidual f x := by
  rw [fderiv_sqResidual (differentiableAt_of_isInvertible_fderiv hinv)]
  simp [fderiv_apply_newtonDir hinv, sqResidual_def]

/-- **Stationary points of the merit function** (Stoer–Bulirsch, (5.4.2.3)): where `Df(x)` is
invertible, `Dh(x) = 0` exactly when `f x = 0`. -/
theorem fderiv_sqResidual_eq_zero_iff {f : E → F} {x : E} (hinv : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ (sqResidual f) x = 0 ↔ f x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := fderiv_sqResidual_neg_newtonDir hinv
    simpa [h] using this
  · rw [fderiv_sqResidual (differentiableAt_of_isInvertible_fderiv hinv), h]
    simp

/-- The decrease asked for by the damped Newton test satisfies
`γ(x) ‖d‖ ‖Dh(x)‖ ≤ 2 h(x)` (Stoer–Bulirsch, proof of Theorem (5.4.2.5)). -/
theorem invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le (f : E → F) (x : E) :
    invCond (fderiv ℝ f x) * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖ ≤
      2 * sqResidual f x := by
  by_cases hf : DifferentiableAt ℝ f x
  swap
  · simp [newtonDir_def, fderiv_zero_of_not_differentiableAt hf, sqResidual_nonneg]
  set A := fderiv ℝ f x
  have hd : ‖newtonDir f x‖ ≤ ‖A.inverse‖ * ‖f x‖ := by
    rw [newtonDir_def]
    exact A.inverse.le_opNorm (f x)
  have hDh : ‖fderiv ℝ (sqResidual f) x‖ ≤ 2 * ‖f x‖ * ‖A‖ := by
    rw [funext (sqResidual_def f)]
    exact norm_fderiv_norm_sq_le hf
  have hκ : invCond A * (‖A‖ * ‖A.inverse‖) ≤ 1 := by
    rw [invCond_def]
    rcases eq_or_ne (‖A‖ * ‖A.inverse‖) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  calc invCond A * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖
      ≤ invCond A * (‖A.inverse‖ * ‖f x‖) * (2 * ‖f x‖ * ‖A‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd (invCond_nonneg A)) hDh (norm_nonneg _)
          (mul_nonneg (invCond_nonneg A) (by positivity))
    _ = invCond A * (‖A‖ * ‖A.inverse‖) * (2 * sqResidual f x) := by
        rw [sqResidual_def]; ring
    _ ≤ 1 * (2 * sqResidual f x) := by
        gcongr
        exact mul_nonneg zero_le_two (sqResidual_nonneg f x)
    _ = 2 * sqResidual f x := one_mul _

/-- The damped Newton test (Stoer–Bulirsch, (5.4.2.4)): the step length `2⁻ʲ` is acceptable at
`x` when `h(x - 2⁻ʲ d) ≤ h(x) - 2⁻ʲ (γ / 4) ‖d‖ ‖Dh(x)‖`, where `d` is the Newton direction, `h`
the merit function and `γ = invCond (Df(x))`. -/
def IsDampedAcceptable (f : E → F) (x : E) (j : ℕ) : Prop :=
  sqResidual f (x - (1 / 2 : ℝ) ^ j • newtonDir f x) ≤
    sqResidual f x - (1 / 2 : ℝ) ^ j *
      (invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖)

theorem isDampedAcceptable_iff {f : E → F} {x : E} {j : ℕ} :
    IsDampedAcceptable f x j ↔ sqResidual f (x - (1 / 2 : ℝ) ^ j • newtonDir f x) ≤
      sqResidual f x - (1 / 2 : ℝ) ^ j *
        (invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖) :=
  Iff.rfl

/-- A damped Newton step from `x` to `y` (Stoer–Bulirsch, (5.4.2.4)): `j` is the least acceptable
exponent and `y = x - 2⁻ⁱ d` for some `i ≤ j` minimizing `h(x - 2⁻ˡ d)` over `l ≤ j`. -/
def IsDampedNewtonStep (f : E → F) (x y : E) : Prop :=
  ∃ j, IsLeast {j | IsDampedAcceptable f x j} j ∧ ∃ i ≤ j,
    y = x - (1 / 2 : ℝ) ^ i • newtonDir f x ∧
    ∀ l ≤ j, sqResidual f y ≤ sqResidual f (x - (1 / 2 : ℝ) ^ l • newtonDir f x)

theorem isDampedNewtonStep_iff {f : E → F} {x y : E} :
    IsDampedNewtonStep f x y ↔ ∃ j, IsLeast {j | IsDampedAcceptable f x j} j ∧ ∃ i ≤ j,
      y = x - (1 / 2 : ℝ) ^ i • newtonDir f x ∧
      ∀ l ≤ j, sqResidual f y ≤ sqResidual f (x - (1 / 2 : ℝ) ^ l • newtonDir f x) :=
  Iff.rfl

/-- A damped Newton sequence: every term is obtained from the previous one by a damped Newton
step. -/
def IsDampedNewtonSeq (f : E → F) (x : ℕ → E) : Prop :=
  ∀ k, IsDampedNewtonStep f (x k) (x (k + 1))

theorem isDampedNewtonSeq_iff {f : E → F} {x : ℕ → E} :
    IsDampedNewtonSeq f x ↔ ∀ k, IsDampedNewtonStep f (x k) (x (k + 1)) :=
  Iff.rfl

private theorem dampedDecrease_nonneg (f : E → F) (x : E) :
    0 ≤ invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖ := by
  have := invCond_nonneg (fderiv ℝ f x)
  positivity

/-- Every sufficiently short step length `2⁻ʲ` is acceptable; no hypothesis on `f` is needed, since
the Newton direction is `0` wherever `Df(x)` is not invertible. -/
theorem eventually_isDampedAcceptable (f : E → F) (x : E) :
    ∀ᶠ j in atTop, IsDampedAcceptable f x j := by
  by_cases hd : newtonDir f x = 0
  · exact Eventually.of_forall fun j ↦ by simp [isDampedAcceptable_iff, hd]
  have hinv : (fderiv ℝ f x).IsInvertible := by
    by_contra h
    exact hd (newtonDir_of_not_isInvertible h)
  have hpos : 0 < sqResidual f x :=
    sqResidual_pos_iff.2 fun h ↦ hd ((newtonDir_eq_zero_iff hinv).2 h)
  -- `φ(t) = h(x - t d)` has derivative `-2 h(x)` at `0`.
  have hφ : HasDerivAt (fun t : ℝ ↦ sqResidual f (x + t • -newtonDir f x))
      (-2 * sqResidual f x) 0 := by
    rw [← fderiv_sqResidual_neg_newtonDir hinv]
    refine HasFDerivAt.comp_hasDerivAt_of_eq (l := sqResidual f) 0
      (differentiableAt_sqResidual (differentiableAt_of_isInvertible_fderiv hinv)).hasFDerivAt ?_
      (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-newtonDir f x)).const_add x
  have hslope := hφ.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (by linarith : -2 * sqResidual f x < -sqResidual f x))
  filter_upwards [(tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).eventually (hslope.and self_mem_nhdsWithin)] with j ⟨hj, hjpos⟩
  rw [isDampedAcceptable_iff]
  set t : ℝ := (1 / 2) ^ j
  have ht : 0 < t := hjpos
  simp only [zero_add, zero_smul, sub_zero, smul_eq_mul, smul_neg, ← sub_eq_add_neg] at hj
  rw [inv_mul_lt_iff₀ ht] at hj
  -- The decrease asked for is at most `h(x) / 2`, while the step achieves `t h(x)`.
  have hg : invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖ ≤
      sqResidual f x := by
    linarith [invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le f x]
  nlinarith [mul_le_mul_of_nonneg_left hg ht.le]

/-- A damped Newton step exists from every point. -/
theorem exists_isDampedNewtonStep (f : E → F) (x : E) : ∃ y, IsDampedNewtonStep f x y := by
  classical
  have hne : ∃ j, IsDampedAcceptable f x j := (eventually_isDampedAcceptable f x).exists
  obtain ⟨i, hi, hmin⟩ := (Finset.range (Nat.find hne + 1)).exists_min_image
    (fun l ↦ sqResidual f (x - (1 / 2 : ℝ) ^ l • newtonDir f x)) ⟨0, by simp⟩
  refine ⟨_, Nat.find hne, ⟨Nat.find_spec hne, fun l hl ↦ Nat.find_min' hne hl⟩, i,
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), rfl, fun l hl ↦ hmin l ?_⟩
  exact Finset.mem_range.2 (Nat.lt_succ_of_le hl)

/-- Damped Newton sequences exist from every starting point. -/
theorem exists_isDampedNewtonSeq (f : E → F) (x₀ : E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsDampedNewtonSeq f x := by
  choose step hstep using exists_isDampedNewtonStep f
  exact ⟨fun k ↦ step^[k] x₀, rfl, fun k ↦ by
    simpa only [Function.iterate_succ_apply'] using hstep (step^[k] x₀)⟩

/-- A damped Newton step decreases the merit function at least by the amount promised by any
acceptable step length. -/
theorem IsDampedNewtonStep.sqResidual_le_sub {f : E → F} {x y : E} {j : ℕ}
    (hs : IsDampedNewtonStep f x y) (hj : IsDampedAcceptable f x j) :
    sqResidual f y ≤ sqResidual f x - (1 / 2 : ℝ) ^ j *
      (invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖) := by
  obtain ⟨j₀, hj₀, -, -, -, hmin⟩ := hs
  refine (hmin j₀ le_rfl).trans (hj₀.1.trans ?_)
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hj₀.2 hj)
  have := dampedDecrease_nonneg f x
  nlinarith

/-- A damped Newton step does not increase the merit function. -/
theorem IsDampedNewtonStep.sqResidual_le {f : E → F} {x y : E} (hs : IsDampedNewtonStep f x y) :
    sqResidual f y ≤ sqResidual f x := by
  have ⟨j, hj, _⟩ := hs
  refine (hs.sqResidual_le_sub hj.1).trans (sub_le_self _ ?_)
  exact mul_nonneg (by positivity) (dampedDecrease_nonneg f x)

/-- The merit function decreases along a damped Newton sequence. -/
theorem IsDampedNewtonSeq.antitone_sqResidual {f : E → F} {x : ℕ → E}
    (hx : IsDampedNewtonSeq f x) : Antitone fun k ↦ sqResidual f (x k) :=
  antitone_nat_of_succ_le fun k ↦ (hx k).sqResidual_le

/-- The merit function `h` is at most `(1 - 2t) h(x) + C t ‖d‖` at `x - t d` when the derivative of
`h` stays within `C` of `Dh(x)` on a convex set containing both points. -/
private theorem sqResidual_sub_smul_newtonDir_le {f : E → F} {s : Set E} {x : E} {t C : ℝ}
    (hs : Convex ℝ s) (hd : ∀ y ∈ s, DifferentiableAt ℝ f y)
    (hC : ∀ y ∈ s, ‖fderiv ℝ (sqResidual f) y - fderiv ℝ (sqResidual f) x‖ ≤ C)
    (hx : x ∈ s) (hxt : x - t • newtonDir f x ∈ s) (ht : 0 ≤ t)
    (hinv : (fderiv ℝ f x).IsInvertible) :
    sqResidual f (x - t • newtonDir f x) ≤
      (1 - 2 * t) * sqResidual f x + C * t * ‖newtonDir f x‖ := by
  have hmv := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ differentiableAt_sqResidual (hd y hy)) hC hx hxt
  have hdir : x - t • newtonDir f x - x = t • -newtonDir f x := by simp [sub_eq_neg_add]
  rw [hdir, map_smul, fderiv_sqResidual_neg_newtonDir hinv, norm_smul, norm_neg,
    Real.norm_of_nonneg ht, smul_eq_mul] at hmv
  have := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hmv)
  nlinarith

/-- The derivative of the merit function is continuous at a point near which `f` is
differentiable and at which its derivative is continuous. -/
private theorem continuousAt_fderiv_sqResidual {f : E → F} {z : E}
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) z) :
    ContinuousAt (fderiv ℝ (sqResidual f)) z := by
  have hfc : ContinuousAt f z := hd.self_of_nhds.continuousAt
  have h : ContinuousAt (fun y ↦ 2 • (innerSL ℝ (f y)).comp (fderiv ℝ f y)) z :=
    (((innerSL ℝ).continuous.continuousAt.comp hfc).clm_comp hc).const_smul 2
  exact h.congr (hd.mono fun y hy ↦ (fderiv_sqResidual hy).symm)

/-- Near a point `z` that is not a zero of `f`, where `f` is differentiable nearby with derivative
continuous and invertible at `z`, the decrease asked for by the damped Newton test is bounded
below by a positive constant. -/
private theorem exists_eventually_lt_dampedDecrease [CompleteSpace E] {f : E → F} {z : E}
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) z)
    (hinv : (fderiv ℝ f z).IsInvertible) (hfz : f z ≠ 0) :
    ∃ c > 0, ∀ᶠ y in 𝓝 z,
      c < invCond (fderiv ℝ f y) / 4 * ‖newtonDir f y‖ * ‖fderiv ℝ (sqResidual f) y‖ := by
  have hdz : newtonDir f z ≠ 0 := fun h ↦ hfz ((newtonDir_eq_zero_iff hinv).1 h)
  have : Nontrivial E := nontrivial_of_ne _ _ hdz
  have hγ : ContinuousAt (fun y ↦ invCond (fderiv ℝ f y)) z := by
    simp only [invCond_def]
    refine (hc.norm.mul ((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hc).norm).inv₀ ?_
    intro h
    simp only [Pi.mul_apply, Function.comp_apply] at h
    exact (invCond_pos hinv).ne' (by rw [invCond_def, h, inv_zero])
  have hg := ((hγ.div_const 4).mul (continuousAt_newtonDir hd.self_of_nhds.continuousAt hc
    hinv).norm).mul (continuousAt_fderiv_sqResidual hd hc).norm
  have hgz : 0 < invCond (fderiv ℝ f z) / 4 * ‖newtonDir f z‖ * ‖fderiv ℝ (sqResidual f) z‖ := by
    have := invCond_pos hinv
    have := norm_pos_iff.2 ((fderiv_sqResidual_eq_zero_iff hinv).not.2 hfz)
    have := norm_pos_iff.2 hdz
    positivity
  exact ⟨_, half_pos hgz, hg.eventually (lt_mem_nhds (half_lt_self hgz))⟩

/-- Near a point `z` that is not a zero of `f`, where `f` is differentiable nearby with derivative
continuous and invertible at `z`, a single step length is acceptable at every point. -/
private theorem exists_eventually_isDampedAcceptable [CompleteSpace E] {f : E → F} {z : E}
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) z)
    (hinv : (fderiv ℝ f z).IsInvertible) (hfz : f z ≠ 0) :
    ∃ j : ℕ, ∀ᶠ y in 𝓝 z, IsDampedAcceptable f y j := by
  have hdc := continuousAt_newtonDir hd.self_of_nhds.continuousAt hc hinv
  have hhc := (differentiableAt_sqResidual hd.self_of_nhds).continuousAt
  -- Constants: `‖d‖ < D` and `h z / 2 < h` near `z`, and `Dh` varies by less than `ε` on a ball.
  set D := ‖newtonDir f z‖ + 1
  have hDpos : 0 < D := by positivity
  have hh0 : 0 < sqResidual f z := sqResidual_pos_iff.2 hfz
  set ε := sqResidual f z / (4 * D) with hε
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 (hd.and ((hc.eventually
    hinv.eventually_nhds).and ((continuousAt_fderiv_sqResidual hd hc).eventually
      (ball_mem_nhds _ (by positivity : 0 < ε)))))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / (2 * D))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨j, ?_⟩
  filter_upwards [ball_mem_nhds z (half_pos hr), hdc.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hhc.eventually (lt_mem_nhds (half_lt_self hh0))] with y hyz hdy hhy
  set t : ℝ := (1 / 2) ^ j
  have ht : 0 ≤ t := by positivity
  -- Both `y` and `y - t d` lie in the ball, on which `Dh` stays within `2 ε` of `Dh(y)`.
  have hyr : y ∈ ball z r := ball_subset_ball (half_le_self hr.le) hyz
  have hyt : y - t • newtonDir f y ∈ ball z r := by
    have : t * ‖newtonDir f y‖ ≤ r / 2 := calc
      _ ≤ r / (2 * D) * D := mul_le_mul hj.le hdy.le (norm_nonneg _) (by positivity)
      _ = r / 2 := by field_simp
    rw [mem_ball, dist_eq_norm] at hyz ⊢
    calc ‖y - t • newtonDir f y - z‖ ≤ ‖y - z‖ + ‖t • newtonDir f y‖ := by
          rw [sub_right_comm]; exact norm_sub_le _ _
      _ < r := by rw [norm_smul, Real.norm_of_nonneg ht]; linarith
  have hC (w) (hw : w ∈ ball z r) :
      ‖fderiv ℝ (sqResidual f) w - fderiv ℝ (sqResidual f) y‖ ≤ 2 * ε := by
    have h₁ := (hball w hw).2.2
    have h₂ := (hball y hyr).2.2
    rw [dist_eq_norm] at h₁ h₂
    rw [← sub_sub_sub_cancel_right _ _ (fderiv ℝ (sqResidual f) z)]
    linarith [norm_sub_le (fderiv ℝ (sqResidual f) w - fderiv ℝ (sqResidual f) z)
      (fderiv ℝ (sqResidual f) y - fderiv ℝ (sqResidual f) z)]
  have hest := sqResidual_sub_smul_newtonDir_le (convex_ball z r) (fun w hw ↦ (hball w hw).1) hC
    hyr hyt ht (hball y hyr).2.1
  -- Combine: `h(y - t d) ≤ (1 - 2t) h(y) + t h(z) / 2 ≤ (1 - t) h(y) ≤ h(y) - t g(y)`.
  have hεD : 2 * ε * t * D = t * (sqResidual f z / 2) := by
    rw [hε]; field_simp; ring
  have hdD : 2 * ε * t * ‖newtonDir f y‖ ≤ 2 * ε * t * D := by gcongr
  have hg : invCond (fderiv ℝ f y) / 4 * ‖newtonDir f y‖ * ‖fderiv ℝ (sqResidual f) y‖ ≤
      sqResidual f y := by
    linarith [invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le f y,
      sqResidual_nonneg f y]
  rw [isDampedAcceptable_iff]
  linarith [mul_le_mul_of_nonneg_left hg ht, mul_le_mul_of_nonneg_left hhy.le ht]

/-- **Cluster points of damped Newton sequences are zeros** (Stoer–Bulirsch, Theorem (5.4.2.5)):
if `f` is differentiable near a cluster point `z` of a damped Newton sequence, with derivative
continuous and invertible at `z`, then `f z = 0`. -/
theorem IsDampedNewtonSeq.eq_zero_of_mapClusterPt [CompleteSpace E] {f : E → F} {x : ℕ → E}
    {z : E} (hx : IsDampedNewtonSeq f x) (hz : MapClusterPt z atTop x)
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) z)
    (hinv : (fderiv ℝ f z).IsInvertible) : f z = 0 := by
  by_contra hfz
  obtain ⟨j, hj⟩ := exists_eventually_isDampedAcceptable hd hc hinv hfz
  obtain ⟨c, hc0, hlow⟩ := exists_eventually_lt_dampedDecrease hd hc hinv hfz
  -- The merit values decrease and are bounded below, so their consecutive differences tend to `0`.
  have hlim := tendsto_atTop_ciInf hx.antitone_sqResidual
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sqResidual_nonneg f (x k)⟩
  have hdiff : Tendsto (fun k ↦ sqResidual f (x k) - sqResidual f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hsmall := hdiff.eventually (gt_mem_nhds (by positivity : 0 < (1 / 2 : ℝ) ^ j * c))
  -- But near `z` every step decreases the merit by at least `2⁻ʲ c`, and `x` visits there often.
  obtain ⟨k, hk, hk'⟩ := ((hz.frequently (hj.and hlow)).and_eventually hsmall).exists
  have hstep := (hx k).sqResidual_le_sub hk.1
  have := mul_lt_mul_of_pos_left hk.2 (by positivity : (0 : ℝ) < (1 / 2) ^ j)
  linarith

/-- **Global convergence of the damped Newton method** (Stoer–Bulirsch, Theorem (5.4.2.5)). If the
level set `K = {x | h x ≤ h x₀}` is compact, `f` is `C¹` on an open set containing `K` and `Df` is
invertible on `K`, then a damped Newton sequence from `x₀` exists, and every such sequence stays
in `K`, has a cluster point in `K`, and all its cluster points are zeros of `f`. -/
theorem dampedNewton_global [CompleteSpace E] {f : E → F} {x₀ : E} {U : Set E}
    (hK : IsCompact {x | sqResidual f x ≤ sqResidual f x₀}) (hU : IsOpen U)
    (hKU : {x | sqResidual f x ≤ sqResidual f x₀} ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hinv : ∀ x, sqResidual f x ≤ sqResidual f x₀ → (fderiv ℝ f x).IsInvertible) :
    (∃ x : ℕ → E, x 0 = x₀ ∧ IsDampedNewtonSeq f x) ∧
    ∀ x : ℕ → E, x 0 = x₀ → IsDampedNewtonSeq f x →
      (∀ k, sqResidual f (x k) ≤ sqResidual f x₀) ∧
      (∃ z, sqResidual f z ≤ sqResidual f x₀ ∧ MapClusterPt z atTop x) ∧
      ∀ z, MapClusterPt z atTop x → f z = 0 := by
  refine ⟨exists_isDampedNewtonSeq f x₀, fun x hx0 hx ↦ ?_⟩
  have hxK : ∀ k, sqResidual f (x k) ≤ sqResidual f x₀ := fun k ↦
    hx0 ▸ hx.antitone_sqResidual (Nat.zero_le k)
  refine ⟨hxK, hK.exists_mapClusterPt (tendsto_principal.2 (.of_forall hxK)), fun z hz ↦ ?_⟩
  have hzK : sqResidual f z ≤ sqResidual f x₀ :=
    hK.isClosed.mem_of_mapClusterPt hz (.of_forall hxK)
  have hzU : U ∈ 𝓝 z := hU.mem_nhds (hKU hzK)
  refine hx.eq_zero_of_mapClusterPt hz ?_
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hzU) (hinv z hzK)
  filter_upwards [hzU] with y hy
  exact (hf.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)

end Damped

end TauCeti
