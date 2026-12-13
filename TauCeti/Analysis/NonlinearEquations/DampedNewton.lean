/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Analysis.Calculus.Newton
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The damped Newton method

For `f : E → F`, with `E` a real Banach space and `F` a real inner product space, the Newton
direction is `d = Df(x)⁻¹ f(x)` (`TauCeti.newtonDir`, `0` where `Df(x)` is not invertible), the
merit function is `h(x) = ‖f x‖²` (`TauCeti.sqResidual`), and `γ(A) = 1 / (‖A‖ ‖A⁻¹‖)` is the
reciprocal condition number (`TauCeti.invCond`). The step length `2⁻ʲ` is acceptable
(`TauCeti.IsDampedAcceptable`) when `h(x - 2⁻ʲ d) ≤ h(x) - 2⁻ʲ (γ / 4) ‖d‖ ‖Dh(x)‖` with
`γ = γ(Df(x))`. A damped Newton sequence (`TauCeti.IsDampedNewtonSeq`) takes at step `k` the
least acceptable `j` and moves to `x_k - 2⁻ⁱ d_k` for an `i ≤ j` minimizing `h(x_k - 2⁻ˡ d_k)`
over `l ≤ j`.

The Newton direction is a descent direction: `Dh(x)(-d) = -2 h(x)`. Since
`γ ‖d‖ ‖Dh(x)‖ ≤ 2 h(x)`, the acceptance test passes for all short steps, so the least acceptable
`j` exists at every point and damped Newton sequences exist. Near a point `z` with `Df(z)`
invertible and `f z ≠ 0`, one fixed step length is acceptable, and it decreases `h` by at least a
fixed amount. The decreases of `h` along a damped Newton sequence tend to `0`, so every cluster
point with invertible derivative is a zero of `f`. With a compact level set this gives global
convergence (`TauCeti.dampedNewton_global`).

## Main results

* `TauCeti.fderiv_sqResidual_neg_newtonDir`: `Dh(x)(-d) = -2 h(x)`.
* `TauCeti.fderiv_sqResidual_eq_zero_iff`: `Dh(x) = 0` iff `f x = 0` where `Df(x)` is
  invertible.
* `TauCeti.exists_isDampedNewtonSeq`: a damped Newton sequence exists from every point.
* `TauCeti.IsDampedNewtonSeq.eq_zero_of_mapClusterPt`: cluster points with invertible
  derivative, near which `f` is `C¹`, are zeros of `f`.
* `TauCeti.dampedNewton_global`: global convergence under a compact level set.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §5.4.2, (5.4.2.2)–(5.4.2.4) and Theorem (5.4.2.5), pp. 309–310.
* The cluster point argument follows B. Braams, `lean-NASC`,
  https://github.com/bjbraams/lean-NASC, file `NASC/NonlinearEquations/Newton.lean`
  (`eq_zero_of_mapClusterPt_dampedNewton`), there for an Armijo test on Euclidean space.
-/

public section

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace TauCeti

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The Newton direction `d = Df(x)⁻¹ f(x)`; it is `0` where `Df(x)` is not invertible. -/
@[expose] def newtonDir (f : E → F) (x : E) : E :=
  (fderiv ℝ f x).inverse (f x)

/-- The merit function `h(x) = ‖f x‖²`. -/
@[expose] def sqResidual (f : E → F) (x : E) : ℝ :=
  ‖f x‖ ^ 2

/-- The reciprocal condition number `1 / (‖A‖ ‖A⁻¹‖)` in the operator norm; it is `0` where `A`
is not invertible. -/
@[expose] def invCond (A : E →L[ℝ] F) : ℝ :=
  (‖A‖ * ‖A.inverse‖)⁻¹

/-- The acceptance test of the damped Newton method for the step length `2⁻ʲ`:
`h(x - 2⁻ʲ d) ≤ h(x) - 2⁻ʲ (γ / 4) ‖d‖ ‖Dh(x)‖` with `γ = invCond (Df(x))`. -/
def IsDampedAcceptable (f : E → F) (x : E) (j : ℕ) : Prop :=
  sqResidual f (x - (1 / 2 : ℝ) ^ j • newtonDir f x) ≤
    sqResidual f x - (1 / 2 : ℝ) ^ j * (invCond (fderiv ℝ f x) / 4) * ‖newtonDir f x‖ *
      ‖fderiv ℝ (sqResidual f) x‖

/-- A damped Newton sequence: at every step `j` is the least acceptable exponent, and
`x_{k+1} = x_k - 2⁻ⁱ d_k` for an `i ≤ j` minimizing `h(x_k - 2⁻ˡ d_k)` over `l ≤ j`. -/
def IsDampedNewtonSeq (f : E → F) (x : ℕ → E) : Prop :=
  ∀ k, ∃ j, IsLeast {j | IsDampedAcceptable f (x k) j} j ∧ ∃ i ≤ j,
    x (k + 1) = x k - (1 / 2 : ℝ) ^ i • newtonDir f (x k) ∧
    ∀ l ≤ j, sqResidual f (x (k + 1)) ≤ sqResidual f (x k - (1 / 2 : ℝ) ^ l • newtonDir f (x k))

/-- The undamped Newton step is the step along the Newton direction. -/
theorem newtonMap_eq_sub_newtonDir (f : E → F) (x : E) : newtonMap f x = x - newtonDir f x :=
  newtonMap_def f x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The merit function is nonnegative. -/
theorem sqResidual_nonneg (f : E → F) (x : E) : 0 ≤ sqResidual f x := sq_nonneg _

/-- The reciprocal condition number is nonnegative. -/
theorem invCond_nonneg (A : E →L[ℝ] F) : 0 ≤ invCond A := by
  unfold invCond
  positivity

/-- Each step of a damped Newton sequence passes the acceptance test with the least acceptable
exponent. -/
theorem IsDampedNewtonSeq.exists_sqResidual_succ_le {f : E → F} {x : ℕ → E}
    (hx : IsDampedNewtonSeq f x) (k : ℕ) :
    ∃ j, IsLeast {j | IsDampedAcceptable f (x k) j} j ∧
      sqResidual f (x (k + 1)) ≤ sqResidual f (x k) - (1 / 2 : ℝ) ^ j *
        (invCond (fderiv ℝ f (x k)) / 4) * ‖newtonDir f (x k)‖ *
          ‖fderiv ℝ (sqResidual f) (x k)‖ := by
  obtain ⟨j, hj, -, -, -, hmin⟩ := hx k
  exact ⟨j, hj, (hmin j le_rfl).trans hj.1⟩

/-- The merit function decreases along a damped Newton sequence. -/
theorem IsDampedNewtonSeq.antitone {f : E → F} {x : ℕ → E} (hx : IsDampedNewtonSeq f x) :
    Antitone fun k ↦ sqResidual f (x k) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨j, -, h⟩ := hx.exists_sqResidual_succ_le k
    have := invCond_nonneg (fderiv ℝ f (x k))
    exact h.trans (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg this (by norm_num))) (norm_nonneg _)) (norm_nonneg _)))

end Defs

section Inner

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {f : E → F} {x : E}

/-- The derivative of the merit function: `Dh(x) = 2 ⟪f x, Df(x) ·⟫`. -/
theorem hasFDerivAt_sqResidual {f' : E →L[ℝ] F} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (sqResidual f) (2 • (innerSL ℝ (f x)).comp f') x :=
  hf.norm_sq

/-- The derivative of the merit function, applied to a vector. -/
theorem fderiv_sqResidual_apply (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (sqResidual f) x v = 2 * ⟪f x, fderiv ℝ f x v⟫ := by
  rw [(hasFDerivAt_sqResidual hf.hasFDerivAt).fderiv]
  simp

/-- **Descent.** The Newton direction is a descent direction of the merit function:
`Dh(x)(-d) = -2 h(x)` (Stoer–Bulirsch, (5.4.2.2)). -/
theorem fderiv_sqResidual_neg_newtonDir (hf : DifferentiableAt ℝ f x)
    (hinv : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ (sqResidual f) x (-newtonDir f x) = -2 * sqResidual f x := by
  rw [fderiv_sqResidual_apply hf, map_neg, newtonDir, hinv.self_apply_inverse, inner_neg_right,
    real_inner_self_eq_norm_sq, sqResidual]
  ring

/-- **Stationary points are zeros.** Where `Df(x)` is invertible, `Dh(x) = 0` iff `f x = 0`
(Stoer–Bulirsch, (5.4.2.3)). -/
theorem fderiv_sqResidual_eq_zero_iff (hf : DifferentiableAt ℝ f x)
    (hinv : (fderiv ℝ f x).IsInvertible) :
    fderiv ℝ (sqResidual f) x = 0 ↔ f x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := fderiv_sqResidual_neg_newtonDir hf hinv
    rw [h] at this
    simpa [sqResidual] using this
  · ext v
    simp [fderiv_sqResidual_apply hf, h]

/-- The constant of the acceptance test is at most `2 h(x)`: `γ ‖d‖ ‖Dh(x)‖ ≤ 2 h(x)`. -/
theorem invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le :
    invCond (fderiv ℝ f x) * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖ ≤
      2 * sqResidual f x := by
  set A := fderiv ℝ f x
  rcases eq_or_ne (‖A‖ * ‖A.inverse‖) 0 with h | h
  · simp [invCond, A, h, sqResidual_nonneg]
  have hf : DifferentiableAt ℝ f x := by
    by_contra hf
    exact h (by simp [A, fderiv_zero_of_not_differentiableAt hf])
  have hd : ‖newtonDir f x‖ ≤ ‖A.inverse‖ * ‖f x‖ := A.inverse.le_opNorm _
  have hDh : ‖fderiv ℝ (sqResidual f) x‖ ≤ 2 * ‖f x‖ * ‖A‖ := by
    rw [(hasFDerivAt_sqResidual hf.hasFDerivAt).fderiv, ← ofNat_smul_eq_nsmul ℝ 2, norm_smul,
      mul_assoc]
    refine mul_le_mul (by simp) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (norm_nonneg _) zero_le_two
    rw [innerSL_apply_norm]
  calc invCond A * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖
      ≤ invCond A * (‖A.inverse‖ * ‖f x‖) * (2 * ‖f x‖ * ‖A‖) := by
        have := invCond_nonneg A
        gcongr
    _ = 2 * sqResidual f x := by
        rw [invCond, sqResidual]
        field_simp
        exact mul_div_cancel_left₀ _ h

private theorem tendsto_half_pow :
    Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun j ↦ Set.mem_Ioi.2 (by positivity)⟩

/-- Along the Newton direction, at a point with invertible derivative, every rate `c < 2 h(x)`
of decrease of `h` is achieved by all short enough steps. -/
theorem eventually_sqResidual_sub_smul_newtonDir_lt (hf : DifferentiableAt ℝ f x)
    (hinv : (fderiv ℝ f x).IsInvertible) {c : ℝ} (hc : c < 2 * sqResidual f x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sqResidual f (x - t • newtonDir f x) < sqResidual f x - t * c := by
  set d := newtonDir f x
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • d) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub x
  have hφ : HasDerivAt (fun t : ℝ ↦ sqResidual f (x - t • d)) (-2 * sqResidual f x) 0 := by
    rw [← fderiv_sqResidual_neg_newtonDir hf hinv, (hasFDerivAt_sqResidual hf.hasFDerivAt).fderiv]
    exact (hasFDerivAt_sqResidual hf.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hφ).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [hlim.eventually_lt_const (show -2 * sqResidual f x < -c by linarith),
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht0, zero_smul, sub_zero] at ht
  linarith

/-- Every point has an acceptable step length; it is `1` where the Newton direction vanishes. -/
theorem exists_isDampedAcceptable (f : E → F) (x : E) : ∃ j, IsDampedAcceptable f x j := by
  by_cases hd : newtonDir f x = 0
  · exact ⟨0, by simp [IsDampedAcceptable, hd]⟩
  have hinv : (fderiv ℝ f x).IsInvertible := by
    by_contra h
    exact hd (by simp [newtonDir, h])
  have hf : DifferentiableAt ℝ f x := by
    by_contra h
    exact hd (by simp [newtonDir, fderiv_zero_of_not_differentiableAt h])
  have hfx : f x ≠ 0 := fun h ↦ hd (by simp [newtonDir, h])
  have hh : 0 < sqResidual f x := by
    unfold sqResidual
    positivity
  have hc := invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le (f := f) (x := x)
  obtain ⟨j, hj⟩ := (tendsto_half_pow.eventually (eventually_sqResidual_sub_smul_newtonDir_lt hf
    hinv (c := invCond (fderiv ℝ f x) / 4 * ‖newtonDir f x‖ * ‖fderiv ℝ (sqResidual f) x‖)
    (by linarith))).exists
  exact ⟨j, (hj.trans_eq (by ring)).le⟩

/-- A damped Newton sequence exists from every starting point. -/
theorem exists_isDampedNewtonSeq (f : E → F) (x₀ : E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsDampedNewtonSeq f x := by
  classical
  have hstep : ∀ y : E, ∃ y', ∃ j, IsLeast {j | IsDampedAcceptable f y j} j ∧ ∃ i ≤ j,
      y' = y - (1 / 2 : ℝ) ^ i • newtonDir f y ∧
      ∀ l ≤ j, sqResidual f y' ≤ sqResidual f (y - (1 / 2 : ℝ) ^ l • newtonDir f y) := by
    intro y
    obtain ⟨i, hi, hmin⟩ :=
      (Finset.range (Nat.find (exists_isDampedAcceptable f y) + 1)).exists_min_image
        (fun l ↦ sqResidual f (y - (1 / 2 : ℝ) ^ l • newtonDir f y)) ⟨0, by simp⟩
    exact ⟨_, _, ⟨Nat.find_spec _, fun l hl ↦ Nat.find_min' _ hl⟩, i,
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), rfl,
      fun l hl ↦ hmin l (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩
  choose next hnext using hstep
  refine ⟨fun k ↦ next^[k] x₀, rfl, fun k ↦ ?_⟩
  simpa only [Function.iterate_succ_apply'] using hnext (next^[k] x₀)

/-- Let `f` be `C¹` on an open set `U` and `z ∈ U` with `Df(z)` invertible and `f z ≠ 0`. Then one
step length `2⁻ʲ⁰` is acceptable at every point near `z`, and the constant of the acceptance test
is bounded below by a positive `δ` near `z`. -/
theorem exists_eventually_isDampedAcceptable [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {z : E} (hzU : z ∈ U) (hz : (fderiv ℝ f z).IsInvertible)
    (hz0 : f z ≠ 0) :
    ∃ j₀ : ℕ, ∃ δ > 0, ∀ᶠ y in 𝓝 z, IsDampedAcceptable f y j₀ ∧
      δ ≤ invCond (fderiv ℝ f y) / 4 * ‖newtonDir f y‖ * ‖fderiv ℝ (sqResidual f) y‖ := by
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hzU
  have hfz : DifferentiableAt ℝ f z := (hf.differentiableOn one_ne_zero z hzU).differentiableAt hUz
  have hDf : ContinuousAt (fderiv ℝ f) z :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUz
  have hinvc : ContinuousAt (fun y ↦ (fderiv ℝ f y).inverse) z :=
    (hz.contDiffAt_map_inverse (n := 0)).continuousAt.comp hDf
  have hd : ContinuousAt (newtonDir f) z := hinvc.clm_apply hfz.continuousAt
  have hDh : ContinuousAt (fderiv ℝ (sqResidual f)) z :=
    ((hf.norm_sq ℝ).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUz
  -- The constant `φ` of the acceptance test is continuous and positive at `z`.
  set φ : E → ℝ := fun y ↦
    invCond (fderiv ℝ f y) / 4 * ‖newtonDir f y‖ * ‖fderiv ℝ (sqResidual f) y‖ with hφdef
  have hdz : newtonDir f z ≠ 0 := fun h ↦ hz0 (by
    simpa [newtonDir, hz.self_apply_inverse] using congrArg (fderiv ℝ f z) h)
  have hDhz : fderiv ℝ (sqResidual f) z ≠ 0 := fun h ↦
    hz0 ((fderiv_sqResidual_eq_zero_iff hfz hz).1 h)
  have hcz : 0 < ‖fderiv ℝ f z‖ * ‖(fderiv ℝ f z).inverse‖ := by
    refine mul_pos (norm_pos_iff.2 fun h ↦ hdz ?_) (norm_pos_iff.2 fun h ↦ hdz ?_) <;>
      simp [newtonDir, h]
  have hφc : ContinuousAt φ z :=
    ((((hDf.norm.mul hinvc.norm).inv₀ hcz.ne').div_const 4).mul hd.norm).mul hDh.norm
  have hφz : 0 < φ z :=
    mul_pos (mul_pos (div_pos (inv_pos.2 hcz) four_pos) (norm_pos_iff.2 hdz)) (norm_pos_iff.2 hDhz)
  have hh : 0 < sqResidual f z := pow_pos (norm_pos_iff.2 hz0) 2
  have hφh : φ z < 2 * sqResidual f z := by
    have := invCond_mul_norm_newtonDir_mul_norm_fderiv_sqResidual_le (f := f) (x := z)
    simp only [hφdef]
    nlinarith
  -- A fixed step `t = 2⁻ʲ⁰` passes the test strictly at `z`, with `z - t d(z) ∈ U`.
  have hU' : ∀ᶠ j in atTop, z - (1 / 2 : ℝ) ^ j • newtonDir f z ∈ U :=
    (((by fun_prop : Continuous fun t : ℝ ↦ z - t • newtonDir f z).tendsto 0).comp
      (tendsto_half_pow.mono_right nhdsWithin_le_nhds)).eventually (by simpa using hUz)
  obtain ⟨j₀, hj₀, hj₀U⟩ := ((tendsto_half_pow.eventually
    (eventually_sqResidual_sub_smul_newtonDir_lt hfz hz hφh)).and hU').exists
  -- The strict test at `z` persists near `z`.
  have hw : ContinuousAt (sqResidual f) (z - (1 / 2 : ℝ) ^ j₀ • newtonDir f z) :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hj₀U)).norm.pow 2
  have hh₁ : ContinuousAt (fun y ↦ sqResidual f (y - (1 / 2 : ℝ) ^ j₀ • newtonDir f y)) z :=
    hw.comp_of_eq (continuousAt_id.sub (hd.const_smul _)) rfl
  have hh₂ : ContinuousAt (sqResidual f) z := hfz.continuousAt.norm.pow 2
  have hnear := hh₁.eventually_lt (hh₂.sub (continuousAt_const.mul hφc)) hj₀
  refine ⟨j₀, φ z / 2, by positivity, ?_⟩
  filter_upwards [hnear, hφc.eventually (lt_mem_nhds (half_lt_self hφz))] with y hy hφy
  exact ⟨(hy.trans_eq (by simp only [hφdef, Pi.sub_apply, Pi.mul_apply]; ring)).le, hφy.le⟩

/-- **Cluster points are zeros.** Let `f` be `C¹` on an open set `U`, and let `z ∈ U` be a cluster
point of a damped Newton sequence with `Df(z)` invertible. Then `f z = 0`: otherwise one fixed
step length is acceptable near `z` and decreases `h` by a fixed amount there, while the decreases
of `h` along the sequence tend to `0`. -/
theorem IsDampedNewtonSeq.eq_zero_of_mapClusterPt [CompleteSpace E] {x : ℕ → E}
    (hx : IsDampedNewtonSeq f x) {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {z : E}
    (hzU : z ∈ U) (hz : (fderiv ℝ f z).IsInvertible) (hcl : MapClusterPt z atTop x) :
    f z = 0 := by
  by_contra hz0
  obtain ⟨j₀, δ, hδ, hnear⟩ := exists_eventually_isDampedAcceptable hU hf hzU hz hz0
  have hlim := tendsto_atTop_ciInf hx.antitone
    ⟨0, by rintro - ⟨k, rfl⟩; exact sqResidual_nonneg f (x k)⟩
  have hdrop := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hdrop
  obtain ⟨k, ⟨hacc, hφk⟩, hs⟩ := ((hcl.frequently hnear).and_eventually
    (hdrop.eventually_lt_const (show 0 < (1 / 2 : ℝ) ^ j₀ * δ by positivity))).exists
  obtain ⟨j, hj, hdec⟩ := hx.exists_sqResidual_succ_le k
  have ht : (1 / 2 : ℝ) ^ j₀ ≤ (1 / 2) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hj.2 hacc)
  have hmul := mul_le_mul ht hφk hδ.le (by positivity)
  simp only [Function.comp_apply] at hs
  nlinarith

/-- **Global convergence of the damped Newton method.** If the level set
`K = {x | h x ≤ h x₀}` is compact, `f` is `C¹` on an open set containing `K` and `Df` is
invertible on `K`, then a damped Newton sequence from `x₀` exists, and every such sequence stays
in `K`, has a cluster point, and all its cluster points are zeros of `f`. -/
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
    hx0 ▸ hx.antitone (Nat.zero_le k)
  refine ⟨hxK, hK.exists_mapClusterPt (tendsto_principal.2 (Eventually.of_forall hxK)),
    fun z hz ↦ ?_⟩
  have hzK : sqResidual f z ≤ sqResidual f x₀ :=
    hK.isClosed.mem_of_mapClusterPt hz (Eventually.of_forall hxK)
  exact hx.eq_zero_of_mapClusterPt hU hf (hKU hzK) (hinv z hzK) hz

end Inner

end TauCeti
