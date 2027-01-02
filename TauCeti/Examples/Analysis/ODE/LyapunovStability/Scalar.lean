/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Logistic
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.ODE.Gronwall.Power
import TauCeti.Analysis.ODE.LyapunovStability.AsymptoticStability
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod

/-!
# Scalar fields separating asymptotic stability from its stronger forms

Three autonomous fields on `ℝ` show that asymptotic stability does not imply exponential stability,
that even exponential stability does not imply global asymptotic stability, and that the existence
of forward solutions built into Lyapunov stability matters.

* `x′ = x ^ 2`: from a point `a > 0` there is no forward solution, since by comparison with the
  Riccati solution `a / (1 - a t)` a solution would have to blow up by time `1 / a`
  (`TauCeti.LyapunovStabilityExample.forwardSolutions_sq_eq_empty`). Hence the origin is not
  Lyapunov stable (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_sq`), although every
  forward solution starting near it stays near it: from `a ≤ 0` the unique forward solution is
  `t ↦ a / (1 - a t)`, which stays in `[a, 0]`
  (`TauCeti.LyapunovStabilityExample.mem_Icc_of_mem_forwardSolutions_sq`). Every forward solution
  from every point even tends to `0`
  (`TauCeti.LyapunovStabilityExample.tendsto_of_mem_forwardSolutions_sq`), so a definition of
  stability that only constrained the solutions that exist would call `0` asymptotically stable.
* `x′ = -x ^ 3`: with `V x = x ^ 2`, whose derivative `-2 x ^ 4` along the field is negative away
  from `0`, Lyapunov's global asymptotic stability theorem makes the origin globally asymptotically
  stable (`TauCeti.LyapunovStabilityExample.isGloballyAsymptoticallyStable_neg_cube`), although the
  derivative of the field vanishes there. The solution from `a` is `a / √(1 + 2 a ^ 2 t)`, and its
  product with `√t` tends to `1 / √2` for `a > 0`
  (`TauCeti.LyapunovStabilityExample.tendsto_sqrt_mul_of_mem_forwardSolutions_neg_cube`), so the
  origin is not exponentially stable
  (`TauCeti.LyapunovStabilityExample.not_isExponentiallyStable_neg_cube`).
* `x′ = -x + x ^ 2`: with `V x = x ^ 2`, whose derivative `-2 x ^ 2 (1 - x)` along the field is at
  most `-V x` on the interval `(-1 / 2, 1 / 2)`, the origin is exponentially stable
  (`TauCeti.LyapunovStabilityExample.isExponentiallyStable_neg_add_sq`). It is not globally
  asymptotically stable, because `1` is a second equilibrium
  (`TauCeti.LyapunovStabilityExample.not_isGloballyAsymptoticallyStable_neg_add_sq`). That
  equilibrium bounds the basin of attraction: every forward solution from a point `a < 1` tends to
  `0` (`TauCeti.LyapunovStabilityExample.tendsto_of_mem_forwardSolutions_neg_add_sq`), and there is
  no forward solution from a point `a > 1`
  (`TauCeti.LyapunovStabilityExample.forwardSolutions_neg_add_sq_eq_empty`).

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.5 and Theorem 6.14.
-/

public section

open Filter Metric Set Topology

namespace TauCeti.LyapunovStabilityExample

/-! ### Blow-up for the fields `-c x + x ^ 2` -/

/-- For `0 ≤ c` and the scalar field `x′ = -c x + x ^ 2` there is no forward solution from a point
`a > c`, the larger of the two equilibria `0` and `c`: a solution would blow up in finite time. -/
theorem forwardSolutions_neg_mul_add_sq_eq_empty {c a : ℝ} (hc : 0 ≤ c) (ha : c < a) :
    forwardSolutions (fun x : ℝ ↦ -c * x + x ^ 2) a = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun γ hγ ↦ ?_
  obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.1 hγ
  have ha' : 0 < a - c := sub_pos.2 ha
  -- `w t = exp (-c t) * (γ t - c)` has derivative `exp (c t) * w t ^ 2`, so the Riccati comparison
  -- bounds the lifespan of a solution from `a` by `1 / (a - c)`.
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun t ↦ Real.exp (-c * t) * (γ t - c))
      (Real.exp (-c * s) * (γ s - c) ^ 2) (Ici 0) s :=
    ((hasDerivAt_const_mul (-c)).exp.hasDerivWithinAt.mul ((hγ s hs).sub_const c)).congr_deriv
      (by ring)
  have h := mul_sub_lt_of_sq_le_mul_hasDerivAt (inv_nonneg.2 ha'.le) one_pos
    (fun t ht ↦ (hw t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hw s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) fun s hs ↦ by
      rw [one_mul, mul_pow]
      gcongr
      exact pow_le_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hc hs.1.le])) two_ne_zero
  simp [h₀, ha'.ne'] at h

/-! ### The field `x ^ 2` -/

/-- Where `1 - a t ≠ 0`, the curve `t ↦ a / (1 - a t)` solves `x′ = x ^ 2`. -/
private theorem hasDerivAt_div_one_sub_mul {a t : ℝ} (ht : 1 - a * t ≠ 0) :
    HasDerivAt (fun s ↦ a / (1 - a * s)) ((a / (1 - a * t)) ^ 2) t := by
  convert hasDerivAt_mul_add_div_mul_add (k := 0) (l := a) (m := -a) (n := 1) (z := t)
    (by rwa [neg_mul, neg_add_eq_sub]) using 1
  · ext s
    ring
  · rw [div_pow]
    ring

/-- For `a ≤ 0`, the curve `t ↦ a / (1 - a t)` is a forward solution of `x′ = x ^ 2` from `a`. -/
theorem div_one_sub_mul_mem_forwardSolutions_sq {a : ℝ} (ha : a ≤ 0) :
    (fun t ↦ a / (1 - a * t)) ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a := by
  refine mem_forwardSolutions_iff.mpr ⟨by simp, fun t ht ↦ ?_⟩
  have : 0 < 1 - a * t := by nlinarith [mem_Ici.mp ht]
  exact (hasDerivAt_div_one_sub_mul this.ne').hasDerivWithinAt

/-- For `a ≤ 0`, every forward solution of `x′ = x ^ 2` from `a` is `t ↦ a / (1 - a t)` at
nonnegative times. -/
theorem eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ} (ha : a ≤ 0)
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) :
    EqOn γ (fun t ↦ a / (1 - a * t)) (Ici 0) :=
  eqOn_of_mem_forwardSolutions_of_contDiffAt hγ (div_one_sub_mul_mem_forwardSolutions_sq ha)
    fun _ _ ↦ contDiffAt_id.pow 2

/-- For `a ≤ 0`, every forward solution of `x′ = x ^ 2` from `a` stays in `[a, 0]`. -/
theorem mem_Icc_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ} (ha : a ≤ 0)
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ Icc a 0 := by
  rw [eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq ha hγ (mem_Ici.mpr ht)]
  have hd : 1 ≤ 1 - a * t := by nlinarith
  refine ⟨(le_div_iff₀ (by linarith)).mpr (by nlinarith), div_nonpos_of_nonpos_of_nonneg ha
    (by linarith)⟩

/-- For the scalar field `x′ = x ^ 2` there is no forward solution from a point `a > 0`: the
solution `a / (1 - a t)` from `a` blows up at time `1 / a`. -/
theorem forwardSolutions_sq_eq_empty {a : ℝ} (ha : 0 < a) :
    forwardSolutions (fun x : ℝ ↦ x ^ 2) a = ∅ := by
  simpa using forwardSolutions_neg_mul_add_sq_eq_empty le_rfl ha

/-- Every forward solution of `x′ = x ^ 2`, from any initial point, tends to `0`: from `a ≤ 0`
it is `t ↦ a / (1 - a t)`, and from `a > 0` there is none. -/
theorem tendsto_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ}
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) : Tendsto γ atTop (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · refine Tendsto.congr' (f₁ := fun t ↦ a / (1 - a * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq ha hγ (mem_Ici.mpr ht)).symm
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 ?_)
      simpa [neg_mul] using tendsto_id.const_mul_atTop (neg_pos.mpr ha)
  · rw [forwardSolutions_sq_eq_empty ha] at hγ
    exact hγ.elim

/-- The origin is not a Lyapunov stable equilibrium of the scalar field `x′ = x ^ 2`: from the
points `a > 0`, arbitrarily close to it, there is no forward solution. -/
theorem not_isLyapunovStable_sq : ¬ IsLyapunovStable (fun x : ℝ ↦ x ^ 2) 0 :=
  not_isLyapunovStable_iff.2 ⟨1, one_pos, fun δ hδ ↦ ⟨δ / 2, by
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ,
    .inl (forwardSolutions_sq_eq_empty (half_pos hδ))⟩⟩

/-! ### The field `-x ^ 3` -/

/-- The derivative of `V x = x ^ 2` along a vector `v` at `x` is `v * (2 * x)`. -/
private theorem fderiv_sq_apply (x v : ℝ) : fderiv ℝ (fun y : ℝ ↦ y ^ 2) x v = v * (2 * x) := by
  simp [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]

/-- The origin is a globally asymptotically stable equilibrium of the scalar field `x′ = -x ^ 3`,
although the derivative of the field vanishes there. -/
theorem isGloballyAsymptoticallyStable_neg_cube :
    IsGloballyAsymptoticallyStable (fun x : ℝ ↦ -x ^ 3) 0 := by
  refine isGloballyAsymptoticallyStable_of_lyapunov_of_neg (V := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    (by fun_prop) ?_ fun x hx ↦ ?_
  · exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).congr fun x ↦ by
      simp
  · rw [fderiv_sq_apply]
    nlinarith [Even.pow_pos (n := 4) (by decide) hx]

/-- The curve `t ↦ a / √(1 + 2 a ^ 2 t)` is a forward solution of `x′ = -x ^ 3` from `a`. -/
theorem div_sqrt_mem_forwardSolutions_neg_cube (a : ℝ) :
    (fun t ↦ a / √(1 + 2 * a ^ 2 * t)) ∈ forwardSolutions (fun x : ℝ ↦ -x ^ 3) a := by
  refine mem_forwardSolutions_iff.2 ⟨by simp, fun t (ht : 0 ≤ t) ↦ ?_⟩
  have hu : 0 < 1 + 2 * a ^ 2 * t := by positivity
  have hs : 0 < √(1 + 2 * a ^ 2 * t) := Real.sqrt_pos.2 hu
  have hd := (hasDerivAt_const t a).div
    ((((hasDerivAt_id t).const_mul (2 * a ^ 2)).const_add 1).sqrt hu.ne') hs.ne'
  refine (hd.congr_deriv ?_).hasDerivWithinAt
  simp only [id]
  field_simp
  ring

/-- Every forward solution of `x′ = -x ^ 3` from `a` is `t ↦ a / √(1 + 2 a ^ 2 t)` at nonnegative
times. -/
theorem eqOn_div_sqrt_of_mem_forwardSolutions_neg_cube {a : ℝ} {γ : ℝ → ℝ}
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ -x ^ 3) a) :
    EqOn γ (fun t ↦ a / √(1 + 2 * a ^ 2 * t)) (Ici 0) :=
  eqOn_of_mem_forwardSolutions_of_contDiffAt hγ (div_sqrt_mem_forwardSolutions_neg_cube a)
    fun _ _ ↦ by fun_prop

/-- Every forward solution of `x′ = -x ^ 3` from a point `a ≠ 0` decays exactly like
`t ^ (-1 / 2)`: its product with `√t` tends to `1 / √2` if `a > 0` and to `-1 / √2` if `a < 0`. For
`a = 0` the solution and the limit are `0`. -/
theorem tendsto_sqrt_mul_of_mem_forwardSolutions_neg_cube {a : ℝ} {γ : ℝ → ℝ}
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ -x ^ 3) a) :
    Tendsto (fun t ↦ √t * γ t) atTop (𝓝 (SignType.sign a / √2)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
    simp [eqOn_div_sqrt_of_mem_forwardSolutions_neg_cube hγ ht]
  -- For `t > 0` the product is `a / √(t⁻¹ + 2 a ^ 2)`.
  have hlim : Tendsto (fun t : ℝ ↦ a / √(t⁻¹ + 2 * a ^ 2)) atTop (𝓝 (a / √(0 + 2 * a ^ 2))) :=
    tendsto_const_nhds.div (tendsto_inv_atTop_zero.add_const _).sqrt (by positivity)
  have hval : a / √(0 + 2 * a ^ 2) = SignType.sign a / √2 := by
    rw [zero_add, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs, mul_comm, ← div_div]
    congr 1
    rw [div_eq_iff (abs_ne_zero.2 ha), sign_mul_abs]
  refine hval ▸ hlim.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
  have h : 1 + 2 * a ^ 2 * t = t * (t⁻¹ + 2 * a ^ 2) := by field_simp
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  simp only [eqOn_div_sqrt_of_mem_forwardSolutions_neg_cube hγ ht.le, h, Real.sqrt_mul ht.le]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hs]

/-- The origin is not an exponentially stable equilibrium of the scalar field `x′ = -x ^ 3`: the
solutions from points `a > 0` decay only like `t ^ (-1 / 2)`. -/
theorem not_isExponentiallyStable_neg_cube : ¬ IsExponentiallyStable (fun x : ℝ ↦ -x ^ 3) 0 := by
  intro hes
  obtain ⟨δ, hδ, C, α, hα, h⟩ := isExponentiallyStable_iff.1 hes
  have ha : 0 < δ / 2 := half_pos hδ
  obtain ⟨⟨γ, hγ⟩, hb⟩ := h (δ / 2) (by
    rw [Real.dist_0_eq_abs, abs_of_pos ha]; exact half_lt_self hδ)
  -- An exponential bound would make `√t * γ t` tend to `0` and not to `1 / √2`.
  have hexp : Tendsto (fun t ↦ C * dist (δ / 2) 0 * (√t * Real.exp (-α * t))) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) α hα).const_mul (C * dist (δ / 2) 0)
  have hzero : Tendsto (fun t ↦ √t * γ t) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht ↦ by
      have := mul_le_mul_of_nonneg_left (hb γ hγ t ht) (Real.sqrt_nonneg t)
      rw [Real.dist_0_eq_abs (γ t)] at this
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.norm_eq_abs, neg_mul]
      linarith) hexp
  simpa [ha] using tendsto_nhds_unique (tendsto_sqrt_mul_of_mem_forwardSolutions_neg_cube hγ) hzero

/-! ### The field `-x + x ^ 2` -/

/-- The field `-x + x ^ 2` is the logistic field of rate `-1` and capacity `1`. -/
private theorem logisticField_neg_one_one : logisticField (-1) 1 = fun x ↦ -x + x ^ 2 := by
  ext x
  rw [logisticField_def]
  ring

/-- For `a ≤ 1`, the logistic solution `t ↦ a / (a + (1 - a) exp t)` is a forward solution of
`x′ = -x + x ^ 2` from `a`. -/
theorem logisticSolution_mem_forwardSolutions_neg_add_sq {a : ℝ} (ha : a ≤ 1) :
    logisticSolution (-1) 1 a ∈ forwardSolutions (fun x : ℝ ↦ -x + x ^ 2) a :=
  mem_forwardSolutions_iff.2 ⟨logisticSolution_apply_zero _ one_ne_zero a,
    logisticField_neg_one_one ▸ isIntegralCurveOn_logisticSolution_of_denom_ne_zero
      fun _ ht ↦ (logisticSolution_denom_pos_of_nonpos neg_one_lt_zero.le one_pos ha ht).ne'⟩

/-- For the scalar field `x′ = -x + x ^ 2` there is no forward solution from a point `a > 1`. -/
theorem forwardSolutions_neg_add_sq_eq_empty {a : ℝ} (ha : 1 < a) :
    forwardSolutions (fun x : ℝ ↦ -x + x ^ 2) a = ∅ := by
  simpa using forwardSolutions_neg_mul_add_sq_eq_empty zero_le_one ha

/-- Every forward solution of `x′ = -x + x ^ 2` from a point `a ≠ 1` tends to `0`: from `a < 1` it
is `t ↦ a / (a + (1 - a) exp t)`, and from `a > 1` there is none. -/
theorem tendsto_of_mem_forwardSolutions_neg_add_sq {a : ℝ} {γ : ℝ → ℝ} (ha : a ≠ 1)
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ -x + x ^ 2) a) : Tendsto γ atTop (𝓝 0) := by
  rcases ha.lt_or_gt with h | h
  · obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.1 hγ
    rw [← logisticField_neg_one_one] at hγ
    exact tendsto_atTop_zero_of_isIntegralCurveOn_logisticField neg_one_lt_zero hγ
      (by rwa [h₀, div_one])
  · rw [forwardSolutions_neg_add_sq_eq_empty h] at hγ
    exact hγ.elim

/-- The origin is an exponentially stable equilibrium of the scalar field `x′ = -x + x ^ 2`. -/
theorem isExponentiallyStable_neg_add_sq :
    IsExponentiallyStable (fun x : ℝ ↦ -x + x ^ 2) 0 :=
  isExponentiallyStable_of_lyapunov (V := fun x : ℝ ↦ x ^ 2) (r := 1 / 2) (a := 1) (b := 1)
    (κ := 1) (by fun_prop) one_half_pos (by fun_prop) one_pos one_pos (by simp) (by simp)
    fun x hx ↦ by
      rw [fderiv_sq_apply]
      have hx' : x < 1 / 2 := (abs_lt.1 (by simpa using hx)).2
      nlinarith [sq_nonneg x]

/-- The origin is an asymptotically stable equilibrium of the scalar field `x′ = -x + x ^ 2`. -/
theorem isAsymptoticallyStable_neg_add_sq : IsAsymptoticallyStable (fun x : ℝ ↦ -x + x ^ 2) 0 :=
  isExponentiallyStable_neg_add_sq.isAsymptoticallyStable

/-- The origin is not a globally asymptotically stable equilibrium of the scalar field
`x′ = -x + x ^ 2`: the constant solution at the second equilibrium `1` does not tend to `0`. -/
theorem not_isGloballyAsymptoticallyStable_neg_add_sq :
    ¬ IsGloballyAsymptoticallyStable (fun x : ℝ ↦ -x + x ^ 2) 0 := fun h ↦ by
  have hγ : (fun _ ↦ (1 : ℝ)) ∈ forwardSolutions (fun x : ℝ ↦ -x + x ^ 2) 1 :=
    mem_forwardSolutions_of_isIntegralCurve (isIntegralCurve_const fun _ ↦ by norm_num) rfl
  exact one_ne_zero (tendsto_const_nhds_iff.1 (h.tendsto hγ))

end TauCeti.LyapunovStabilityExample
