/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.LyapunovStability.AsymptoticStability

/-!
# Scalar fields separating the notions of stability

Three autonomous fields on `ℝ` show that the stability notions of
`TauCeti.Analysis.ODE.LyapunovStability.Basic` are distinct, and that the existence of forward
solutions built into each of them matters.

* `x′ = x ^ 2`: from a point `a > 0` there is no forward solution, since `1 / x (t) + t` is
  constant along a solution, so `x` would have to blow up at time `1 / a`
  (`TauCeti.LyapunovStabilityExample.forwardSolutions_sq_eq_empty`). Hence the origin is not
  Lyapunov stable (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_sq`), although every
  forward solution starting near it stays near it.
* `x′ = -x ^ 3`: with `V x = x ^ 2`, whose derivative `-2 x ^ 4` along the field is negative away
  from `0`, Lyapunov's asymptotic stability theorem makes the origin asymptotically stable
  (`TauCeti.LyapunovStabilityExample.isAsymptoticallyStable_neg_cube`), although the derivative of
  the field vanishes there. It is not exponentially stable: the solution `a / √(1 + 2 a ^ 2 t)`
  decays only like `t ^ (-1 / 2)`
  (`TauCeti.LyapunovStabilityExample.not_isExponentiallyStable_neg_cube`).
* `x′ = -x + x ^ 2`: with `V x = x ^ 2`, whose derivative `-2 x ^ 2 (1 - x)` along the field is
  negative on the punctured interval `(-1, 1)`, the origin is asymptotically stable
  (`TauCeti.LyapunovStabilityExample.isAsymptoticallyStable_neg_add_sq`). It is not globally
  asymptotically stable, because `1` is a second equilibrium
  (`TauCeti.LyapunovStabilityExample.not_isGloballyAsymptoticallyStable_neg_add_sq`).

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.5 and Theorem 6.14.
-/

public section

open Filter Metric Set Topology

namespace TauCeti.LyapunovStabilityExample

/-! ### The field `x ^ 2` -/

/-- For the scalar field `x′ = x ^ 2` there is no forward solution from a point `a > 0`: the
solution `a / (1 - a t)` from `a` blows up at time `1 / a`. -/
theorem forwardSolutions_sq_eq_empty {a : ℝ} (ha : 0 < a) :
    forwardSolutions (fun x : ℝ ↦ x ^ 2) a = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun γ hγ ↦ ?_
  obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.1 hγ
  have hcont : ContinuousOn γ (Ici 0) := fun t ht ↦ (hγ t ht).continuousWithinAt
  -- The solution does not decrease, so it stays at least `a`.
  have hmono : MonotoneOn γ (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    hcont (fun t ht ↦ (hγ t (interior_subset ht)).mono interior_subset)
    fun t _ ↦ sq_nonneg (γ t)
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < γ t := fun t ht ↦
    ha.trans_le (h₀ ▸ hmono self_mem_Ici ht ht)
  -- Hence `1 / γ t + t` has derivative zero, and is constant on `[0, 1 / a]`.
  have hconst := constant_of_has_deriv_right_zero (f := fun t ↦ (γ t)⁻¹ + t) (a := 0)
    (b := a⁻¹) (fun t ht ↦ ((hcont t ht.1).inv₀ (hpos t ht.1).ne').add continuousWithinAt_id
      |>.mono Icc_subset_Ici_self) fun t ht ↦ by
    have hd := ((hγ t ht.1).inv (hpos t ht.1).ne').add (hasDerivWithinAt_id t _)
    rw [neg_div_self (pow_pos (hpos t ht.1) 2).ne', neg_add_cancel] at hd
    exact hd.mono (Ici_subset_Ici.2 ht.1)
  have h := hconst a⁻¹ (right_mem_Icc.2 (inv_nonneg.2 ha.le))
  simp only [h₀, add_zero, add_eq_right, inv_eq_zero] at h
  exact (hpos a⁻¹ (inv_nonneg.2 ha.le)).ne' h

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

/-- The origin is an asymptotically stable equilibrium of the scalar field `x′ = -x ^ 3`, although
the derivative of the field vanishes there: `V x = x ^ 2` is positive away from `0` and its
derivative `-2 x ^ 4` along the field is negative there. -/
theorem isAsymptoticallyStable_neg_cube : IsAsymptoticallyStable (fun x : ℝ ↦ -x ^ 3) 0 :=
  isAsymptoticallyStable_of_lyapunov (V := fun x : ℝ ↦ x ^ 2) (r := 1) (by fun_prop) one_pos
    (by fun_prop) (by simp) (fun x _ hx ↦ by positivity)
    fun x _ hx ↦ by
      rw [fderiv_sq_apply]
      nlinarith [Even.pow_pos (n := 4) (by decide) hx]

/-- The solution `a / √(1 + 2 a ^ 2 t)` of `x′ = -x ^ 3` starting at `a`. -/
private theorem div_sqrt_mem_forwardSolutions_neg_cube (a : ℝ) :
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

/-- The origin is not an exponentially stable equilibrium of the scalar field `x′ = -x ^ 3`: the
solution `a / √(1 + 2 a ^ 2 t)` from `a > 0` decays only like `t ^ (-1 / 2)`. -/
theorem not_isExponentiallyStable_neg_cube : ¬ IsExponentiallyStable (fun x : ℝ ↦ -x ^ 3) 0 := by
  intro hes
  obtain ⟨δ, hδ, C, α, hα, h⟩ := isExponentiallyStable_iff.1 hes
  set a := δ / 2
  have ha : 0 < a := half_pos hδ
  have hb := (h a (by rw [Real.dist_0_eq_abs, abs_of_pos ha]; exact half_lt_self hδ)).2 _
    (div_sqrt_mem_forwardSolutions_neg_cube a)
  -- The bound `C * exp (-(α * t)) * √(1 + 2 a ^ 2 t)` tends to zero, but it is at least `1`.
  have hlim : Tendsto (fun t ↦ C * Real.exp (-(α * t)) * √(1 + 2 * a ^ 2 * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have hmul : Tendsto (fun t ↦ t * Real.exp (-(α * t))) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα
    have hbd : Tendsto (fun t ↦ |C| * (Real.exp (-(α * t)) + a ^ 2 * (t * Real.exp (-(α * t)))))
        atTop (𝓝 0) := by
      simpa using (hexp.add (hmul.const_mul (a ^ 2))).const_mul |C|
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_) hbd
    have hsqrt : √(1 + 2 * a ^ 2 * t) ≤ 1 + a ^ 2 * t :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a ^ 2 * t)]⟩
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    gcongr
    nlinarith [Real.exp_pos (-(α * t))]
  obtain ⟨t, ht₀, ht⟩ :=
    ((eventually_ge_atTop 0).and (hlim.eventually (gt_mem_nhds one_pos))).exists
  have hbt := hb t ht₀
  have hs : 0 < √(1 + 2 * a ^ 2 * t) := Real.sqrt_pos.2 (by positivity)
  rw [Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_pos ha, abs_of_pos (div_pos ha hs),
    div_le_iff₀ hs] at hbt
  nlinarith

/-! ### The field `-x + x ^ 2` -/

/-- The origin is an asymptotically stable equilibrium of the scalar field `x′ = -x + x ^ 2`:
`V x = x ^ 2` is positive away from `0` and its derivative `-2 x ^ 2 (1 - x)` along the field is
negative at the other points of the interval `(-1, 1)`. -/
theorem isAsymptoticallyStable_neg_add_sq : IsAsymptoticallyStable (fun x : ℝ ↦ -x + x ^ 2) 0 :=
  isAsymptoticallyStable_of_lyapunov (V := fun x : ℝ ↦ x ^ 2) (r := 1) (by fun_prop) one_pos
    (by fun_prop) (by simp) (fun x _ hx ↦ by positivity)
    fun x hx hx₀ ↦ by
      rw [fderiv_sq_apply]
      have hx1 : x < 1 := (abs_lt.1 (by simpa using hx)).2
      nlinarith [pow_pos (abs_pos.2 hx₀) 2, sq_abs x]

/-- The origin is not a globally asymptotically stable equilibrium of the scalar field
`x′ = -x + x ^ 2`: the constant solution at the second equilibrium `1` does not tend to `0`. -/
theorem not_isGloballyAsymptoticallyStable_neg_add_sq :
    ¬ IsGloballyAsymptoticallyStable (fun x : ℝ ↦ -x + x ^ 2) 0 := fun h ↦ by
  have hγ : (fun _ ↦ (1 : ℝ)) ∈ forwardSolutions (fun x : ℝ ↦ -x + x ^ 2) 1 :=
    mem_forwardSolutions_iff.2 ⟨rfl, fun t _ ↦ by simpa using hasDerivWithinAt_const t (Ici 0) 1⟩
  exact one_ne_zero (tendsto_const_nhds_iff.1 (h.tendsto hγ))

end TauCeti.LyapunovStabilityExample
