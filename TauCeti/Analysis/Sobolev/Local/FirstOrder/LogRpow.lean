/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Powers of the logarithm in the critical Sobolev class

Let `E` be a real inner product space of finite dimension `d ≥ 2` with an additive Haar measure,
and let `c > 0`. On the ball `ball 0 c` consider the powers of the logarithm

`u_α(x) = (log (c / ‖x‖)) ^ α`,

which for `α > 0` are unbounded at the origin. This file decides exactly when `u_α` lies in the
critical local Sobolev class `W^{1,d}`, the class at the borderline `p = d` of the Sobolev
embedding: for every open `Ω ⊆ ball 0 c` containing the origin,

`u_α ∈ W^{1,d}_loc(Ω) ↔ (α - 1) d < -1`

(`TauCeti.memW1pLoc_log_div_norm_rpow_iff`). Off the origin `u_α` is smooth, and its gradient has
size `|α| (log (c / ‖x‖)) ^ (α - 1) / ‖x‖` (`TauCeti.norm_fderiv_log_div_norm_rpow`). In polar
coordinates `‖∇u_α‖ᵈ` has the radial profile `|α|ᵈ (r (log (c / r)) ^ ((1 - α) d))⁻¹`, which is
integrable near `0` exactly when `(1 - α) d > 1`
(`TauCeti.integrableOn_inv_mul_log_const_div_rpow_iff`).

* When `(α - 1) d < -1`, the classical derivative is the weak derivative across the origin
  (`TauCeti.hasWeakFDerivOn_log_div_norm_rpow`): there `‖u_α(x)‖ ≤ C ‖x‖ ^ (-1/2)`, so `u_α` is
  small in mean and the origin is removable. Hence `u_α ∈ W^{1,d}_loc(ball 0 c)`
  (`TauCeti.memW1pLoc_log_div_norm_rpow`).
* When `(α - 1) d ≥ -1` and `α ≠ 0`, any weak derivative agrees with the classical one off the
  origin, so `u_α` is in `W^{1,d}_loc` of no open set containing the origin
  (`TauCeti.not_memW1pLoc_log_div_norm_rpow`).

Since `u_α ^ 2 = u_(2α)`, every `α` with `(α - 1) d < -1 ≤ (2α - 1) d`, such as `α = 1/4` in the
plane, gives a function in `W^{1,d}_loc` whose square is not
(`TauCeti.memW1pLoc_and_not_memW1pLoc_sq_log_div_norm_rpow`). So the critical class `W^{1,d}`
is not closed under multiplication, in contrast with the supercritical classes `W^{1,p}`, `p > d`,
which consist of continuous functions. In the plane, `W^{1,2} = H¹` and this is the failure of the
algebra property of the Sobolev spaces `H^s` at the endpoint `s = 1` of the range `s > d / 2`.

## References

* L. C. Evans, *Partial Differential Equations*, second edition, §5.6.3 (the borderline case
  `p = n` of the Sobolev embedding and its unbounded examples).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, second edition, Theorem 4.39 (the algebra
  property for `kp > n`).
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c α : ℝ}

/-- The power `(log (c / ‖x‖)) ^ α` of the logarithm is smooth on the punctured ball `ball 0 c`,
where `log (c / ‖x‖)` is positive. -/
theorem contDiffOn_log_div_norm_rpow :
    ContDiffOn ℝ ∞ (fun x : E ↦ Real.log (c / ‖x‖) ^ α) (ball (0 : E) c \ {0}) := by
  rintro x ⟨hx, hx0⟩
  rw [mem_ball_zero_iff] at hx
  have h0 := norm_pos_iff.2 hx0
  have hd : ContDiffAt ℝ ∞ (fun y : E ↦ c / ‖y‖) x :=
    contDiffAt_const.div (contDiffAt_norm ℝ hx0) h0.ne'
  exact ((hd.log (div_pos (h0.trans hx) h0).ne').rpow_const_of_ne
    (Real.log_div_pos h0 hx).ne').contDiffWithinAt

/-- On the punctured ball `ball 0 c`, the power `(log (c / ‖x‖)) ^ α` has derivative
`-‖x‖⁻¹ α (log (c / ‖x‖)) ^ (α - 1)` times the derivative of the norm. -/
theorem hasFDerivAt_log_div_norm_rpow {x : E} (hx : x ∈ ball (0 : E) c) (hx0 : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ Real.log (c / ‖y‖) ^ α)
      ((-‖x‖⁻¹ * α * Real.log (c / ‖x‖) ^ (α - 1)) • fderiv ℝ (fun y : E ↦ ‖y‖) x) x := by
  rw [mem_ball_zero_iff] at hx
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hn : HasFDerivAt (fun y : E ↦ ‖y‖) (fderiv ℝ (fun y : E ↦ ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  exact ((Real.hasDerivAt_log_const_div (h0.trans hx).ne' h0.ne').rpow_const
    (.inl (Real.log_div_pos h0 hx).ne')).comp_hasFDerivAt x hn

/-- On the punctured ball `ball 0 c`, the classical derivative of `(log (c / ‖x‖)) ^ α` has norm
`|α| (log (c / ‖x‖)) ^ (α - 1) ‖x‖⁻¹`. -/
theorem norm_fderiv_log_div_norm_rpow {x : E} (hx : x ∈ ball (0 : E) c) (hx0 : x ≠ 0) :
    ‖fderiv ℝ (fun y : E ↦ Real.log (c / ‖y‖) ^ α) x‖ =
      |α| * Real.log (c / ‖x‖) ^ (α - 1) * ‖x‖⁻¹ := by
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hn : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x :=
    (contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero
  have hL := Real.log_div_pos (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx)
  rw [(hasFDerivAt_log_div_norm_rpow hx hx0).fderiv, norm_smul, norm_fderiv_norm hn, mul_one,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_inv, abs_norm,
    abs_of_pos (Real.rpow_pos_of_pos hL _)]
  ring

omit [InnerProductSpace ℝ E] in
/-- For `α ≤ 1`, on a ball `ball 0 R` with `R < c`, the power `(log (c / ‖x‖)) ^ α` is at most
a constant times `‖x‖ ^ (-1/2)`: it is at most `(log (c / R)) ^ α + 1 + log (c / ‖x‖)`, and
`log (c / ‖x‖) ≤ 2 (c / ‖x‖) ^ (1/2)`. -/
private theorem log_div_norm_rpow_le {R : ℝ} (hR0 : 0 < R) (hR : R < c) (hα : α ≤ 1) {x : E}
    (hx : ‖x‖ < R) (hx0 : x ≠ 0) :
    Real.log (c / ‖x‖) ^ α ≤ ((Real.log (c / R) ^ α + 1) * R ^ (1 / 2 : ℝ) +
      2 * c ^ (1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have ht : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hc : 0 < c := hR0.trans hR
  have hL₀ : 0 < Real.log (c / R) := Real.log_div_pos hR0 hR
  have hLL : Real.log (c / R) ≤ Real.log (c / ‖x‖) :=
    Real.log_le_log (div_pos hc hR0) (div_le_div_of_nonneg_left hc.le ht hx.le)
  have hL : 0 < Real.log (c / ‖x‖) := hL₀.trans_le hLL
  -- The power is at most `(log (c / R)) ^ α + 1 + log (c / ‖x‖)`.
  have h₁ : Real.log (c / ‖x‖) ^ α ≤ Real.log (c / R) ^ α + 1 + Real.log (c / ‖x‖) := by
    have h₀ := Real.rpow_nonneg hL₀.le α
    rcases le_or_gt α 0 with hα0 | hα0
    · linarith [Real.rpow_le_rpow_of_nonpos hL₀ hLL hα0]
    rcases le_or_gt (Real.log (c / ‖x‖)) 1 with hL1 | hL1
    · linarith [Real.rpow_le_one hL.le hL1 hα0.le]
    · have := Real.rpow_le_rpow_of_exponent_le hL1.le hα
      rw [Real.rpow_one] at this
      linarith
  -- `log (c / ‖x‖) ≤ 2 c ^ (1/2) ‖x‖ ^ (-1/2)`.
  have h₂ : Real.log (c / ‖x‖) ≤ 2 * c ^ (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    calc Real.log (c / ‖x‖) ≤ (c / ‖x‖) ^ (1 / 2 : ℝ) / (1 / 2) :=
          Real.log_le_rpow_div (div_pos hc ht).le (by norm_num)
      _ = 2 * c ^ (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hc.le ht.le, Real.rpow_neg ht.le]
          ring
  -- `1 ≤ R ^ (1/2) ‖x‖ ^ (-1/2)`.
  have h₃ : 1 ≤ R ^ (1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht _)]
    exact Real.rpow_le_rpow ht.le hx.le (by norm_num)
  have h₄ := le_mul_of_one_le_right (by positivity : 0 ≤ Real.log (c / R) ^ α + 1) h₃
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- For `α ≤ 1`, the power `(log (c / ‖x‖)) ^ α` lies in `Lᵈ` of every ball `ball 0 R`,
`R < c`, in dimension `d ≥ 1`. -/
private theorem memLp_log_div_norm_rpow [Nontrivial E] (hα : α ≤ 1) {R : ℝ} (hR : R < c) :
    MemLp (fun x : E ↦ Real.log (c / ‖x‖) ^ α) (finrank ℝ E) (μ.restrict (ball (0 : E) R)) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 hR0, Measure.restrict_empty]
    exact memLp_measure_zero
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  refine isBounded_ball.memLp_of_ae_norm_le_mul_norm_sub_rpow (ENNReal.natCast_ne_top _)
    (s := -(1 / 2)) (C := (Real.log (c / R) ^ α + 1) * R ^ (1 / 2 : ℝ) + 2 * c ^ (1 / 2 : ℝ))
    (by rw [ENNReal.toReal_natCast]; linarith) 0
    (by fun_prop : Measurable fun x : E ↦ Real.log (c / ‖x‖) ^ α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx0
  have hx' := mem_ball_zero_iff.1 hx
  rw [zero_sub, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg
    (Real.log_div_pos (norm_pos_iff.2 hx0) (hx'.trans hR)).le _)]
  exact log_div_norm_rpow_le hR0 hR hα hx' hx0

/-- The radial profile of `‖∇ (log (c / ‖x‖)) ^ α‖ᵈ` in dimension `d = m + 1`, with
`L = log (c / r)`:
`r ^ m (|α| L ^ (α - 1) r⁻¹) ^ (m + 1) = |α| ^ (m + 1) (r L ^ ((1 - α) (m + 1)))⁻¹`. -/
private theorem radial_profile_eq {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (m : ℕ) :
    r ^ m * (|α| * L ^ (α - 1) * r⁻¹) ^ (m + 1) =
      |α| ^ (m + 1) * (r * L ^ ((1 - α) * ((m + 1 : ℕ) : ℝ)))⁻¹ := by
  have e : (1 - α) * ((m + 1 : ℕ) : ℝ) = -((α - 1) * ((m + 1 : ℕ) : ℝ)) := by ring
  rw [e, Real.rpow_neg hL.le, Real.rpow_mul_natCast hL.le, mul_pow, mul_pow]
  have : 0 < L ^ (α - 1) := Real.rpow_pos_of_pos hL _
  have := hr.ne'
  simp only [inv_pow]
  field_simp
  ring

/-- When `(α - 1) d < -1`, the classical derivative of `(log (c / ‖x‖)) ^ α` lies in `Lᵈ` of every
ball `ball 0 R`, `R < c`. -/
private theorem memLp_fderiv_log_div_norm_rpow [Nontrivial E]
    (hα : (α - 1) * finrank ℝ E < -1) {R : ℝ} (hR : R < c) :
    MemLp (fderiv ℝ fun x : E ↦ Real.log (c / ‖x‖) ^ α) (finrank ℝ E)
      (μ.restrict (ball (0 : E) R)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by
    have := finrank_pos (R := ℝ) (M := E)
    omega⟩
  have hmeas := (measurable_fderiv ℝ fun x : E ↦ Real.log (c / ‖x‖) ^ α).aestronglyMeasurable
    (μ := μ.restrict (ball (0 : E) R))
  rw [← integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.2 (by omega)) (by simp),
    ENNReal.toReal_natCast, hm]
  simp_rw [Real.rpow_natCast]
  -- The radial profile is `|α| ^ d (r (log (c / r)) ^ ((1 - α) d))⁻¹`.
  have hrad : IntegrableOn
      (fun x : E ↦ (|α| * Real.log (c / ‖x‖) ^ (α - 1) * ‖x‖⁻¹) ^ (m + 1)) (ball (0 : E) R) μ := by
    refine (integrableOn_fun_norm_addHaar μ
      (f := fun r ↦ (|α| * Real.log (c / r) ^ (α - 1) * r⁻¹) ^ (m + 1))).2 ?_
    refine IntegrableOn.congr_fun ((integrableOn_inv_mul_log_const_div_rpow hR
      (p := (1 - α) * ((m + 1 : ℕ) : ℝ)) (by rw [← hm]; linarith)).const_mul (|α| ^ (m + 1)))
      (fun r hr ↦ ?_) measurableSet_Ioo
    simp only [hm, Nat.add_sub_cancel, smul_eq_mul]
    exact (radial_profile_eq hr.1 (Real.log_div_pos hr.1 (hr.2.trans hR)) m).symm
  refine hrad.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx0
  rw [norm_fderiv_log_div_norm_rpow (ball_subset_ball hR.le hx) hx0]

/-- **The classical derivative of `(log (c / ‖x‖)) ^ α` is its weak derivative across the
origin.** In dimension `d ≥ 2`, for `c > 0` and `(α - 1) d < -1`, on the ball `ball 0 c` the
power `(log (c / ‖x‖)) ^ α` has its classical derivative as weak derivative. -/
theorem hasWeakFDerivOn_log_div_norm_rpow (hd : 2 ≤ finrank ℝ E) (hc : 0 < c)
    (hα : (α - 1) * finrank ℝ E < -1) :
    HasWeakFDerivOn μ ⟨ball (0 : E) c, isOpen_ball⟩ (fun x : E ↦ Real.log (c / ‖x‖) ^ α)
      (fderiv ℝ fun x : E ↦ Real.log (c / ‖x‖) ^ α) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hα1 : α ≤ 1 := by nlinarith
  -- Off the origin the power is smooth, so its classical derivative is its weak derivative there.
  have hpunct := ((contDiffOn_log_div_norm_rpow (E := E) (c := c) (α := α)).of_le
    (by simp)).hasWeakFDerivOn_fderiv (μ := μ)
    (Ω := ⟨ball (0 : E) c \ {0}, isOpen_ball.sdiff isClosed_singleton⟩)
  have hlc : IsLocallyClosed (ball (0 : E) c) := isOpen_ball.isLocallyClosed
  have h1d : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  refine hpunct.of_diff_singleton subset_rfl
    ((memLpLoc_ball_iff.2 fun _ hR ↦ memLp_log_div_norm_rpow hα1 hR).locallyIntegrableOn h1d hlc)
    ((memLpLoc_ball_iff.2 fun _ hR ↦ memLp_fderiv_log_div_norm_rpow hα hR).locallyIntegrableOn
      h1d hlc) ?_
  -- The origin is removable: near it the power is at most a multiple of `‖x‖ ^ (-1/2)`.
  refine tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_rpow (s := -(1 / 2))
    (C := (Real.log (c / (c / 2)) ^ α + 1) * (c / 2) ^ (1 / 2 : ℝ) + 2 * c ^ (1 / 2 : ℝ))
    (by linarith) (half_pos hc) ?_
  filter_upwards [μ.ae_ne 0] with x hx0 hx
  have hx' := mem_ball_zero_iff.1 hx
  rw [zero_sub, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_div_pos
    (norm_pos_iff.2 hx0) (hx'.trans (half_lt_self hc))).le _)]
  exact log_div_norm_rpow_le (half_pos hc) (half_lt_self hc) hα1 hx' hx0

/-- **Powers of the logarithm in `W^{1,d}`.** In dimension `d ≥ 2`, for `c > 0` and
`(α - 1) d < -1`, the power `(log (c / ‖x‖)) ^ α` lies in the local Sobolev class `W^{1,d}` of the
ball `ball 0 c`. For `0 < α < 1 - 1/d` it is unbounded at the origin. -/
theorem memW1pLoc_log_div_norm_rpow (hd : 2 ≤ finrank ℝ E) (hc : 0 < c)
    (hα : (α - 1) * finrank ℝ E < -1) :
    MemW1pLoc (finrank ℝ E) ⟨ball (0 : E) c, isOpen_ball⟩
      (fun x : E ↦ Real.log (c / ‖x‖) ^ α) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hα1 : α ≤ 1 := by nlinarith [show (0 : ℝ) ≤ finrank ℝ E from Nat.cast_nonneg _]
  exact memW1pLoc_iff.2 ⟨memLpLoc_ball_iff.2 fun _ hR ↦ memLp_log_div_norm_rpow hα1 hR,
    _, hasWeakFDerivOn_log_div_norm_rpow hd hc hα,
    memLpLoc_ball_iff.2 fun _ hR ↦ memLp_fderiv_log_div_norm_rpow hα hR⟩

/-- **Powers of the logarithm outside `W^{1,d}`.** For `c > 0`, `α ≠ 0` and `(α - 1) d ≥ -1`, `d`
the dimension of a nontrivial space, the power `(log (c / ‖x‖)) ^ α` is not in the local Sobolev
class `W^{1,d}` of any open set containing the origin. -/
theorem not_memW1pLoc_log_div_norm_rpow [Nontrivial E] (hc : 0 < c) (hα0 : α ≠ 0)
    (hα : -1 ≤ (α - 1) * finrank ℝ E) {Ω : Opens E} (h0 : (0 : E) ∈ Ω) :
    ¬ MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ Real.log (c / ‖x‖) ^ α) μ := by
  intro h
  obtain ⟨_, D, hD, hDp⟩ := memW1pLoc_iff.1 h
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds h0)
  set ρ := min r (c / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hc)
  have hρc : ρ < c := (min_le_right _ _).trans_lt (half_lt_self hc)
  have hρΩ : closedBall (0 : E) ρ ⊆ Ω := (closedBall_subset_closedBall (min_le_left _ _)).trans hrΩ
  -- On the punctured ball `D` is the classical derivative.
  let W : Opens E := ⟨ball (0 : E) ρ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hsmooth : ContDiffOn ℝ 1 (fun x : E ↦ Real.log (c / ‖x‖) ^ α) W :=
    (contDiffOn_log_div_norm_rpow.of_le (by simp)).mono
      (sdiff_subset_sdiff_left (ball_subset_ball hρc.le))
  have hae := (hD.mono (fun x hx ↦ hρΩ (ball_subset_closedBall hx.1) : W ≤ Ω)).ae_eq_fderiv
    ((hsmooth.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).locallyIntegrableOn
      W.isOpen.measurableSet)
    fun x hx ↦ (hsmooth.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hx)
  have hae' := (ae_restrict_iff' W.isOpen.measurableSet).1 hae
  -- So `‖∇ u‖ᵈ` is integrable on the ball `ball 0 ρ`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by
    have := finrank_pos (R := ℝ) (M := E)
    omega⟩
  have hint := ((memLpLoc_iff.1 hDp _ hρΩ (isCompact_closedBall 0 ρ)).integrable_norm_rpow
    (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _)).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  rw [ENNReal.toReal_natCast, hm] at hint
  simp_rw [Real.rpow_natCast] at hint
  have hball : IntegrableOn
      (fun x : E ↦ (|α| * Real.log (c / ‖x‖) ^ (α - 1) * ‖x‖⁻¹) ^ (m + 1)) (ball (0 : E) ρ) μ := by
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0),
      ae_restrict_of_ae hae'] with x hxb hx0 hx
    rw [hx ⟨hxb, hx0⟩, norm_fderiv_log_div_norm_rpow (ball_subset_ball hρc.le hxb) hx0]
  -- Its radial profile is `|α| ^ d (r (log (c / r)) ^ ((1 - α) d))⁻¹`, not integrable near `0`.
  rw [integrableOn_fun_norm_addHaar μ
    (f := fun r ↦ (|α| * Real.log (c / r) ^ (α - 1) * r⁻¹) ^ (m + 1))] at hball
  refine not_integrableOn_inv_mul_log_const_div_rpow hρ hρc
    (p := (1 - α) * ((m + 1 : ℕ) : ℝ)) (by rw [← hm]; linarith) ?_
  have hpos : (0 : ℝ) < |α| ^ (m + 1) := pow_pos (abs_pos.2 hα0) _
  refine IntegrableOn.congr_fun (hball.const_mul (|α| ^ (m + 1))⁻¹) (fun r hr ↦ ?_)
    measurableSet_Ioo
  simp only [hm, Nat.add_sub_cancel, smul_eq_mul]
  rw [radial_profile_eq hr.1 (Real.log_div_pos hr.1 (hr.2.trans hρc)) m, inv_mul_cancel_left₀
    hpos.ne']

/-- **Characterization of the powers of the logarithm in `W^{1,d}`.** In dimension `d ≥ 2`, for
`c > 0` and an open set `Ω ⊆ ball 0 c` containing the origin, the power `(log (c / ‖x‖)) ^ α`
lies in the local Sobolev class `W^{1,d}` of `Ω` exactly when `(α - 1) d < -1`. -/
theorem memW1pLoc_log_div_norm_rpow_iff (hd : 2 ≤ finrank ℝ E) (hc : 0 < c) {Ω : Opens E}
    (h0 : (0 : E) ∈ Ω) (hΩ : (Ω : Set E) ⊆ ball 0 c) :
    MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ Real.log (c / ‖x‖) ^ α) μ ↔
      (α - 1) * finrank ℝ E < -1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun h ↦ ?_, fun hα ↦ (memW1pLoc_log_div_norm_rpow hd hc hα).mono hΩ⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
    linarith
  exact not_le.1 fun hα ↦ not_memW1pLoc_log_div_norm_rpow hc hα0 hα h0 h

/-- **`W^{1,d}` is not closed under squaring.** In dimension `d ≥ 2`, let `c > 0` and let `α`
satisfy `(α - 1) d < -1 ≤ (2α - 1) d`, for instance `α = (d - 1) / (2d)`, which is `1/4` in the
plane. On every open set `Ω ⊆ ball 0 c` containing the origin, `u(x) = (log (c / ‖x‖)) ^ α` lies
in the local Sobolev class `W^{1,d}`, but `u ^ 2 = (log (c / ‖x‖)) ^ (2α)` does not. -/
theorem memW1pLoc_and_not_memW1pLoc_sq_log_div_norm_rpow (hd : 2 ≤ finrank ℝ E) (hc : 0 < c)
    (hα : (α - 1) * finrank ℝ E < -1) (hα' : -1 ≤ (2 * α - 1) * finrank ℝ E) {Ω : Opens E}
    (h0 : (0 : E) ∈ Ω) (hΩ : (Ω : Set E) ⊆ ball 0 c) :
    MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ Real.log (c / ‖x‖) ^ α) μ ∧
      ¬ MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ (Real.log (c / ‖x‖) ^ α) ^ 2) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  refine ⟨(memW1pLoc_log_div_norm_rpow hd hc hα).mono hΩ, fun h ↦ ?_⟩
  have hα0 : 2 * α ≠ 0 := by
    rintro h2
    rw [h2] at hα'
    linarith
  refine not_memW1pLoc_log_div_norm_rpow hc hα0 hα' h0 (h.congr_ae ?_)
  -- On `ball 0 c` the logarithm `log (c / ‖x‖)` is nonnegative, so `(L ^ α) ^ 2 = L ^ (2α)`.
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hL : 0 ≤ Real.log (c / ‖x‖) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    exact (Real.log_div_pos (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 (hΩ hx))).le
  rw [← Real.rpow_mul_natCast hL, Nat.cast_ofNat, mul_comm]

end InnerProductSpace

end TauCeti
