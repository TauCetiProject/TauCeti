/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Products at the critical Sobolev exponent

Let `E` be a real inner product space of finite dimension `d`. For `p > d` the Sobolev space
`W^{1,p}` is an algebra, since its functions are bounded; at the critical exponent `p = d` it is
not. This file shows this with the logarithmic powers

`u_α(x) = (log (1 / ‖x‖)) ^ α`

on the unit ball, written `(-log ‖x‖) ^ α`. Off the origin `u_α` is smooth, with gradient of size
`|α| (log (1 / r)) ^ (α - 1) / r` at radius `r`. In polar coordinates the `d`-th power of the
gradient has the radial profile `|α|ᵈ (r (log (1 / r)) ^ (d (1 - α)))⁻¹`, which is integrable at
the origin exactly when `d (1 - α) > 1`
(`TauCeti.integrableOn_inv_mul_log_const_div_rpow_iff`). The origin is removable for the weak
derivative, since `u_α` is dominated by a multiple of `‖x‖ ^ (-1/2)` near it. Hence, in dimension
`d ≥ 2`, on every open subset of the unit ball containing the origin,

`u_α ∈ W^{1,d}_loc ↔ α < 1 - 1 / d`

(`TauCeti.memW1pLoc_neg_log_norm_rpow_iff`). For `α = (1 - 1 / d) / 2` the function `u_α` lies in
`W^{1,d}_loc` but its square `u_α ^ 2 = u_(2α)` does not. Cut off near the origin, `u_α` gives an
element of `W^{1,d}(E)` whose square, which still lies in `Lᵈ`, is not the value of any element of
`W^{1,d}(E)` (`TauCeti.exists_w1p_not_exists_w1p_value_ae_eq_mul`). So `W^{1,d}(E)` is not closed
under multiplication, and the product estimate `‖u v‖_{W^{1,p}} ≤ C ‖u‖_{W^{1,p}} ‖v‖_{W^{1,p}}`
fails at `p = d`. In the plane, `d = 2`, this is the failure of the algebra property for
`H¹ = W^{1,2}`, which holds for `H^s` only when `s > 1`; this is why Sobolev completions of spaces
of connections and gauge transformations over a surface are taken in orders `s > 1`.

## Main results

* `TauCeti.memW1pLoc_neg_log_norm_rpow`: for `d ≥ 2` and `α < 1 - 1 / d`, the function
  `(-log ‖x‖) ^ α` is in `W^{1,p}_loc` of the unit ball for every `p ≤ d`.
* `TauCeti.not_memW1pLoc_neg_log_norm_rpow`: for `α ≠ 0` and `α ≥ 1 - 1 / d` it is not in
  `W^{1,d}_loc` of any open set containing the origin.
* `TauCeti.memW1pLoc_neg_log_norm_rpow_iff`: the resulting characterization at the critical
  exponent.
* `TauCeti.exists_w1p_not_exists_w1p_value_ae_eq_mul`: for `d ≥ 2`, some `u ∈ W^{1,d}(E)` has a
  square that is not in `W^{1,d}(E)`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, second edition, Academic Press, 2003,
  Theorem 4.39 (`W^{m,p}` is an algebra when `mp > n`).
* L. C. Evans, *Partial Differential Equations*, second edition, §5.6.3 (unbounded functions of
  `W^{1,n}` with a logarithmic singularity).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ}

/-! ### Pointwise bounds and derivatives -/

/-- On `(0, R]` with `R < 1`, for `α ≤ 1`, `(-log t) ^ α ≤ ((-log R) ^ α + 3) t ^ (-1/2)`. -/
private theorem neg_log_rpow_le (hα : α ≤ 1) {R t : ℝ} (hR : R < 1) (ht : 0 < t) (htR : t ≤ R) :
    (-Real.log t) ^ α ≤ ((-Real.log R) ^ α + 3) * t ^ (-(1 / 2 : ℝ)) := by
  have hR0 : 0 < R := ht.trans_le htR
  have hℓ : 0 < -Real.log R := neg_pos.2 (Real.log_neg hR0 hR)
  have hℓL : -Real.log R ≤ -Real.log t := neg_le_neg (Real.log_le_log ht htR)
  have hone : 1 ≤ t ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht (htR.trans hR.le) (by norm_num)
  have hlog : -Real.log t ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
    linarith [Real.neg_rpow_div_le_log ht.le (by norm_num : (0 : ℝ) < 1 / 2)]
  have hℓα : 0 ≤ (-Real.log R) ^ α := Real.rpow_nonneg hℓ.le α
  rcases le_or_gt α 0 with hα0 | hα0
  · -- For `α ≤ 0` the power is at most its value at `R`.
    calc (-Real.log t) ^ α ≤ (-Real.log R) ^ α := Real.rpow_le_rpow_of_nonpos hℓ hℓL hα0
      _ ≤ (-Real.log R) ^ α * t ^ (-(1 / 2 : ℝ)) := le_mul_of_one_le_right hℓα hone
      _ ≤ ((-Real.log R) ^ α + 3) * t ^ (-(1 / 2 : ℝ)) := by gcongr; linarith
  · -- For `0 < α ≤ 1` the power is at most `1 + (-log t)`.
    have hle : (-Real.log t) ^ α ≤ 1 + -Real.log t := by
      rcases le_or_gt (-Real.log t) 1 with h1 | h1
      · linarith [Real.rpow_le_one (hℓ.trans_le hℓL).le h1 hα0.le]
      · linarith [show (-Real.log t) ^ α ≤ -Real.log t by
          simpa using Real.rpow_le_rpow_of_exponent_le h1.le hα]
    nlinarith

/-- In dimension `d ≥ 2`, `1 / d ≤ 1 / 2`. -/
private theorem inv_finrank_le_half (hd : 2 ≤ finrank ℝ E) : (finrank ℝ E : ℝ)⁻¹ ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- On the punctured unit ball, `(-log ‖x‖) ^ α` is smooth. -/
private theorem contDiffOn_neg_log_norm_rpow :
    ContDiffOn ℝ ∞ (fun x : E ↦ (-Real.log ‖x‖) ^ α) (ball (0 : E) 1 \ {0}) := by
  rintro x ⟨hx, hx0⟩
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hL : 0 < -Real.log ‖x‖ := neg_pos.2 (Real.log_neg h0 (mem_ball_zero_iff.1 hx))
  exact (((contDiffAt_norm ℝ hx0).log h0.ne').neg.rpow_const_of_ne hL.ne').contDiffWithinAt

/-- On the punctured unit ball, the classical derivative of `(-log ‖x‖) ^ α` has norm
`|α| (-log ‖x‖) ^ (α - 1) / ‖x‖`. -/
private theorem norm_fderiv_neg_log_norm_rpow {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    ‖fderiv ℝ (fun y : E ↦ (-Real.log ‖y‖) ^ α) x‖ = |α| * (-Real.log ‖x‖) ^ (α - 1) / ‖x‖ := by
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hL : 0 < -Real.log ‖x‖ := neg_pos.2 (Real.log_neg h0 hx)
  have hn : HasFDerivAt (fun y : E ↦ ‖y‖) (fderiv ℝ (fun y : E ↦ ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (fun y : E ↦ (-Real.log ‖y‖) ^ α)
      ((-‖x‖⁻¹ * α * (-Real.log ‖x‖) ^ (α - 1)) • fderiv ℝ (fun y : E ↦ ‖y‖) x) x :=
    ((Real.hasDerivAt_log h0.ne').neg.rpow_const (Or.inl hL.ne')).comp_hasFDerivAt x hn
  rw [hd.fderiv, norm_smul, norm_fderiv_norm hn.differentiableAt]
  simp [abs_of_pos (Real.rpow_pos_of_pos hL _)]
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-! ### Integrability -/

/-- On a ball of radius `R < 1`, for `α ≤ 1`, `(-log ‖x‖) ^ α` is almost everywhere at most
`((-log R) ^ α + 3) ‖x‖ ^ (-1/2)`. -/
private theorem ae_norm_neg_log_norm_rpow_le [Nontrivial E] (hα : α ≤ 1) {R : ℝ} (hR : R < 1) :
    ∀ᵐ x ∂μ.restrict (ball (0 : E) R),
      ‖(-Real.log ‖x‖) ^ α‖ ≤ ((-Real.log R) ^ α + 3) * ‖0 - x‖ ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx0
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
  rw [zero_sub, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg
    (neg_nonneg.2 (Real.log_nonpos h0.le (hxR.trans hR).le)) _)]
  exact neg_log_rpow_le hα hR h0 hxR.le

/-- For `α ≤ 1`, `(-log ‖x‖) ^ α` is in `Lᵈ` of every ball of radius less than `1`. -/
private theorem memLp_neg_log_norm_rpow [Nontrivial E] (hα : α ≤ 1) {R : ℝ} (hR : R < 1) :
    MemLp (fun x : E ↦ (-Real.log ‖x‖) ^ α) (finrank ℝ E) (μ.restrict (ball (0 : E) R)) := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  refine isBounded_ball.memLp_of_ae_norm_le_mul_norm_sub_rpow (s := -(1 / 2))
    (C := (-Real.log R) ^ α + 3) (ENNReal.natCast_ne_top _)
    (by rw [ENNReal.toReal_natCast]; linarith) 0
    ((measurable_norm.log.neg.pow_const α).aestronglyMeasurable)
    (ae_norm_neg_log_norm_rpow_le hα hR)

/-- **The critical integrability of the gradient.** For `α ≠ 0` and `0 < r < 1`, the `d`-th power
of the norm of the classical derivative of `(-log ‖x‖) ^ α` is integrable on `ball 0 r` exactly
when `α < 1 - 1 / d`. -/
private theorem integrableOn_norm_fderiv_neg_log_norm_rpow_pow_iff [Nontrivial E] (hα0 : α ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun x : E ↦ ‖fderiv ℝ (fun y : E ↦ (-Real.log ‖y‖) ^ α) x‖ ^ finrank ℝ E)
        (ball 0 r) μ ↔ α < 1 - (finrank ℝ E : ℝ)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, finrank ℝ E = m + 1 :=
    ⟨finrank ℝ E - 1, (Nat.sub_add_cancel finrank_pos).symm⟩
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  -- Off the origin the integrand is the radial function `g ‖x‖`.
  set g : ℝ → ℝ := fun t ↦ (|α| * (-Real.log t) ^ (α - 1) / t) ^ finrank ℝ E
  have hrad : IntegrableOn (fun x : E ↦ ‖fderiv ℝ (fun y : E ↦ (-Real.log ‖y‖) ^ α) x‖ ^
      finrank ℝ E) (ball 0 r) μ ↔ IntegrableOn (fun x : E ↦ g ‖x‖) (ball 0 r) μ := by
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)]
      with x hx hx0
    rw [norm_fderiv_neg_log_norm_rpow hx0 ((mem_ball_zero_iff.1 hx).trans hr1)]
  -- In polar coordinates the profile is `|α|ᵈ (t (log (1 / t)) ^ ((1 - α) d))⁻¹`.
  have hprof : EqOn (fun t : ℝ ↦ t ^ (finrank ℝ E - 1) • g t)
      (fun t ↦ |α| ^ finrank ℝ E *
        (t * Real.log (1 / t) ^ ((1 - α) * (finrank ℝ E : ℝ)))⁻¹) (Ioo 0 r) := by
    rintro t ⟨ht0, htr⟩
    have hL : 0 < -Real.log t := neg_pos.2 (Real.log_neg ht0 (htr.trans hr1))
    have hsub : (-Real.log t) ^ (α - 1) = ((-Real.log t) ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg hL.le, neg_sub]
    simp only [g, smul_eq_mul, one_div, Real.log_inv, hsub, Real.rpow_mul hL.le,
      Real.rpow_natCast, hm, Nat.add_sub_cancel]
    field_simp
    rw [div_pow, mul_pow]
    field_simp
    ring
  -- Dropping the nonzero constant `|α|ᵈ` leaves the logarithmic profile.
  have hconst : IntegrableOn (fun t : ℝ ↦ |α| ^ finrank ℝ E *
        (t * Real.log (1 / t) ^ ((1 - α) * (finrank ℝ E : ℝ)))⁻¹) (Ioo 0 r) ↔
      IntegrableOn (fun t : ℝ ↦ (t * Real.log (1 / t) ^ ((1 - α) * (finrank ℝ E : ℝ)))⁻¹)
        (Ioo 0 r) :=
    integrable_const_mul_iff (pow_pos (abs_pos.2 hα0) _).ne'.isUnit _
  rw [hrad, integrableOn_fun_norm_addHaar μ, integrableOn_congr_fun hprof measurableSet_Ioo,
    hconst, integrableOn_inv_mul_log_const_div_rpow_iff hr0 hr1, ← div_lt_iff₀ hd, one_div]
  constructor <;> intro h <;> linarith

/-! ### Membership in the local Sobolev class -/

/-- **`(-log ‖x‖) ^ α` is in `W^{1,p}_loc` for `p ≤ d`.** In dimension `d ≥ 2`, for
`α < 1 - 1 / d`, the function `(-log ‖x‖) ^ α = (log (1 / ‖x‖)) ^ α` lies in the local Sobolev
class `W^{1,p}` of the unit ball for every `p ≤ d`; for `α > 0` it is unbounded at the origin. -/
theorem memW1pLoc_neg_log_norm_rpow (hd : 2 ≤ finrank ℝ E) (hα : α < 1 - (finrank ℝ E : ℝ)⁻¹)
    {p : ℝ≥0∞} (hp : p ≤ finrank ℝ E) :
    MemW1pLoc p ⟨ball (0 : E) 1, isOpen_ball⟩ (fun x : E ↦ (-Real.log ‖x‖) ^ α) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hα1 : α ≤ 1 := by linarith [inv_pos.2 (by linarith : (0 : ℝ) < finrank ℝ E)]
  have hp1 : (1 : ℝ≥0∞) ≤ finrank ℝ E := Nat.one_le_cast.2 (by omega)
  have hlc : IsLocallyClosed (ball (0 : E) 1) := isOpen_ball.isLocallyClosed
  have hu : MemLpLoc (finrank ℝ E) (ball (0 : E) 1) (fun x : E ↦ (-Real.log ‖x‖) ^ α) μ :=
    memLpLoc_ball_iff.2 fun _ hR ↦ memLp_neg_log_norm_rpow hα1 hR
  have hDu : MemLpLoc (finrank ℝ E) (ball (0 : E) 1)
      (fderiv ℝ fun x : E ↦ (-Real.log ‖x‖) ^ α) μ := by
    refine memLpLoc_ball_iff.2 fun R hR ↦ ?_
    rcases le_or_gt R 0 with hR0 | hR0
    · simp [ball_eq_empty.2 hR0]
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    rw [← integrable_norm_rpow_iff (measurable_fderiv ℝ _).aestronglyMeasurable
      (by simp [finrank_pos.ne']) (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
    simp_rw [Real.rpow_natCast]
    exact (integrableOn_norm_fderiv_neg_log_norm_rpow_pow_iff hα0 hR0 hR).2 hα
  -- Off the origin the classical derivative is the weak one; the origin is removable, since
  -- `u` is dominated by a multiple of `‖x‖ ^ (-1/2)` near it.
  have hweak : HasWeakFDerivOn μ ⟨ball (0 : E) 1, isOpen_ball⟩
      (fun x : E ↦ (-Real.log ‖x‖) ^ α) (fderiv ℝ fun x : E ↦ (-Real.log ‖x‖) ^ α) := by
    have hpunct := ((contDiffOn_neg_log_norm_rpow (α := α)).of_le (by simp)).hasWeakFDerivOn_fderiv
      (μ := μ) (Ω := ⟨ball (0 : E) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩)
    refine hpunct.of_diff_singleton subset_rfl (hu.locallyIntegrableOn hp1 hlc)
      (hDu.locallyIntegrableOn hp1 hlc) ?_
    exact tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow (by linarith) 0
      one_half_pos (ae_norm_neg_log_norm_rpow_le hα1 (by norm_num))
  exact (memW1pLoc_iff.2 ⟨hu, _, hweak, hDu⟩).mono_exponent hp

/-- **`(-log ‖x‖) ^ α` is not in `W^{1,d}_loc` for `α ≥ 1 - 1 / d`.** For `α ≠ 0` with
`1 - 1 / d ≤ α`, the function `(-log ‖x‖) ^ α` is not in the local Sobolev class `W^{1,d}` of any
open set containing the origin: its weak derivative would be its classical derivative off the
origin, whose `d`-th power is not integrable near it. -/
theorem not_memW1pLoc_neg_log_norm_rpow [Nontrivial E] {Ω : Opens E} (h0 : (0 : E) ∈ Ω)
    (hα0 : α ≠ 0) (hα : 1 - (finrank ℝ E : ℝ)⁻¹ ≤ α) :
    ¬ MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ (-Real.log ‖x‖) ^ α) μ := by
  intro h
  obtain ⟨_, D, hD, hDp⟩ := memW1pLoc_iff.1 h
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds h0)
  set ρ := min r (1 / 2)
  have hρ0 : 0 < ρ := lt_min hr one_half_pos
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρΩ : closedBall (0 : E) ρ ⊆ Ω := (closedBall_subset_closedBall (min_le_left _ _)).trans hrΩ
  -- On the punctured ball `D` is the classical derivative.
  let W : Opens E := ⟨ball (0 : E) ρ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hc : ContDiffOn ℝ 1 (fun x : E ↦ (-Real.log ‖x‖) ^ α) W :=
    (contDiffOn_neg_log_norm_rpow.of_le (by simp)).mono
      (sdiff_subset_sdiff_left (ball_subset_ball hρ1.le))
  have hae := (hD.mono (fun x hx ↦ hρΩ (ball_subset_closedBall hx.1) : W ≤ Ω)).ae_eq_fderiv
    ((hc.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).locallyIntegrableOn
      W.isOpen.measurableSet)
    fun x hx ↦ (hc.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds hx)
  -- So the `d`-th power of the classical derivative is integrable on the ball.
  have hint := (memLpLoc_iff.1 hDp _ hρΩ (isCompact_closedBall 0 ρ)).integrable_norm_rpow
    (by simp [finrank_pos.ne']) (ENNReal.natCast_ne_top _)
  rw [ENNReal.toReal_natCast] at hint
  simp_rw [Real.rpow_natCast] at hint
  refine not_lt.2 hα
    ((integrableOn_norm_fderiv_neg_log_norm_rpow_pow_iff (μ := μ) hα0 hρ0 hρ1).1 ?_)
  refine (IntegrableOn.mono_set hint ball_subset_closedBall).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0),
    ae_restrict_of_ae ((ae_restrict_iff' W.isOpen.measurableSet).1 hae)] with x hx hx0 hDx
  rw [hDx ⟨hx, hx0⟩]

/-- **The critical local Sobolev class of `(-log ‖x‖) ^ α`.** In dimension `d ≥ 2`, on an open
subset of the unit ball containing the origin, `(-log ‖x‖) ^ α` lies in the local Sobolev class
`W^{1,d}` exactly when `α < 1 - 1 / d`. -/
theorem memW1pLoc_neg_log_norm_rpow_iff (hd : 2 ≤ finrank ℝ E) {Ω : Opens E} (h0 : (0 : E) ∈ Ω)
    (hΩ : (Ω : Set E) ⊆ ball 0 1) :
    MemW1pLoc (finrank ℝ E) Ω (fun x : E ↦ (-Real.log ‖x‖) ^ α) μ ↔
      α < 1 - (finrank ℝ E : ℝ)⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨fun h ↦ not_le.1 fun hα ↦ ?_, fun hα ↦
    (memW1pLoc_neg_log_norm_rpow hd hα le_rfl).mono fun x hx ↦ hΩ hx⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · linarith [inv_finrank_le_half hd]
  · exact not_memW1pLoc_neg_log_norm_rpow h0 hα0 hα h

/-! ### `W^{1,d}` is not closed under multiplication -/

/-- **`W^{1,d}(E)` is not an algebra.** In dimension `d ≥ 2`, some `u ∈ W^{1,d}(E)` has a square
`u ^ 2` that is not the value of any element of `W^{1,d}(E)`. One example is `u = χ u_α` for a
bump function `χ` equal to `1` near the origin and `α = (1 - 1 / d) / 2`, with
`u_α(x) = (-log ‖x‖) ^ α`: near the origin `u ^ 2` is `u_(2α)`, which is not in `W^{1,d}_loc`
(`TauCeti.memW1pLoc_neg_log_norm_rpow_iff`). In the plane this is the failure of the algebra
property of `H¹ = W^{1,2}`. -/
theorem exists_w1p_not_exists_w1p_value_ae_eq_mul (hd : 2 ≤ finrank ℝ E)
    [Fact (1 ≤ (finrank ℝ E : ℝ≥0∞))] :
    ∃ u : W1p μ ⊤ (finrank ℝ E), ¬ ∃ w : W1p μ ⊤ (finrank ℝ E),
      W1p.value w =ᵐ[μ] fun x ↦ W1p.value u x * W1p.value u x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hinv := inv_finrank_le_half hd
  set α : ℝ := (1 - (finrank ℝ E : ℝ)⁻¹) / 2 with hαdef
  have hα0 : 0 < α := by rw [hαdef]; linarith
  -- On `ball 0 (3/4)`, `u_α` is the value of an element `v` of `W^{1,d}`.
  have hu := memW1pLoc_neg_log_norm_rpow (μ := μ) hd (α := α) (by rw [hαdef]; linarith) le_rfl
  obtain ⟨D, hD, -⟩ := hu.exists_hasWeakFDerivOn
  obtain ⟨v, hv, -⟩ := hu.exists_w1p hD (W := ⟨ball (0 : E) (3 / 4), isOpen_ball⟩)
    isCompact_closure_ball
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  -- Cut it off by a bump `χ`, equal to `1` on `closedBall 0 (1/4)`, vanishing off `ball 0 (1/2)`.
  let χ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hts : tsupport χ ⊆ ball (0 : E) (3 / 4) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num)
  obtain ⟨u, hu', -⟩ := W1p.exists_top_value_gradient_ae_eq_mul_sub_const
    (ENNReal.natCast_ne_top _) v χ.contDiff χ.hasCompactSupport hts 0
  refine ⟨u, fun ⟨w, hw⟩ ↦ ?_⟩
  -- Near the origin, the square of `u` is `u_(2α)`, so `u_(2α)` would be in `W^{1,d}_loc` there.
  have hsq : W1p.value w =ᵐ[μ.restrict (ball (0 : E) (1 / 4))]
      fun x ↦ (-Real.log ‖x‖) ^ (α + α) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hw,
      ae_restrict_of_ae hu', ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).1 hv)]
      with x hx hwx hux hvx
    have hx1 : x ∈ closedBall (0 : E) (1 / 4) := ball_subset_closedBall hx
    have hL : 0 ≤ -Real.log ‖x‖ := neg_nonneg.2 (Real.log_nonpos (norm_nonneg x)
      ((mem_closedBall_zero_iff.1 hx1).trans (by norm_num)))
    rw [hwx, hux, hvx (closedBall_subset_ball (by norm_num) hx1), χ.one_of_mem_closedBall hx1,
      Real.rpow_add' hL (by linarith)]
    ring
  refine not_memW1pLoc_neg_log_norm_rpow (μ := μ) (Ω := ⟨ball (0 : E) (1 / 4), isOpen_ball⟩)
    (α := α + α) (mem_ball_self (by norm_num)) (by linarith : 0 < α + α).ne'
    (by rw [hαdef]; linarith) ?_
  exact ((W1p.memW1pLoc_value w).mono le_top).congr_ae hsq

end TauCeti
