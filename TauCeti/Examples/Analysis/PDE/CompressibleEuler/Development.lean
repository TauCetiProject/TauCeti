/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development
import TauCeti.Examples.Analysis.PDE.HalfSpaceDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Checks for developments of data for the compressible Euler equations

* For constant data of sound speed `c₀` and velocity `v₀` on the ball `B(x₀, R)`, the constant
  solution on the cone `{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}` is a development.
* For constant data of sound speed `c₀` at rest on the unit ball, in space dimension `n ≥ 1`, the
  constant solution on `{t ≥ 0, |x| < 1 + β t}` is not a development when `β > -c₀`: a sound ray
  enters through the lateral boundary. For `c₀ = 1` this excludes `{|x| < 1 + t}` and the domain
  `{|x| < 1 - t / 2}`, whose lateral boundary is timelike. For `β = -c₀` one has the development
  above.
* In one space dimension, for the pressure law `P = ρ² / 2`, the expanding flow `ρ = (1 + t)⁻¹`,
  `v = x / (1 + t)` on `{t ≥ 0, |x| < 2 √(1 + t) - (1 + t)}` is a development of its data on
  `(-1, 1)`. Here the cone field is not constant.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.Examples

/-! ### Constant states -/

section Constant

/-- The cone `{t ≥ t₀, ‖x - x₀ - (t - t₀) v₀‖ < R - c₀ (t - t₀)}` over the ball `B(x₀, R)` at the
time `t₀` is a half-space domain. -/
theorem isHalfSpaceDomain_const_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c₀ : ℝ) (v₀ x₀ : E) (t₀ R : ℝ) : IsHalfSpaceDomain t₀
      {q : ℝ × E | t₀ ≤ q.1 ∧ ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - c₀ * (q.1 - t₀)} := by
  have h : IsOpen {q : ℝ × E | ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - c₀ * (q.1 - t₀)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  convert h.isHalfSpaceDomain_inter t₀ using 1
  ext
  simp [and_comm]

/-- For a cone field of constant speed `c₀` about the velocity `v₀`, the past causal curves ending
at `p` stay in the closed cone about the axis `x₀ + (t - t₀) v₀` whose radius at the time `t` is
`‖p.2 - x₀ - (p.1 - t₀) v₀‖ + c₀ (p.1 - t)`. -/
theorem norm_sub_sub_smul_le_of_isPastCausalCurve_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c₀ t₀ t : ℝ} {v₀ x₀ : E} {D : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ}
    {x : ℝ → E} (hx : IsPastCausalCurve (fun _ ↦ (c₀, v₀)) D p J x) (ht : t ∈ J) :
    ‖x t - x₀ - (t - t₀) • v₀‖ ≤ ‖p.2 - x₀ - (p.1 - t₀) • v₀‖ + c₀ * (p.1 - t) := by
  have h := hx.norm_sub_sub_smul_le (v₀ := v₀) (M := c₀) (by simp) ht hx.isGreatest.1
    (hx.isGreatest.2 ht)
  rw [hx.apply_fst] at h
  calc ‖x t - x₀ - (t - t₀) • v₀‖
      = ‖(p.2 - x₀ - (p.1 - t₀) • v₀) - (p.2 - x t - (p.1 - t) • v₀)‖ := by
        congr 1
        module
    _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)

variable {n : ℕ} {e : EquationOfState} {ρ s : ℝ}

/-- The acoustical cone field of a constant state is constant. -/
theorem acousticalCone_const (e : EquationOfState) (U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.acousticalCone (fun _ ↦ U₀) = fun _ ↦ (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) :=
  funext fun _ ↦ e.acousticalCone_apply _ _

/-- **Constant data on a ball.** For constant data `(ρ₀, v₀, s₀)` of sound speed `c₀` on the ball
`B(x₀, R)` at the time `t₀`, the constant solution on
`{t ≥ t₀, |x - x₀ - (t - t₀) v₀| < R - c₀ (t - t₀)}` is a development. -/
theorem isDevelopment_const_ball (hz : (ρ, s) ∈ e.domain) (v₀ x₀ : EuclideanSpace ℝ (Fin n))
    (t₀ R : ℝ) :
    e.IsDevelopment t₀ ⊥ (ball x₀ R) (fun _ ↦ (ρ, v₀, s))
      {q | t₀ ≤ q.1 ∧ ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - e.soundSpeed (ρ, s) * (q.1 - t₀)}
      (fun _ ↦ (ρ, v₀, s)) := by
  have hκ := acousticalCone_const e (ρ, v₀, s)
  have hc₀ := e.soundSpeed_pos hz
  simp only at hκ
  generalize e.soundSpeed (ρ, s) = c₀ at hκ hc₀ ⊢
  have hslice : {q : ℝ × EuclideanSpace ℝ (Fin n) | t₀ ≤ q.1 ∧
      ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ < R - c₀ * (q.1 - t₀)} ∩ {t₀} ×ˢ univ =
        {t₀} ×ˢ ball x₀ R := by
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true,
      mem_ball_iff_norm]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      simpa using h
    · rintro ⟨rfl, h⟩
      simpa using h
  have hD := isHalfSpaceDomain_const_cone c₀ v₀ x₀ t₀ R
  refine ⟨hD, by simp +contextual, hslice, EquationOfState.isSolution_const hD.uniqueDiffOn v₀ hz,
    by simp, by simp, ?_⟩
  rw [hκ]
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
  -- Causal curves ending at `p` stay in a smaller closed cone about the axis `x₀ + (t - t₀) v₀`.
  have hclosed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin n) | t₀ ≤ q.1 ∧
      ‖q.2 - x₀ - (q.1 - t₀) • v₀‖ ≤ ‖p.2 - x₀ - (p.1 - t₀) • v₀‖ + c₀ * (p.1 - q.1)} := by
    rw [ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine mem_futureDomainOfDependence_of_isComplete hD continuousOn_const
    (fun _ _ ↦ hc₀) hp hclosed.isComplete (fun q hq ↦ ⟨hq.1, ?_⟩)
    (M := ‖v₀‖ + c₀) (fun _ _ ↦ le_rfl) (fun J x hx t ht ↦ ⟨(hx.mem t ht).1, ?_⟩) hslice.subset
  · linarith [hq.2, hp.2]
  · exact norm_sub_sub_smul_le_of_isPastCausalCurve_const hx ht

/-- **Domains entered by sound.** In space dimension `n ≥ 1`, a constant state at rest, of sound
speed `c₀`, on `{t ≥ 0, |x| < 1 + β t}` is not a development of any data when `β > -c₀`: a sound ray
leaves the set into the past at a positive time. For `c₀ = 1` this applies to `β = 1` and to
`β = -1/2`. -/
theorem not_isDevelopment_const_norm_lt [NeZero n] {β : ℝ} (hβ : -e.soundSpeed (ρ, s) < β)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    ¬ e.IsDevelopment 0 Λ S Ubar {q | 0 ≤ q.1 ∧ ‖q.2‖ < 1 + β * q.1} (fun _ ↦ (ρ, 0, s)) := by
  intro hdev
  have h := hdev.futureDomainOfDependence_eq
  rw [acousticalCone_const] at h
  have hc₀ : 0 ≤ e.soundSpeed (ρ, s) :=
    (e.soundSpeed_pos (hdev.isSolution.mem_domain (0, 0) (by simp))).le
  set c₀ := e.soundSpeed (ρ, s)
  obtain ⟨w, hw⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  -- The ray `t ↦ (1 + β a - c₀ (t - a)) w` leaves the set at the time `a`; it ends at `t = 2 a`.
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ (|β| + c₀) * a < 1 := by
    refine ⟨(|β| + c₀ + 1)⁻¹, by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hβa : -(|β| * a) ≤ β * a := by nlinarith [neg_abs_le β]
  have hnorm (t : ℝ) (ht : t ≤ 2 * a) :
      ‖(1 + β * a - c₀ * (t - a)) • w‖ = 1 + β * a - c₀ * (t - a) := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left ht hc₀]
  let p : ℝ × EuclideanSpace ℝ (Fin n) := (2 * a, (1 + β * a - c₀ * (2 * a - a)) • w)
  have hray (t : ℝ) : p.2 + (t - p.1) • (-c₀ • w) = (1 + β * a - c₀ * (t - a)) • w := by
    simp only [p]
    module
  have hmem (t : ℝ) (ht : t ∈ Ioc a p.1) : (t, p.2 + (t - p.1) • (-c₀ • w)) ∈
      {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 ≤ q.1 ∧ ‖q.2‖ < 1 + β * q.1} := by
    refine ⟨ha.le.trans ht.1.le, ?_⟩
    simp only [hray, hnorm t ht.2]
    nlinarith [mul_pos (neg_lt_iff_pos_add.1 hβ) (sub_pos.2 ht.1)]
  have hap : a < p.1 := by simp only [p]; linarith
  have hx := isPastCausalCurve_const_add_smul (κ := fun _ ↦ (c₀, 0)) ordConnected_Ioc
    (isGreatest_Ioc hap) (-c₀ • w) hmem fun _ _ _ ↦ by simp [norm_smul, hw, abs_of_nonneg hc₀]
  have hp : p ∈ {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 ≤ q.1 ∧ ‖q.2‖ < 1 + β * q.1} := by
    simpa using hmem p.1 ⟨hap, le_rfl⟩
  rw [← h] at hp
  obtain ⟨t, ht, ht₀, -⟩ := (mem_futureDomainOfDependence.1 hp).2 _ _ hx <|
    hx.isPastInextendible_of_notMem (Continuous.continuousWithinAt (by fun_prop)) fun hmem ↦ by
      have := hmem.2
      simp only [hray, hnorm a (by linarith)] at this
      linarith
  exact (ha.trans ht.1).ne' ht₀

end Constant

/-! ### The expanding flow -/

section ExpandingFlow

/-- The set `{t ≥ 0, ‖x‖ < 2 √(1 + t) - (1 + t)}` is a half-space domain. -/
theorem isHalfSpaceDomain_expandingFlow {E : Type*} [NormedAddCommGroup E] :
    IsHalfSpaceDomain 0 {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} := by
  have h : IsOpen {q : ℝ × E | ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  convert h.isHalfSpaceDomain_inter 0 using 1
  ext
  simp [and_comm]

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a unit vector `w`, the function `⟪w, x⟫ / (1 + t) - 2 / √(1 + t)` is an acoustical function
of the cone field with speed `(1 + t)^(-1/2)` and velocity `x / (1 + t)`. -/
theorem isAcousticalFunction_expandingFlow {W : Set (ℝ × E)} (hW : UniqueDiffOn ℝ W)
    (h0 : ∀ q ∈ W, 0 < 1 + q.1) {w : E} (hw : ‖w‖ = 1) :
    IsAcousticalFunction (fun q ↦ ((√(1 + q.1))⁻¹, (1 + q.1)⁻¹ • q.2)) W
      (fun q ↦ (1 + q.1)⁻¹ * ⟪w, q.2⟫ - 2 * (√(1 + q.1))⁻¹) := by
  have hd (q : ℝ × E) (hq : q ∈ W) : fderivWithin ℝ
      (fun q : ℝ × E ↦ (1 + q.1)⁻¹ * ⟪w, q.2⟫ - 2 * (√(1 + q.1))⁻¹) W q =
        (1 + q.1)⁻¹ • (innerSL ℝ w).comp (.snd ℝ ℝ E) +
          ((√(1 + q.1))⁻¹ ^ 3 - (1 + q.1)⁻¹ ^ 2 * ⟪w, q.2⟫) • .fst ℝ ℝ E := by
    have hpos := h0 q hq
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 q.1 := (hasDerivAt_id q.1).const_add 1
    have hs := (h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
    have hin := (innerSL ℝ w).hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    have h := (((h1.inv hpos.ne').hasFDerivAt.comp q hfst).mul hin).sub
      ((hs.hasFDerivAt.comp q hfst).const_mul 2)
    refine HasFDerivWithinAt.fderivWithin (h.congr_fderiv ?_).hasFDerivWithinAt (hW q hq)
    ext y
    · simp
      field_simp
      ring
    · simp
  have hin (q : ℝ × E) (hq : q ∈ W) : (fderivWithin ℝ
      (fun q : ℝ × E ↦ (1 + q.1)⁻¹ * ⟪w, q.2⟫ - 2 * (√(1 + q.1))⁻¹) W q).comp
        (ContinuousLinearMap.inr ℝ ℝ E) = (1 + q.1)⁻¹ • innerSL ℝ w := by
    rw [hd q hq]
    ext
    simp
  refine ⟨fun q hq ↦ ?_, fun q hq h ↦ ?_, fun q hq ↦ ?_⟩
  · have hpos := h0 q hq
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ 1 + q.1) q := by fun_prop
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × E ↦ ⟪w, q.2⟫) q := contDiffAt_const.inner ℝ contDiffAt_snd
    exact (((h1.inv hpos.ne').mul h2).sub (contDiffAt_const.mul
      ((h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'))).contDiffWithinAt
  · rw [hin q hq] at h
    have := congrArg norm h
    simp [norm_smul, hw, (h0 q hq).ne'] at this
  · have hpos := h0 q hq
    rw [hin q hq, hd q hq, norm_smul, innerSL_apply_norm, hw,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
    have hsq : (1 + q.1)⁻¹ = (√(1 + q.1))⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hpos.le]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_smul_right, smul_eq_mul]
    rw [hsq]
    ring

/-- For the cone field with speed `(1 + t)^(-1/2)` and velocity `x / (1 + t)` on a set of positive
values of `1 + t`, the quantity `‖x‖ / (1 + t) - 2 / √(1 + t)` is not larger along a past causal
curve than at its end `p`. -/
theorem norm_le_of_isPastCausalCurve_expandingFlow {W : Set (ℝ × E)} (hW : UniqueDiffOn ℝ W)
    (h0 : ∀ q ∈ W, 0 < 1 + q.1) {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t : ℝ}
    (hx : IsPastCausalCurve (fun q ↦ ((√(1 + q.1))⁻¹, (1 + q.1)⁻¹ • q.2)) W p J x) (ht : t ∈ J) :
    (1 + t)⁻¹ * ‖x t‖ - 2 * (√(1 + t))⁻¹ ≤ (1 + p.1)⁻¹ * ‖p.2‖ - 2 * (√(1 + p.1))⁻¹ := by
  have ht1 : 0 < 1 + t := h0 _ (hx.mem t ht)
  have htp := hx.isGreatest.2 ht
  have hp1 : 0 < 1 + p.1 := by linarith
  by_cases h : x t = 0
  · have h1 : (√(1 + p.1))⁻¹ ≤ (√(1 + t))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 ht1) (Real.sqrt_le_sqrt (by linarith))
    have h2 : 0 ≤ (1 + p.1)⁻¹ * ‖p.2‖ := by positivity
    simp only [h, norm_zero, mul_zero]
    linarith
  -- Compare the values at `t` and at the end of the acoustical function in the direction of `x t`.
  have hw : ‖‖x t‖⁻¹ • x t‖ = 1 := norm_smul_inv_norm h
  have hmono := hx.monotoneOn (isAcousticalFunction_expandingFlow hW h0 hw) hW ht
    hx.isGreatest.1 htp
  have hwx : ⟪‖x t‖⁻¹ • x t, x t⟫ = ‖x t‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 h)]
  simp only [hx.apply_fst, hwx] at hmono
  refine hmono.trans ?_
  gcongr
  simpa [hw] using real_inner_le_norm (‖x t‖⁻¹ • x t) p.2

/-- For the cone field with speed `(1 + t)^(-1/2)` and velocity `x / (1 + t)`, the set
`{t ≥ 0, ‖x‖ < 2 √(1 + t) - (1 + t)}` is its own domain of dependence on every set containing its
initial slice. -/
theorem futureDomainOfDependence_expandingFlow [CompleteSpace E] {S : Set (ℝ × E)}
    (hS : {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} ∩ {0} ×ˢ univ ⊆ S) :
    futureDomainOfDependence (fun q ↦ ((√(1 + q.1))⁻¹, (1 + q.1)⁻¹ • q.2))
        {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} S =
      {q | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} := by
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
  have hD := isHalfSpaceDomain_expandingFlow (E := E)
  have h0 (q : ℝ × E) (hq : q ∈ {q : ℝ × E | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)}) :
      0 < 1 + q.1 := by linarith [hq.1]
  have hr (r : ℝ) : r * (√r)⁻¹ = √r := by rw [← div_eq_mul_inv, Real.div_sqrt]
  -- The quantity of the previous lemma has the value `-m` at `p`, with `m > 1`.
  obtain ⟨m, hm⟩ : ∃ m, (1 + p.1)⁻¹ * ‖p.2‖ - 2 * (√(1 + p.1))⁻¹ = -m := ⟨_, (neg_neg _).symm⟩
  have hm1 : 1 < m := by
    have h1 := congrArg ((1 + p.1) * ·) hm
    simp only [mul_sub, mul_inv_cancel_left₀ (h0 p hp).ne', mul_left_comm _ (2 : ℝ), hr] at h1
    exact lt_of_mul_lt_mul_left (by linarith [hp.2]) (h0 p hp).le
  have hclosed : IsClosed
      {q : ℝ × E | q.1 ∈ Icc 0 p.1 ∧ ‖q.2‖ ≤ 2 * √(1 + q.1) - m * (1 + q.1)} := by
    rw [ofPred_and]
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine mem_futureDomainOfDependence_of_isComplete hD ?_
    (fun q hq ↦ inv_pos.2 (Real.sqrt_pos.2 (h0 q hq))) hp hclosed.isComplete
    (fun q hq ↦ ⟨hq.1.1, ?_⟩) (M := 2 * √(1 + p.1) + 1) (fun q hq ↦ ?_)
    (fun J x hx t ht ↦ ⟨⟨(hx.mem t ht).1, hx.isGreatest.2 ht⟩, ?_⟩) hS
  · refine ContinuousOn.prodMk (ContinuousOn.inv₀ (by fun_prop) fun q hq ↦
      (Real.sqrt_pos.2 (h0 q hq)).ne') (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop)
        fun q hq ↦ (h0 q hq).ne') (by fun_prop))
  · nlinarith [hq.2, hq.1.1]
  · have hq0 : 1 ≤ 1 + q.1 := by linarith [hq.1.1]
    have h1 : √(1 + q.1) ≤ √(1 + p.1) := Real.sqrt_le_sqrt (by linarith [hq.1.2])
    have h2 : 0 ≤ m * (1 + q.1) := mul_nonneg (by linarith) (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    refine add_le_add ?_ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hq0))
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hq0)).trans
      (by linarith [hq.2])
  · have ht1 : 0 < 1 + t := h0 _ (hx.mem t ht)
    have := mul_le_mul_of_nonneg_left
      ((norm_le_of_isPastCausalCurve_expandingFlow hD.uniqueDiffOn h0 hx ht).trans_eq hm) ht1.le
    rw [mul_sub, mul_inv_cancel_left₀ ht1.ne', mul_left_comm, hr] at this
    simp only
    linarith

end Field

/-- **The expanding flow on its domain of dependence.** In one space dimension, for the pressure law
`P = ρ² / 2`, the expanding flow `ρ = (1 + t)⁻¹`, `v = x / (1 + t)` on
`{t ≥ 0, |x| < 2 √(1 + t) - (1 + t)}` is a development of the data `ρ = 1`, `v = x` on the interval
`|x| < 1`. -/
theorem isDevelopment_expandingFlow (s₀ : ℝ) :
    (BarotropicEquationOfState.polytropic (1 / 2) 2 one_half_pos two_pos).toEquationOfState
      |>.IsDevelopment 0 ⊥ (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (fun x ↦ (1, x, s₀))
        {q | 0 ≤ q.1 ∧ ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)}
        (fun q ↦ (1 / (1 + q.1) ^ 1, (1 + q.1)⁻¹ • q.2, s₀)) := by
  have hD := isHalfSpaceDomain_expandingFlow (E := EuclideanSpace ℝ (Fin 1))
  have hslice : {q : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ q.1 ∧
      ‖q.2‖ < 2 * √(1 + q.1) - (1 + q.1)} ∩ {0} ×ˢ univ = {0} ×ˢ ball 0 1 := by
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true,
      mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      norm_num at h
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      norm_num
      exact h
  have h0 (q : ℝ × EuclideanSpace ℝ (Fin 1)) (hq : 0 ≤ q.1) : 0 < 1 + q.1 := by linarith
  refine ⟨hD, by simp +contextual, hslice, EquationOfState.isSolution_expandingFlow hD.uniqueDiffOn
    (fun q hq ↦ (h0 q hq.1).ne') fun q hq ↦ by simpa using h0 q hq.1, by simp, by simp, ?_⟩
  -- The sound speed is `√ρ`.
  have hc (ρ : ℝ) (hρ : 0 < ρ) :
      (BarotropicEquationOfState.polytropic (1 / 2) 2 one_half_pos two_pos).soundSpeed ρ = √ρ := by
    rw [← Real.sqrt_sq (BarotropicEquationOfState.soundSpeed_pos _ (by simpa using hρ)).le,
      BarotropicEquationOfState.soundSpeed_polytropic_sq _ _ hρ]
    norm_num
  rw [futureDomainOfDependence_congr
    (κ' := fun q ↦ ((√(1 + q.1))⁻¹, (1 + q.1)⁻¹ • q.2)) fun q hq ↦ ?_]
  · exact futureDomainOfDependence_expandingFlow hslice.subset
  · have := h0 q hq.1
    simp only [EquationOfState.acousticalCone_apply,
      BarotropicEquationOfState.soundSpeed_toEquationOfState]
    rw [hc _ (by positivity), pow_one, one_div, Real.sqrt_inv]

end ExpandingFlow

end TauCeti.CompressibleEuler.Examples
