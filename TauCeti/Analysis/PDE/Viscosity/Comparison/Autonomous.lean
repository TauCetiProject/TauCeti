/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.PDE.Viscosity.EvolutionEquation
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.PDE.Viscosity.Doubling

/-!
# Comparison for `∂ₜu + H(∇u) = 0` with bounded uniformly continuous solutions

Let `E` be a finite-dimensional real inner product space and `H : E → ℝ` continuous. If `u` is a
viscosity subsolution and `v` a viscosity supersolution of `∂ₜu + H(∇u) = 0` in `(0, T) × E`, both
bounded and uniformly continuous on `[0, T] × E`, and `u(0, ·) ≤ v(0, ·)`, then `u ≤ v` on
`[0, T] × E`. Two such viscosity solutions with the same initial values therefore agree.

The Hamiltonian depends on the gradient alone and is only assumed continuous; it need not be
convex or Lipschitz.

## Main statements

* `TauCeti.le_of_isViscositySubsolution_evolutionEquation_of_uniformContinuousOn`: the comparison
  principle.
* `TauCeti.eqOn_of_isViscositySolution_evolutionEquation_of_uniformContinuousOn`: uniqueness for
  the Cauchy problem in this class.

## Proof

Suppose `u(t₀, x₀) > v(t₀, x₀)` with `t₀ < T`, and choose a horizon `T'` with `t₀ < T' < T`.
Maximize
`u(t, x) - v(s, y) - Q(t - s, x - y) / (2ε) - α (Q(t, x) + Q(s, y)) - a / (T' - t) - a / (T' - s)`
over a compact set, where `Q(t, x) = t² + ‖x‖²`. The reciprocal barriers keep the maximizing pair
`((t, x), (s, y))` away from the horizon, the localization `α Q` keeps it in a ball, and the
initial ordering with uniform continuity keeps it away from `t = 0` and `s = 0`
(`TauCeti.exists_isLocalMax_doublingPenalty`). Doubling the variables
(`TauCeti.IsViscositySubsolution.doubling`) at that pair gives
`2α(t + s) + a / (T' - t)² + a / (T' - s)² ≤ H(p - 2αy) - H(p + 2αx)` with
`p = (x - y) / ε`. The left side is at least `a / T'²`. The penalty bounds `‖p‖` once `ε` is fixed,
so choosing `α` small makes the right side small by uniform continuity of `H` on a ball, a
contradiction. Continuity then extends `u ≤ v` from `[0, T) × E` to `t = T`.

This is Evans, §10.2, Theorem 1, in comparison form and for a Hamiltonian of the gradient alone,
which need only be continuous. Evans uses a single parameter for the doubling and the
localization and the Lipschitz condition (3) on `H`; with two parameters chosen in order,
continuity of `H` suffices. The reciprocal barriers come from the proof of his Lemma on extrema
at a terminal time and replace his time penalty `λ(t + s)`.

## Provenance

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`, files
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/`
`{InitialComparison,LocalizedMaximum,QuadraticBarrier}.lean`,
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/FiniteHorizon/Autonomous.lean` and
`PDE/Analysis/Metric/QuadraticPenalty.lean`, Apache-2.0, rewritten for the time-first space-time
`ℝ × E` and the first-order viscosity predicates of `TauCeti.Analysis.PDE.Viscosity.Basic`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.2, Lemma (extrema at a
  terminal time), Theorem 1 and its proof.
* M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton–Jacobi equations*, Trans.
  Amer. Math. Soc. 277 (1983), 1–42.
-/

public section

namespace TauCeti

open Set Function Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The smooth quadratic and the doubling penalty -/

/-- The smooth quadratic `t² + ‖x‖²` on `ℝ × E`. The product norm of `ℝ × E` is a maximum, so its
square is not smooth. -/
private noncomputable def sqSize (z : ℝ × E) : ℝ := z.1 ^ 2 + ‖z.2‖ ^ 2

private theorem sqSize_nonneg (z : ℝ × E) : 0 ≤ sqSize z := by unfold sqSize; positivity

private theorem norm_snd_sq_le_sqSize (z : ℝ × E) : ‖z.2‖ ^ 2 ≤ sqSize z :=
  le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_sq_le_sqSize (z : ℝ × E) : ‖z‖ ^ 2 ≤ sqSize z := by
  rw [Prod.norm_def, sqSize, ← sq_abs z.1, ← Real.norm_eq_abs]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

private theorem continuous_sqSize : Continuous (sqSize (E := E)) := by
  unfold sqSize; fun_prop

/-- The doubling penalty: separation `Q(z - w) / (2ε)`, localization `α (Q z + Q w)`, and
reciprocal barriers at the horizon `T`. -/
private noncomputable def doublingPenalty (ε α a T : ℝ) (z w : ℝ × E) : ℝ :=
  sqSize (z - w) / (2 * ε) + α * (sqSize z + sqSize w) + a / (T - z.1) + a / (T - w.1)

private theorem doublingPenalty_comm (ε α a T : ℝ) (z w : ℝ × E) :
    doublingPenalty ε α a T z w = doublingPenalty ε α a T w z := by
  have h : sqSize (z - w) = sqSize (w - z) := by
    simp only [sqSize, Prod.fst_sub, Prod.snd_sub, norm_sub_rev z.2 w.2]
    ring
  simp only [doublingPenalty, h]
  ring

/-! ### An interior maximum of the penalized difference -/

/-- A quadratic separation penalty transfers the initial ordering of uniformly continuous functions
with bounded difference to pairs with one point at time `0`, up to any positive error, for all
small doubling scales. -/
private theorem exists_initial_penalty_le {T M : ℝ} {u v : ℝ × E → ℝ}
    (hu : UniformContinuousOn u (Icc 0 T ×ˢ univ)) (hv : UniformContinuousOn v (Icc 0 T ×ˢ univ))
    (hM : 0 < M) (hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      u z - v w < M)
    (h₀ : ∀ x, u (0, x) ≤ v (0, x)) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      z.1 = 0 ∨ w.1 = 0 → u z - v w - dist z w ^ 2 / (2 * ε) ≤ η := by
  obtain ⟨du, hdu, huclose⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨dv, hdv, hvclose⟩ := Metric.uniformContinuousOn_iff.mp hv η hη
  have hd : 0 < min du dv := lt_min hdu hdv
  refine ⟨min du dv ^ 2 / (2 * M), by positivity, fun ε hε z hz w hw h0 ↦ ?_⟩
  have hε0 := hε.1
  have hpen : 0 ≤ dist z w ^ 2 / (2 * ε) := by positivity
  by_cases hclose : dist z w < min du dv
  · rcases h0 with hz0 | hw0
    · have hv' := (abs_lt.mp (hvclose z hz w hw (hclose.trans_le (min_le_right _ _)))).2
      have hz := h₀ z.2
      rw [← hz0] at hz
      linarith
    · have hu' := (abs_lt.mp (huclose z hz w hw (hclose.trans_le (min_le_left _ _)))).2
      have hw := h₀ w.2
      rw [← hw0] at hw
      linarith
  · have hsq : min du dv ^ 2 ≤ dist z w ^ 2 := pow_le_pow_left₀ hd.le (not_lt.mp hclose) 2
    have hsmall := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hε.2
    have hlarge : M ≤ dist z w ^ 2 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [hbound z hz w hw]

/-- A positive value of the penalized difference at a diagonal point of the compact set
`K = [0, S] × E ∩ closedBall 0 R` forces its maximum over `K × K` into the interior of `K × K`,
away from the initial time, when the reciprocal barrier and the localization exceed the bound `M`
on `u - v` and the initial ordering holds up to the separation penalty. -/
private theorem exists_isLocalMax_doublingPenalty [ProperSpace E] {u v : ℝ × E → ℝ}
    {ε α a T S R M η : ℝ} (hε : 0 < ε) (hα : 0 < α) (ha : 0 < a) (hST : S < T) (hη : 0 ≤ η)
    (hterminal : M ≤ a / (T - S)) (hR : M < α * R ^ 2)
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E), u z - v w < M)
    (hinitial : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      z.1 = 0 ∨ w.1 = 0 → u z - v w - dist z w ^ 2 / (2 * ε) ≤ η)
    {z₀ : ℝ × E} (hz₀ : z₀ ∈ Icc 0 S ×ˢ univ ∩ closedBall 0 R)
    (hwit : η < u z₀ - v z₀ - doublingPenalty ε α a T z₀ z₀) :
    ∃ z w : ℝ × E, (0 < z.1 ∧ z.1 ≤ S) ∧ (0 < w.1 ∧ w.1 ≤ S) ∧ sqSize (z - w) / (2 * ε) < M ∧
      α * sqSize z < M ∧ α * sqSize w < M ∧
      IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦
        u q.1 - v q.2 - doublingPenalty ε α a T q.1 q.2) (z, w) := by
  set K : Set (ℝ × E) := Icc 0 S ×ˢ univ ∩ closedBall 0 R
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hz₀.2)
  have hKT {x : ℝ × E} (hx : x ∈ K) : x ∈ Icc 0 T ×ˢ (univ : Set E) :=
    ⟨⟨hx.1.1.1, hx.1.1.2.trans hST.le⟩, trivial⟩
  have hden {x : ℝ × E} (hx : x ∈ K) : 0 < T - x.1 := sub_pos.mpr (hx.1.1.2.trans_lt hST)
  have hK : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_univ).inter isClosed_closedBall) inter_subset_right
  have hFc : ContinuousOn (fun q : (ℝ × E) × (ℝ × E) ↦
      u q.1 - v q.2 - doublingPenalty ε α a T q.1 q.2) (K ×ˢ K) := by
    refine ((hu.comp continuous_fst.continuousOn fun q (hq : q ∈ K ×ˢ K) ↦ hKT hq.1).sub
      (hv.comp continuous_snd.continuousOn fun q (hq : q ∈ K ×ˢ K) ↦ hKT hq.2)).sub ?_
    have := continuous_sqSize (E := E)
    unfold doublingPenalty
    fun_prop (disch := intro q hq; first | exact (hden hq.1).ne' | exact (hden hq.2).ne')
  obtain ⟨⟨z, w⟩, ⟨hzK, hwK⟩, hmax⟩ := (hK.prod hK).exists_isMaxOn ⟨(z₀, z₀), hz₀, hz₀⟩ hFc
  have hgap : η < u z - v w - doublingPenalty ε α a T z w :=
    hwit.trans_le (hmax (show (z₀, z₀) ∈ K ×ˢ K from ⟨hz₀, hz₀⟩))
  simp only [doublingPenalty] at hgap
  have hsep : 0 ≤ sqSize (z - w) / (2 * ε) := div_nonneg (sqSize_nonneg _) (by positivity)
  have hzl := mul_nonneg hα.le (sqSize_nonneg z)
  have hwl := mul_nonneg hα.le (sqSize_nonneg w)
  have hzb := div_pos ha (hden hzK)
  have hwb := div_pos ha (hden hwK)
  have huv := hbound z (hKT hzK) w (hKT hwK)
  obtain ⟨hz0, hw0⟩ : z.1 ≠ 0 ∧ w.1 ≠ 0 := not_or.mp fun h0 ↦ by
    have h1 := hinitial z (hKT hzK) w (hKT hwK) h0
    have h2 : dist z w ^ 2 / (2 * ε) ≤ sqSize (z - w) / (2 * ε) := by
      gcongr; rw [dist_eq_norm]; exact norm_sq_le_sqSize _
    linarith
  have hnhds {x : ℝ × E} (hx : x ∈ K) (hx0 : x.1 ≠ 0) (hxS : a / (T - x.1) < M)
      (hxR : α * sqSize x < M) : K ∈ 𝓝 x := by
    refine inter_mem (prod_mem_nhds (Icc_mem_nhds (hx.1.1.1.lt_of_ne' hx0)
      (hx.1.1.2.lt_of_ne fun h ↦ hterminal.not_gt (h ▸ hxS))) univ_mem)
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 ?_))
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left (norm_sq_le_sqSize x) hα.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 h 2) hα.le]
  exact ⟨z, w, ⟨hzK.1.1.1.lt_of_ne' hz0, hzK.1.1.2⟩, ⟨hwK.1.1.1.lt_of_ne' hw0, hwK.1.1.2⟩,
    by linarith, by linarith, by linarith, hmax.isLocalMax (prod_mem_nhds
      (hnhds hzK hz0 (by linarith) (by linarith)) (hnhds hwK hw0 (by linarith) (by linarith)))⟩

/-- For uniformly continuous `u`, `v` with `u - v < M` on `[0, T] × E`, ordered at time `0`, a
point `z₀` with `u(z₀) > v(z₀)` and `z₀.1 < T` gives a barrier `a`, an end time `S < T` and a
doubling scale `ε₀` such that, for every positive tolerance `r`, some localization `α` that is
small with respect to `r` puts a local maximum of the penalized difference in `(0, S] × E`, for
every doubling scale below `ε₀`. -/
private theorem exists_localized_maximum [ProperSpace E] {u v : ℝ × E → ℝ} {T M : ℝ}
    (hu : UniformContinuousOn u (Icc 0 T ×ˢ univ)) (hv : UniformContinuousOn v (Icc 0 T ×ˢ univ))
    (hM : 0 < M)
    (hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E), u z - v w < M)
    (h₀ : ∀ x, u (0, x) ≤ v (0, x)) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1) (hz₀T : z₀.1 < T)
    (hgap : 0 < u z₀ - v z₀) :
    ∃ a > 0, ∃ S < T, ∃ ε₀ > 0, ∀ r > 0, ∃ α > 0, α < r ^ 2 / (16 * (M + 1)) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ z w : ℝ × E, (0 < z.1 ∧ z.1 ≤ S) ∧ (0 < w.1 ∧ w.1 ≤ S) ∧
        sqSize (z - w) / (2 * ε) < M ∧ α * sqSize z < M ∧ α * sqSize w < M ∧
        IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦
          u q.1 - v q.2 - doublingPenalty ε α a T q.1 q.2) (z, w) := by
  set d := u z₀ - v z₀
  have hz₀slab : z₀ ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨⟨hz₀, hz₀T.le⟩, trivial⟩
  have hdM : d < M := hbound z₀ hz₀slab z₀ hz₀slab
  have htime : 0 < T - z₀.1 := sub_pos.mpr hz₀T
  set a := d * (T - z₀.1) / 16
  have ha : 0 < a := by positivity
  set S := T - a / (M + 1)
  have hST : S < T := sub_lt_self T (by positivity)
  have hz₀S : z₀.1 ≤ S := by
    have : a / (M + 1) ≤ T - z₀.1 := by
      rw [div_le_iff₀ (by positivity), show a = d * (T - z₀.1) / 16 from rfl]
      nlinarith [mul_lt_mul_of_pos_right hdM htime]
    linarith
  have hterminal : M ≤ a / (T - S) := by
    rw [show T - S = a / (M + 1) by ring, div_div_cancel₀ ha.ne']; linarith
  obtain ⟨ε₀, hε₀, hinitial⟩ := exists_initial_penalty_le hu hv hM hbound h₀
    (show 0 < d / 4 by positivity)
  refine ⟨a, ha, S, hST, ε₀, hε₀, fun r hr ↦ ?_⟩
  obtain ⟨α, hα, hαs⟩ := exists_between (show (0 : ℝ) < min (r ^ 2 / (16 * (M + 1)))
    (d / (16 * (sqSize z₀ + 1))) by have := sqSize_nonneg z₀; positivity)
  have hαz : α * sqSize z₀ < d / 16 := by
    have h := (lt_div_iff₀ (by have := sqSize_nonneg z₀; positivity)).mp
      (hαs.trans_le (min_le_right _ _))
    nlinarith [sqSize_nonneg z₀]
  set R := max (‖z₀‖ + 1) ((M + 1) / α + 1)
  have hR1 : 1 ≤ R := le_max_of_le_left (by linarith [norm_nonneg z₀])
  have hRα : M + 1 ≤ α * R := by
    rw [← div_le_iff₀' hα]; linarith [le_max_right (‖z₀‖ + 1) ((M + 1) / α + 1)]
  have hR : M < α * R ^ 2 := by nlinarith
  have hz₀R : ‖z₀‖ ≤ R := by linarith [le_max_left (‖z₀‖ + 1) ((M + 1) / α + 1)]
  refine ⟨α, hα, hαs.trans_le (min_le_left _ _), fun ε hε ↦ ?_⟩
  refine exists_isLocalMax_doublingPenalty hε.1 hα ha hST (by positivity) hterminal hR
    hu.continuousOn hv.continuousOn hbound (hinitial ε hε)
    ⟨⟨⟨hz₀, hz₀S⟩, trivial⟩, mem_closedBall_zero_iff.2 hz₀R⟩ ?_
  have hbar : a / (T - z₀.1) = d / 16 := by
    rw [div_eq_iff htime.ne']; ring
  simp only [doublingPenalty, sub_self, hbar]
  have : sqSize (0 : ℝ × E) = 0 := by simp [sqSize]
  rw [this, zero_div]
  linarith

/-! ### Derivatives of the penalty -/

variable [InnerProductSpace ℝ E]

/-- A localization that is small with respect to `r` moves the spatial momentum by less
than `r / 2`. -/
private theorem norm_smul_snd_lt {α M r : ℝ} {z : ℝ × E} (hα : 0 < α) (hM : 0 < M) (hr : 0 < r)
    (hαr : α < r ^ 2 / (16 * (M + 1))) (hz : α * sqSize z < M) : ‖(2 * α) • z.2‖ < r / 2 := by
  have hb : α * ‖z.2‖ ^ 2 < M :=
    (mul_le_mul_of_nonneg_left (norm_snd_sq_le_sqSize z) hα.le).trans_lt hz
  have hs := (lt_div_iff₀ (show 0 < 16 * (M + 1) by positivity)).mp hαr
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hb (show 0 < 4 * α by positivity)]

/-- The penalty bounds the common spatial momentum `(x - y) / ε` at a maximizing pair. -/
private theorem norm_inv_smul_sub_lt {ε M : ℝ} {z w : ℝ × E} (hε : 0 < ε)
    (hzw : sqSize (z - w) / (2 * ε) < M) : ‖ε⁻¹ • (z.2 - w.2)‖ < (2 * ε * M + 1) / ε := by
  have h1 := (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp hzw
  have h2 : ‖z.2 - w.2‖ ^ 2 ≤ sqSize (z - w) := norm_snd_sq_le_sqSize (z - w)
  have h3 : ‖z.2 - w.2‖ < 2 * ε * M + 1 := by
    nlinarith [sq_nonneg (‖z.2 - w.2‖ - 1), norm_nonneg (z.2 - w.2)]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div]
  exact div_lt_div_of_pos_right h3 hε

/-- The derivative of `sqSize` at `z`: `(s, h) ↦ 2 z₁ s + 2 ⟪z₂, h⟫`. -/
private noncomputable def sqSizeDeriv (z : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ E + (2 : ℝ) • (innerSL ℝ z.2).comp
    (ContinuousLinearMap.snd ℝ ℝ E)

private theorem hasFDerivAt_sqSize (z : ℝ × E) : HasFDerivAt sqSize (sqSizeDeriv z) z := by
  have h1 := (hasDerivAt_pow 2 z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  refine (h1.add h2).congr_fderiv ?_
  ext x <;> simp [sqSizeDeriv]

private theorem contDiff_sqSize : ContDiff ℝ 1 (sqSize (E := E)) :=
  (contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)

private theorem contDiffAt_doublingPenalty {ε α a T : ℝ} {z w : ℝ × E} (hz : T - z.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun x ↦ doublingPenalty ε α a T x w) z := by
  have hQ := (contDiff_sqSize (E := E)).contDiffAt (x := z)
  have hQw := (contDiff_sqSize (E := E)).contDiffAt (x := z - w)
  unfold doublingPenalty
  have : ContDiffAt ℝ 1 (fun x : ℝ × E ↦ T - x.1) z := by fun_prop
  refine ((((hQw.comp z (contDiffAt_id.sub contDiffAt_const)).div_const _).add
    (contDiffAt_const.mul (hQ.add contDiffAt_const))).add
      (contDiffAt_const.div this hz)).add contDiffAt_const

/-- The derivative of the doubling penalty in its first argument. -/
private noncomputable def doublingPenaltyDeriv (ε α a T : ℝ) (z w : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  (2 * ε)⁻¹ • sqSizeDeriv (z - w) + α • sqSizeDeriv z +
    (a / (T - z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ E

private theorem hasFDerivAt_doublingPenalty {ε α a T : ℝ} {z w : ℝ × E} (hz : T - z.1 ≠ 0) :
    HasFDerivAt (fun x ↦ doublingPenalty ε α a T x w) (doublingPenaltyDeriv ε α a T z w) z := by
  have hsep : HasFDerivAt (fun x : ℝ × E ↦ sqSize (x - w) / (2 * ε))
      ((2 * ε)⁻¹ • sqSizeDeriv (z - w)) z := by
    have h := HasFDerivAt.mul_const
      ((hasFDerivAt_sqSize (z - w)).comp z ((hasFDerivAt_id z).sub_const w)) (2 * ε)⁻¹
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · ext x <;> simp [mul_comm]
    · simp [div_eq_mul_inv]
  have hloc : HasFDerivAt (fun x : ℝ × E ↦ α * (sqSize x + sqSize w)) (α • sqSizeDeriv z) z := by
    exact ((hasFDerivAt_sqSize z).add_const (sqSize w)).const_mul α
  have hbar : HasFDerivAt (fun x : ℝ × E ↦ a / (T - x.1))
      ((a / (T - z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ E) z := by
    have h := (((hasDerivAt_id z.1).const_sub T).inv hz).const_mul a
    have h' := h.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · ext x <;> simp; field_simp
    · simp [div_eq_mul_inv]
  exact ((hsep.add hloc).add hbar).add_const _

private theorem doublingPenaltyDeriv_time (ε α a T : ℝ) (z w : ℝ × E) (hε : ε ≠ 0) :
    doublingPenaltyDeriv ε α a T z w (1, 0) =
      (z.1 - w.1) / ε + 2 * α * z.1 + a / (T - z.1) ^ 2 := by
  simp only [doublingPenaltyDeriv, sqSizeDeriv]
  simp
  field_simp

variable [CompleteSpace E]

private theorem doublingPenaltyDeriv_comp_inr (ε α a T : ℝ) (z w : ℝ × E) (hε : ε ≠ 0) :
    doublingPenaltyDeriv ε α a T z w ∘L ContinuousLinearMap.inr ℝ ℝ E =
      InnerProductSpace.toDual ℝ E (ε⁻¹ • (z.2 - w.2) + (2 * α) • z.2) := by
  ext h
  simp only [doublingPenaltyDeriv, sqSizeDeriv]
  simp
  field_simp

/-- At a local maximum of the penalized difference, the viscosity inequalities of a subsolution
and a supersolution of `∂ₜu + H(∇u) = 0` combine into a bound on the barrier terms by a difference
of values of `H`. -/
private theorem doubling_contact {H : E → ℝ} {Ω : Set (ℝ × E)} {u v : ℝ × E → ℝ}
    (hu : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) Ω u)
    (hv : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) Ω v)
    {ε α a T : ℝ} {z w : ℝ × E} (hz : z ∈ Ω) (hw : w ∈ Ω) (hε : ε ≠ 0) (hzT : T - z.1 ≠ 0)
    (hwT : T - w.1 ≠ 0)
    (hmax : IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦
      u q.1 - v q.2 - doublingPenalty ε α a T q.1 q.2) (z, w)) :
    2 * α * (z.1 + w.1) + a / (T - z.1) ^ 2 + a / (T - w.1) ^ 2 ≤
      H (ε⁻¹ • (z.2 - w.2) - (2 * α) • w.2) - H (ε⁻¹ • (z.2 - w.2) + (2 * α) • z.2) := by
  have hdz := hasFDerivAt_doublingPenalty (ε := ε) (α := α) (a := a) (w := w) hzT
  have hdw := hasFDerivAt_doublingPenalty (ε := ε) (α := α) (a := a) (w := z) hwT
  have hswap : doublingPenalty ε α a T z = fun y ↦ doublingPenalty ε α a T y z :=
    funext fun y ↦ doublingPenalty_comm ε α a T z y
  have hΨw : ContDiffAt ℝ 1 (doublingPenalty ε α a T z) w := by
    rw [hswap]; exact contDiffAt_doublingPenalty hwT
  obtain ⟨hsub, hsup⟩ := hu.doubling hv hz hw (contDiffAt_doublingPenalty hzT) hΨw hmax
  rw [hdz.fderiv, evolutionEquation_of_comp_inr_eq
    (doublingPenaltyDeriv_comp_inr ε α a T z w hε), doublingPenaltyDeriv_time _ _ _ _ _ _ hε]
    at hsub
  have hD : (-doublingPenaltyDeriv ε α a T w z) ∘L ContinuousLinearMap.inr ℝ ℝ E =
      InnerProductSpace.toDual ℝ E (ε⁻¹ • (z.2 - w.2) - (2 * α) • w.2) := by
    rw [ContinuousLinearMap.neg_comp, doublingPenaltyDeriv_comp_inr _ _ _ _ _ _ hε, ← map_neg]
    congr 1
    module
  rw [hswap, hdw.fderiv, evolutionEquation_of_comp_inr_eq hD] at hsup
  have ht : (-doublingPenaltyDeriv ε α a T w z) (1, 0) =
      (z.1 - w.1) / ε - 2 * α * w.1 - a / (T - w.1) ^ 2 := by
    change -doublingPenaltyDeriv ε α a T w z (1, 0) = _
    rw [doublingPenaltyDeriv_time _ _ _ _ _ _ hε]
    ring
  rw [ht] at hsup
  linarith

/-- The comparison principle before the horizon, for the joint functions on `ℝ × E`. -/
private theorem le_of_lt_horizon [FiniteDimensional ℝ E] {H : E → ℝ} (hH : Continuous H)
    {T₀ M : ℝ} {u v : ℝ × E → ℝ}
    (hsub : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T₀ ×ˢ univ) u)
    (hsup : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T₀ ×ˢ univ) v)
    (hu : UniformContinuousOn u (Icc 0 T₀ ×ˢ univ))
    (hv : UniformContinuousOn v (Icc 0 T₀ ×ˢ univ)) (hM : 0 < M)
    (hbound : ∀ z ∈ Icc 0 T₀ ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T₀ ×ˢ (univ : Set E), u z - v w < M)
    (h₀ : ∀ x, u (0, x) ≤ v (0, x)) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1) (hz₀T : z₀.1 < T₀) :
    u z₀ ≤ v z₀ := by
  by_contra! hlt
  obtain ⟨T, hz₀T', hTT₀⟩ := exists_between hz₀T
  have hslab : Icc 0 T ×ˢ (univ : Set E) ⊆ Icc 0 T₀ ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hTT₀.le) subset_rfl
  obtain ⟨a, ha, S, hST, ε₀, hε₀, hloc⟩ := exists_localized_maximum (hu.mono hslab)
    (hv.mono hslab) hM (fun z hz w hw ↦ hbound z (hslab hz) w (hslab hw)) h₀ hz₀ hz₀T'
    (sub_pos.mpr hlt)
  have hT : 0 < T := hz₀.trans_lt hz₀T'
  set ε := ε₀ / 2
  have hε : ε ∈ Ioo 0 ε₀ := ⟨by positivity, by simp only [ε]; linarith⟩
  set B := (2 * ε * M + 1) / ε + 1
  obtain ⟨δ, hδ, hHδ⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 : E) B)
    |>.uniformContinuousOn_of_continuous hH.continuousOn) (a / T ^ 2) (by positivity)
  obtain ⟨α, hα, hαr, hmax⟩ := hloc (min δ 1) (lt_min hδ one_pos)
  obtain ⟨z, w, ⟨hz0, hzS⟩, ⟨hw0, hwS⟩, hzw, hz, hw, hlocal⟩ := hmax ε hε
  have hdz : 0 < T - z.1 := by linarith
  have hdw : 0 < T - w.1 := by linarith
  have hcontact := doubling_contact hsub hsup ⟨⟨hz0, by linarith⟩, trivial⟩
    ⟨⟨hw0, by linarith⟩, trivial⟩ hε.1.ne' hdz.ne' hdw.ne' hlocal
  have hp := norm_inv_smul_sub_lt hε.1 hzw
  have hgz := norm_smul_snd_lt hα hM (lt_min hδ one_pos) hαr hz
  have hgw := norm_smul_snd_lt hα hM (lt_min hδ one_pos) hαr hw
  have hδ1 := min_le_left δ 1
  have h1 := min_le_right δ 1
  set p := ε⁻¹ • (z.2 - w.2)
  have hp₁ : p - (2 * α) • w.2 ∈ closedBall (0 : E) B := by
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_le p ((2 * α) • w.2)]
  have hp₂ : p + (2 * α) • z.2 ∈ closedBall (0 : E) B := by
    rw [mem_closedBall_zero_iff]; linarith [norm_add_le p ((2 * α) • z.2)]
  have hdist : dist (p - (2 * α) • w.2) (p + (2 * α) • z.2) < δ := by
    rw [dist_eq_norm, show p - (2 * α) • w.2 - (p + (2 * α) • z.2) =
      -((2 * α) • w.2 + (2 * α) • z.2) by abel, norm_neg]
    linarith [norm_add_le ((2 * α) • w.2) ((2 * α) • z.2)]
  have hHc := hHδ _ hp₁ _ hp₂ hdist
  rw [Real.dist_eq] at hHc
  have htime : a / T ^ 2 ≤ a / (T - z.1) ^ 2 :=
    div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ hdz.le (by linarith) 2)
  have : 0 ≤ 2 * α * (z.1 + w.1) := by positivity
  have : 0 ≤ a / (T - w.1) ^ 2 := by positivity
  linarith [(abs_lt.mp hHc).2]

/-- **Comparison for `∂ₜu + H(∇u) = 0`** (Evans, §10.2, Theorem 1, for a Hamiltonian of the
gradient alone). Let `H : E → ℝ` be continuous on a finite-dimensional real inner product space. If
`u` is a viscosity subsolution and `v` a viscosity supersolution of `∂ₜu + H(∇u) = 0` in
`(0, T) × E`, both bounded and uniformly continuous on `[0, T] × E`, and `u(0, ·) ≤ v(0, ·)`, then
`u ≤ v` on `[0, T] × E`. -/
theorem le_of_isViscositySubsolution_evolutionEquation_of_uniformContinuousOn
    [FiniteDimensional ℝ E] {H : E → ℝ} (hH : Continuous H) {T : ℝ} {u v : ℝ → E → ℝ}
    (hu : UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : UniformContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hub : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ C) (hvb : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ C)
    (hsub : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ)
      (uncurry u))
    (hsup : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ)
      (uncurry v))
    (h₀ : ∀ x, u 0 x ≤ v 0 x) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  intro t ht x
  obtain ⟨Cu, hCu⟩ := hub
  obtain ⟨Cv, hCv⟩ := hvb
  have hM : 0 < Cu + Cv + 1 := by
    linarith [(abs_nonneg _).trans (hCu t ht x), (abs_nonneg _).trans (hCv t ht x)]
  have hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      uncurry u z - uncurry v w < Cu + Cv + 1 := fun z hz w hw ↦ by
    change u z.1 z.2 - v w.1 w.2 < _
    linarith [(abs_le.mp (hCu z.1 hz.1 z.2)).2, (abs_le.mp (hCv w.1 hw.1 w.2)).1]
  have hlt : ∀ z ∈ Ico 0 T ×ˢ (univ : Set E), uncurry u z ≤ uncurry v z := fun z hz ↦
    le_of_lt_horizon hH hsub hsup hu hv hM hbound h₀ hz.1.1 hz.1.2
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hlt (t, x) ⟨⟨ht.1, htT⟩, trivial⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0]; exact h₀ x
  have hcl : closure (Ico 0 t ×ˢ (univ : Set E)) = Icc 0 t ×ˢ univ := by
    rw [closure_prod_eq, closure_Ico hpos.ne, closure_univ]
  exact le_on_closure hlt (hcl ▸ hu.continuousOn) (hcl ▸ hv.continuousOn)
    (hcl ▸ ⟨ht, trivial⟩ : (t, x) ∈ closure (Ico 0 t ×ˢ (univ : Set E)))

/-- **Uniqueness for the Cauchy problem for `∂ₜu + H(∇u) = 0`** among viscosity solutions that are
bounded and uniformly continuous on `[0, T] × E`, for a continuous Hamiltonian `H : E → ℝ`. -/
theorem eqOn_of_isViscositySolution_evolutionEquation_of_uniformContinuousOn
    [FiniteDimensional ℝ E] {H : E → ℝ} (hH : Continuous H) {T : ℝ} {u v : ℝ → E → ℝ}
    (hu : UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : UniformContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hub : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ C) (hvb : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ C)
    (husol : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ) (uncurry u))
    (hvsol : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ) (uncurry v))
    (h₀ : u 0 = v 0) : ∀ t ∈ Icc 0 T, u t = v t := fun t ht ↦ funext fun x ↦ le_antisymm
  (le_of_isViscositySubsolution_evolutionEquation_of_uniformContinuousOn hH hu hv hub hvb
    husol.toIsViscositySubsolution hvsol.toIsViscositySupersolution (fun x ↦ (congrFun h₀ x).le) t
      ht x)
  (le_of_isViscositySubsolution_evolutionEquation_of_uniformContinuousOn hH hv hu hvb hub
    hvsol.toIsViscositySubsolution husol.toIsViscositySupersolution (fun x ↦ (congrFun h₀ x).ge) t
      ht x)

end TauCeti
