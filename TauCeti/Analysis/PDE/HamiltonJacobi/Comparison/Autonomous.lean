/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.PDE.HamiltonJacobi.EvolutionEquation
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.PDE.Viscosity.Doubling
import TauCeti.Topology.MetricSpace.QuadraticPenalty

/-!
# Comparison for `∂ₜu + H(∇u) = 0` with bounded uniformly continuous solutions

Let `E` be a finite-dimensional real inner product space and `H : E → ℝ` continuous. If `u` is a
viscosity subsolution and `v` a viscosity supersolution of `∂ₜu + H(∇u) = 0` in `(0, T) × E`, both
uniformly continuous on `[0, T] × E`, with `u` bounded above and `v` bounded below on `[0, T] × E`,
and `u(0, ·) ≤ v(0, ·)`, then `u ≤ v` on `[0, T] × E`. Two bounded, uniformly continuous viscosity
solutions with the same initial values therefore agree.

The Hamiltonian depends on the gradient alone and is only assumed continuous; it need not be
convex or Lipschitz.

## Main statements

*
  `TauCeti.IsViscositySubsolution.le_of_isViscositySupersolution_evolutionEquation_of_uniformContinuousOn`:
  the comparison principle.
*
  `TauCeti.IsViscositySolution.eqOn_of_isViscositySolution_evolutionEquation_of_uniformContinuousOn`:
  uniqueness for the Cauchy problem in this class.

## Proof

Suppose `u(t₀, x₀) > v(t₀, x₀)` with `t₀ < T`, and choose a horizon `T'` with `t₀ < T' < T`.
Maximize
`u(t, x) - v(s, y) - Q(t - s, x - y) / (2ε) - α (Q(t, x) + Q(s, y)) - a / (T' - t) - a / (T' - s)`
over a compact set, where `Q(t, x) = t² + ‖x‖²`. The reciprocal barriers keep the maximizing pair
`((t, x), (s, y))` away from the horizon, the localization `α Q` keeps it in a ball, and the
initial ordering with uniform continuity keeps it away from `t = 0` and `s = 0`
(`TauCeti.exists_isLocalMax_doublingPenalty`). Doubling the variables
(`TauCeti.IsViscositySubsolution.le_zero_and_zero_le_of_isLocalMax`) at that pair gives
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
`{InitialComparison,LocalizedMaximum,QuadraticBarrier}.lean` and
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/FiniteHorizon/Autonomous.lean`, Apache-2.0, rewritten
for the time-first space-time `ℝ × E` and the first-order viscosity predicates of
`TauCeti.Analysis.PDE.Viscosity.Basic`.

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

/-! ### The doubling penalty -/

/-- The doubling penalty: separation `‖z - w‖₂² / (2ε)`, localization `α (‖z‖₂² + ‖w‖₂²)`, and
reciprocal barriers at the horizon `T`. -/
private noncomputable def doublingPenalty (ε α a T : ℝ) (z w : ℝ × E) : ℝ :=
  ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) +
    α * (‖WithLp.toLp 2 z‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2) +
    a / (T - z.1) + a / (T - w.1)

private theorem doublingPenalty_comm (ε α a T : ℝ) (z w : ℝ × E) :
    doublingPenalty ε α a T z w = doublingPenalty ε α a T w z := by
  have h : ‖WithLp.toLp 2 (z - w)‖ = ‖WithLp.toLp 2 (w - z)‖ := by
    rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
  simp only [doublingPenalty, h]
  ring

/-! ### An interior maximum of the penalized difference -/

/-- A positive value of the penalized difference at a diagonal point of the compact set
`K = [0, S] × E ∩ closedBall 0 R` forces its maximum over `K × K` into the interior of `K × K`,
away from the initial time, when the reciprocal barrier and the localization exceed `M`, we have
the uniform upper bound `u z - v w < M` for all `z, w ∈ [0, T] × E`, and the initial ordering holds
up to the separation penalty. -/
private theorem exists_isLocalMax_doublingPenalty [ProperSpace E] {u v : ℝ × E → ℝ}
    {ε α a T S R M η : ℝ} (hε : 0 < ε) (hα : 0 < α) (ha : 0 < a) (hST : S < T) (hη : 0 ≤ η)
    (hterminal : M ≤ a / (T - S)) (hR : M < α * R ^ 2)
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) (hv : ContinuousOn v (Icc 0 T ×ˢ univ))
    (hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E), u z - v w < M)
    (hinitial : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      z.1 = 0 ∨ w.1 = 0 → u z - v w - dist z w ^ 2 / (2 * ε) ≤ η)
    {z₀ : ℝ × E} (hz₀ : z₀ ∈ Icc 0 S ×ˢ univ ∩ closedBall 0 R)
    (hwit : η < u z₀ - v z₀ - doublingPenalty ε α a T z₀ z₀) :
    ∃ z w : ℝ × E, (0 < z.1 ∧ z.1 ≤ S) ∧ (0 < w.1 ∧ w.1 ≤ S) ∧
      ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) < M ∧
      α * ‖WithLp.toLp 2 z‖ ^ 2 < M ∧ α * ‖WithLp.toLp 2 w‖ ^ 2 < M ∧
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
    have := WithLp.prod_continuous_toLp 2 ℝ E
    unfold doublingPenalty
    fun_prop (disch := intro q hq; first | exact (hden hq.1).ne' | exact (hden hq.2).ne')
  obtain ⟨⟨z, w⟩, ⟨hzK, hwK⟩, hmax⟩ := (hK.prod hK).exists_isMaxOn ⟨(z₀, z₀), hz₀, hz₀⟩ hFc
  have hgap : η < u z - v w - doublingPenalty ε α a T z w :=
    hwit.trans_le (hmax (show (z₀, z₀) ∈ K ×ˢ K from ⟨hz₀, hz₀⟩))
  simp only [doublingPenalty] at hgap
  have hsep : 0 ≤ ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) := by positivity
  have hzl : 0 ≤ α * ‖WithLp.toLp 2 z‖ ^ 2 := by positivity
  have hwl : 0 ≤ α * ‖WithLp.toLp 2 w‖ ^ 2 := by positivity
  have hzb := div_pos ha (hden hzK)
  have hwb := div_pos ha (hden hwK)
  have huv := hbound z (hKT hzK) w (hKT hwK)
  have hnorm_le (x : ℝ × E) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
    rw [Prod.norm_def]
    exact max_le (WithLp.norm_fst_le ℝ (WithLp.toLp 2 x)) (WithLp.norm_snd_le ℝ (WithLp.toLp 2 x))
  obtain ⟨hz0, hw0⟩ : z.1 ≠ 0 ∧ w.1 ≠ 0 := not_or.mp fun h0 ↦ by
    have h1 := hinitial z (hKT hzK) w (hKT hwK) h0
    have h2 : dist z w ^ 2 / (2 * ε) ≤ ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) := by
      rw [dist_eq_norm]; gcongr; exact hnorm_le (z - w)
    linarith
  have hnhds {x : ℝ × E} (hx : x ∈ K) (hx0 : x.1 ≠ 0) (hxS : a / (T - x.1) < M)
      (hxR : α * ‖WithLp.toLp 2 x‖ ^ 2 < M) : K ∈ 𝓝 x := by
    refine inter_mem (prod_mem_nhds (Icc_mem_nhds (hx.1.1.1.lt_of_ne' hx0)
      (hx.1.1.2.lt_of_ne fun h ↦ hterminal.not_gt (h ▸ hxS))) univ_mem)
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 ?_))
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg x) (hnorm_le x) 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hα.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 h 2) hα.le]
  exact ⟨z, w, ⟨hzK.1.1.1.lt_of_ne' hz0, hzK.1.1.2⟩, ⟨hwK.1.1.1.lt_of_ne' hw0, hwK.1.1.2⟩,
    by linarith, by linarith, by linarith, hmax.isLocalMax (prod_mem_nhds
      (hnhds hzK hz0 (by linarith) (by linarith)) (hnhds hwK hw0 (by linarith) (by linarith)))⟩

/-- For uniformly continuous `u`, `v` satisfying the uniform upper bound `u z - v w < M` for all
`z, w ∈ [0, T] × E`, ordered at time `0`, a point `z₀` with `u(z₀) > v(z₀)` and `z₀.1 < T` gives a
barrier `a`, an end time `S < T` and a doubling scale `ε₀` such that, for every positive tolerance
`r`, some localization `α` that is small with respect to `r` puts a local maximum of the penalized
difference in `(0, S] × E`, for every doubling scale below `ε₀`. -/
private theorem exists_localized_maximum [ProperSpace E] {u v : ℝ × E → ℝ} {T M : ℝ}
    (hu : UniformContinuousOn u (Icc 0 T ×ˢ univ)) (hv : UniformContinuousOn v (Icc 0 T ×ˢ univ))
    (hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E), u z - v w < M)
    (h₀ : ∀ x, u (0, x) ≤ v (0, x)) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1) (hz₀T : z₀.1 < T)
    (hgap : 0 < u z₀ - v z₀) :
    ∃ a > 0, ∃ S < T, ∃ ε₀ > 0, ∀ r > 0, ∃ α > 0, α < r ^ 2 / (16 * (M + 1)) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ z w : ℝ × E, (0 < z.1 ∧ z.1 ≤ S) ∧ (0 < w.1 ∧ w.1 ≤ S) ∧
        ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) < M ∧
        α * ‖WithLp.toLp 2 z‖ ^ 2 < M ∧ α * ‖WithLp.toLp 2 w‖ ^ 2 < M ∧
        IsLocalMax (fun q : (ℝ × E) × (ℝ × E) ↦
          u q.1 - v q.2 - doublingPenalty ε α a T q.1 q.2) (z, w) := by
  set d := u z₀ - v z₀
  have hz₀slab : z₀ ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨⟨hz₀, hz₀T.le⟩, trivial⟩
  have hdM : d < M := hbound z₀ hz₀slab z₀ hz₀slab
  have hM : 0 < M := hgap.trans hdM
  have htime : 0 < T - z₀.1 := sub_pos.mpr hz₀T
  set a := d * (T - z₀.1) / 16
  have ha : 0 < a := by positivity
  set S := T - a / (M + 1)
  have hST : S < T := sub_lt_self T (by positivity)
  have hz₀S : z₀.1 ≤ S := by
    have : a / (M + 1) ≤ T - z₀.1 := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [a]
      nlinarith [mul_lt_mul_of_pos_right hdM htime]
    linarith
  have hterminal : M ≤ a / (T - S) := by
    rw [show T - S = a / (M + 1) by ring, div_div_cancel₀ ha.ne']; linarith
  obtain ⟨ε₀, hε₀, hinitial⟩ := hu.exists_sub_dist_sq_div_lt hv
    (fun z hz w hw ↦ (hbound z hz w hw).le) (t := {z : ℝ × E | z.1 = 0})
    (fun ⟨t, x⟩ h ↦ by simp only [mem_inter_iff, mem_ofPred_eq] at h; rw [h.2]; exact h₀ x)
    (show 0 < d / 4 by positivity)
  refine ⟨a, ha, S, hST, ε₀, hε₀, fun r hr ↦ ?_⟩
  obtain ⟨α, hα, hαs⟩ := exists_between (show (0 : ℝ) < min (r ^ 2 / (16 * (M + 1)))
    (d / (16 * (‖WithLp.toLp 2 z₀‖ ^ 2 + 1))) by positivity)
  have hαz : α * ‖WithLp.toLp 2 z₀‖ ^ 2 < d / 16 := by
    have h := (lt_div_iff₀ (by positivity)).mp (hαs.trans_le (min_le_right _ _))
    nlinarith [sq_nonneg ‖WithLp.toLp 2 z₀‖]
  set R := max (‖z₀‖ + 1) ((M + 1) / α + 1)
  have hR1 : 1 ≤ R := le_max_of_le_left (by linarith [norm_nonneg z₀])
  have hRα : M + 1 ≤ α * R := by
    rw [← div_le_iff₀' hα]; linarith [le_max_right (‖z₀‖ + 1) ((M + 1) / α + 1)]
  have hR : M < α * R ^ 2 := by nlinarith
  have hz₀R : ‖z₀‖ ≤ R := by linarith [le_max_left (‖z₀‖ + 1) ((M + 1) / α + 1)]
  refine ⟨α, hα, hαs.trans_le (min_le_left _ _), fun ε hε ↦ ?_⟩
  refine exists_isLocalMax_doublingPenalty hε.1 hα ha hST (by positivity) hterminal hR
    hu.continuousOn hv.continuousOn hbound
    (fun z hz w hw h0 ↦ (hinitial ε hε z hz w hw (by simpa only [mem_ofPred_eq] using h0)).le)
    ⟨⟨⟨hz₀, hz₀S⟩, trivial⟩, mem_closedBall_zero_iff.2 hz₀R⟩ ?_
  have hbar : a / (T - z₀.1) = d / 16 := by
    rw [div_eq_iff htime.ne']; ring
  simp only [doublingPenalty, sub_self, hbar]
  have : ‖WithLp.toLp 2 (0 : ℝ × E)‖ ^ 2 = 0 := by simp
  rw [this, zero_div]
  linarith

/-! ### Derivatives of the penalty -/

variable [InnerProductSpace ℝ E]

/-- A localization that is small with respect to `r` moves the spatial momentum by less
than `r / 2`. -/
private theorem norm_smul_snd_lt {α M r : ℝ} {z : ℝ × E} (hα : 0 < α) (hr : 0 < r)
    (hαr : α < r ^ 2 / (16 * (M + 1))) (hz : α * ‖WithLp.toLp 2 z‖ ^ 2 < M) :
    ‖(2 * α) • z.2‖ < r / 2 := by
  have hM : 0 < M := lt_of_le_of_lt (by positivity) hz
  have hsnd : ‖z.2‖ ^ 2 ≤ ‖WithLp.toLp 2 z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z.2) (WithLp.norm_snd_le ℝ (WithLp.toLp 2 z)) 2
  have hb : α * ‖z.2‖ ^ 2 < M := (mul_le_mul_of_nonneg_left hsnd hα.le).trans_lt hz
  have hs := (lt_div_iff₀ (show 0 < 16 * (M + 1) by positivity)).mp hαr
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hb (show 0 < 4 * α by positivity)]

/-- The penalty bounds the common spatial momentum `(x - y) / ε` at a maximizing pair. -/
private theorem norm_inv_smul_sub_lt {ε M : ℝ} {z w : ℝ × E} (hε : 0 < ε)
    (hzw : ‖WithLp.toLp 2 (z - w)‖ ^ 2 / (2 * ε) < M) :
    ‖ε⁻¹ • (z.2 - w.2)‖ < (2 * ε * M + 1) / ε := by
  have h1 := (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp hzw
  have h2 : ‖z.2 - w.2‖ ^ 2 ≤ ‖WithLp.toLp 2 (z - w)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg (z.2 - w.2)) (WithLp.norm_snd_le ℝ (WithLp.toLp 2 (z - w))) 2
  have h3 : ‖z.2 - w.2‖ < 2 * ε * M + 1 := by
    nlinarith [sq_nonneg (‖z.2 - w.2‖ - 1), norm_nonneg (z.2 - w.2)]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div]
  exact div_lt_div_of_pos_right h3 hε

private theorem contDiffAt_doublingPenalty {ε α a T : ℝ} {z w : ℝ × E} (hz : T - z.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun x ↦ doublingPenalty ε α a T x w) z := by
  have hL : ContDiff ℝ 1 (fun x : ℝ × E ↦ ‖WithLp.toLp 2 x‖ ^ 2) := by
    simpa only [WithLp.prodContinuousLinearEquiv_symm_apply] using
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.norm_sq ℝ
  have hQ := hL.contDiffAt (x := z)
  have hQw := hL.contDiffAt (x := z - w)
  unfold doublingPenalty
  have : ContDiffAt ℝ 1 (fun x : ℝ × E ↦ T - x.1) z := by fun_prop
  refine ((((hQw.comp z (contDiffAt_id.sub contDiffAt_const)).div_const _).add
    (contDiffAt_const.mul (hQ.add contDiffAt_const))).add
      (contDiffAt_const.div this hz)).add contDiffAt_const

/-- The derivative of the doubling penalty in its first argument. -/
private noncomputable def doublingPenaltyDeriv (ε α a T : ℝ) (z w : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  (2 * ε)⁻¹ • (2 • (innerSL ℝ (WithLp.toLp 2 (z - w))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm : ℝ × E →L[ℝ] WithLp 2 (ℝ × E))) +
  α • (2 • (innerSL ℝ (WithLp.toLp 2 z)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm : ℝ × E →L[ℝ] WithLp 2 (ℝ × E))) +
  (a / (T - z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ E

private theorem hasFDerivAt_doublingPenalty {ε α a T : ℝ} {z w : ℝ × E} (hz : T - z.1 ≠ 0) :
    HasFDerivAt (fun x ↦ doublingPenalty ε α a T x w) (doublingPenaltyDeriv ε α a T z w) z := by
  have hsq (p : ℝ × E) : HasFDerivAt (fun x : ℝ × E ↦ ‖WithLp.toLp 2 x‖ ^ 2)
      (2 • (innerSL ℝ (WithLp.toLp 2 p)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm : ℝ × E →L[ℝ] WithLp 2 (ℝ × E))) p := by
    simpa only [WithLp.prodContinuousLinearEquiv_symm_apply] using
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt (x := p)).norm_sq
  have hsep : HasFDerivAt (fun x : ℝ × E ↦ ‖WithLp.toLp 2 (x - w)‖ ^ 2 / (2 * ε))
      ((2 * ε)⁻¹ • (2 • (innerSL ℝ (WithLp.toLp 2 (z - w))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm : ℝ × E →L[ℝ] WithLp 2 (ℝ × E)))) z := by
    have h := HasFDerivAt.mul_const
      ((hsq (z - w)).comp z ((hasFDerivAt_id z).sub_const w)) (2 * ε)⁻¹
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · ext x <;> simp [mul_comm]
    · simp [div_eq_mul_inv]
  have hloc : HasFDerivAt (fun x : ℝ × E ↦ α * (‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2))
      (α • (2 • (innerSL ℝ (WithLp.toLp 2 z)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm : ℝ × E →L[ℝ] WithLp 2 (ℝ × E)))) z :=
    ((hsq z).add_const (‖WithLp.toLp 2 w‖ ^ 2)).const_mul α
  have hbar : HasFDerivAt (fun x : ℝ × E ↦ a / (T - x.1))
      ((a / (T - z.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ E) z := by
    have h := (((hasDerivAt_id z.1).const_sub T).inv hz).const_mul a
    have h' := h.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · ext x <;> simp; field_simp
    · simp [div_eq_mul_inv]
  exact ((hsep.add hloc).add hbar).add_const _

private theorem doublingPenaltyDeriv_time (ε α a T : ℝ) (z w : ℝ × E) :
    doublingPenaltyDeriv ε α a T z w (1, 0) =
      (z.1 - w.1) / ε + 2 * α * z.1 + a / (T - z.1) ^ 2 := by
  simp [doublingPenaltyDeriv, WithLp.prod_inner_apply, mul_inv_rev, div_eq_mul_inv]
  ring

section CompleteSpace

variable [CompleteSpace E]

private theorem doublingPenaltyDeriv_comp_inr (ε α a T : ℝ) (z w : ℝ × E) :
    doublingPenaltyDeriv ε α a T z w ∘L ContinuousLinearMap.inr ℝ ℝ E =
      InnerProductSpace.toDual ℝ E (ε⁻¹ • (z.2 - w.2) + (2 * α) • z.2) := by
  ext h
  simp [doublingPenaltyDeriv, WithLp.prod_inner_apply, mul_inv_rev]
  ring

/-- At a local maximum of the penalized difference, the viscosity inequalities of a subsolution
and a supersolution of `∂ₜu + H(∇u) = 0` combine into a bound on the barrier terms by a difference
of values of `H`. -/
private theorem doubling_contact {H : E → ℝ} {Ω : Set (ℝ × E)} {u v : ℝ × E → ℝ}
    (hu : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) Ω u)
    (hv : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) Ω v)
    {ε α a T : ℝ} {z w : ℝ × E} (hz : z ∈ Ω) (hw : w ∈ Ω) (hzT : T - z.1 ≠ 0)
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
  obtain ⟨hsub, hsup⟩ :=
    hu.le_zero_and_zero_le_of_isLocalMax hv hz hw (contDiffAt_doublingPenalty hzT) hΨw hmax
  rw [hdz.fderiv, evolutionEquation_of_comp_inr_eq
    (doublingPenaltyDeriv_comp_inr ε α a T z w), doublingPenaltyDeriv_time] at hsub
  have hD : (-doublingPenaltyDeriv ε α a T w z) ∘L ContinuousLinearMap.inr ℝ ℝ E =
      InnerProductSpace.toDual ℝ E (ε⁻¹ • (z.2 - w.2) - (2 * α) • w.2) := by
    rw [ContinuousLinearMap.neg_comp, doublingPenaltyDeriv_comp_inr, ← map_neg]
    congr 1
    module
  rw [hswap, hdw.fderiv, evolutionEquation_of_comp_inr_eq hD] at hsup
  have ht : (-doublingPenaltyDeriv ε α a T w z) (1, 0) =
      (z.1 - w.1) / ε - 2 * α * w.1 - a / (T - w.1) ^ 2 := by
    rw [neg_apply, doublingPenaltyDeriv_time]
    ring
  rw [ht] at hsup
  linarith

end CompleteSpace

/-- The comparison principle before the horizon, for the joint functions on `ℝ × E`. -/
private theorem le_of_lt_horizon [FiniteDimensional ℝ E] {H : E → ℝ} (hH : Continuous H)
    {T₀ M : ℝ} {u v : ℝ × E → ℝ}
    (hsub : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T₀ ×ˢ univ) u)
    (hsup : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T₀ ×ˢ univ) v)
    (hu : UniformContinuousOn u (Icc 0 T₀ ×ˢ univ))
    (hv : UniformContinuousOn v (Icc 0 T₀ ×ˢ univ))
    (hbound : ∀ z ∈ Icc 0 T₀ ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T₀ ×ˢ (univ : Set E), u z - v w < M)
    (h₀ : ∀ x, u (0, x) ≤ v (0, x)) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1) (hz₀T : z₀.1 < T₀) :
    u z₀ ≤ v z₀ := by
  by_contra! hlt
  obtain ⟨T, hz₀T', hTT₀⟩ := exists_between hz₀T
  have hslab : Icc 0 T ×ˢ (univ : Set E) ⊆ Icc 0 T₀ ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right hTT₀.le) subset_rfl
  obtain ⟨a, ha, S, hST, ε₀, hε₀, hloc⟩ := exists_localized_maximum (hu.mono hslab)
    (hv.mono hslab) (fun z hz w hw ↦ hbound z (hslab hz) w (hslab hw)) h₀ hz₀ hz₀T'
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
    ⟨⟨hw0, by linarith⟩, trivial⟩ hdz.ne' hdw.ne' hlocal
  have hp := norm_inv_smul_sub_lt hε.1 hzw
  have hgz := norm_smul_snd_lt hα (lt_min hδ one_pos) hαr hz
  have hgw := norm_smul_snd_lt hα (lt_min hδ one_pos) hαr hw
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

namespace IsViscositySubsolution

/-- **Comparison for `∂ₜu + H(∇u) = 0`** (Evans, §10.2, Theorem 1, for a Hamiltonian of the
gradient alone). Let `H : E → ℝ` be continuous on a finite-dimensional real inner product space. If
`u` is a viscosity subsolution and `v` a viscosity supersolution of `∂ₜu + H(∇u) = 0` in
`(0, T) × E`, both uniformly continuous on `[0, T] × E`, with `u` bounded above and `v` bounded
below on `[0, T] × E`, and `u(0, ·) ≤ v(0, ·)`, then `u ≤ v` on `[0, T] × E`. -/
theorem le_of_isViscositySupersolution_evolutionEquation_of_uniformContinuousOn
    [FiniteDimensional ℝ E] {H : E → ℝ} {T : ℝ} {u v : ℝ → E → ℝ}
    (hsub : IsViscositySubsolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ)
      (uncurry u))
    (hsup : IsViscositySupersolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ)
      (uncurry v))
    (hH : Continuous H)
    (hu : UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : UniformContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hub : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ C)
    (hvb : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, C ≤ v t x)
    (h₀ : ∀ x, u 0 x ≤ v 0 x) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  intro t ht x
  obtain ⟨Cu, hCu⟩ := hub
  obtain ⟨Cv, hCv⟩ := hvb
  have hbound : ∀ z ∈ Icc 0 T ×ˢ (univ : Set E), ∀ w ∈ Icc 0 T ×ˢ (univ : Set E),
      uncurry u z - uncurry v w < Cu - Cv + 1 := fun z hz w hw ↦ by
    simp only [uncurry_def]
    linarith [hCu z.1 hz.1 z.2, hCv w.1 hw.1 w.2]
  have hlt : ∀ z ∈ Ico 0 T ×ˢ (univ : Set E), uncurry u z ≤ uncurry v z := fun z hz ↦
    le_of_lt_horizon hH hsub hsup hu hv hbound h₀ hz.1.1 hz.1.2
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hlt (t, x) ⟨⟨ht.1, htT⟩, trivial⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0]; exact h₀ x
  have hcl : closure (Ico 0 t ×ˢ (univ : Set E)) = Icc 0 t ×ˢ univ := by
    rw [closure_prod_eq, closure_Ico hpos.ne, closure_univ]
  exact le_on_closure hlt (hcl ▸ hu.continuousOn) (hcl ▸ hv.continuousOn)
    (hcl ▸ ⟨ht, trivial⟩ : (t, x) ∈ closure (Ico 0 t ×ˢ (univ : Set E)))

end IsViscositySubsolution

namespace IsViscositySolution

/-- **Uniqueness for the Cauchy problem for `∂ₜu + H(∇u) = 0`** among viscosity solutions that are
bounded and uniformly continuous on `[0, T] × E`, for a continuous Hamiltonian `H : E → ℝ`. -/
theorem eqOn_of_isViscositySolution_evolutionEquation_of_uniformContinuousOn
    [FiniteDimensional ℝ E] {H : E → ℝ} {T : ℝ} {u v : ℝ → E → ℝ}
    (husol : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ) (uncurry u))
    (hvsol : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ) (uncurry v))
    (hH : Continuous H)
    (hu : UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (hv : UniformContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hub : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ C)
    (hvb : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ C)
    (h₀ : u 0 = v 0) : ∀ t ∈ Icc 0 T, u t = v t := by
  obtain ⟨Cu, hCu⟩ := hub
  obtain ⟨Cv, hCv⟩ := hvb
  have huSub := husol.toIsViscositySubsolution
  have hvSub := hvsol.toIsViscositySubsolution
  exact fun t ht ↦ funext fun x ↦ le_antisymm
    (huSub.le_of_isViscositySupersolution_evolutionEquation_of_uniformContinuousOn
      hvsol.toIsViscositySupersolution hH hu hv
      ⟨Cu, fun s hs y ↦ (abs_le.mp (hCu s hs y)).2⟩
      ⟨-Cv, fun s hs y ↦ (abs_le.mp (hCv s hs y)).1⟩
      (fun y ↦ (congrFun h₀ y).le) t ht x)
    (hvSub.le_of_isViscositySupersolution_evolutionEquation_of_uniformContinuousOn
      husol.toIsViscositySupersolution hH hv hu
      ⟨Cv, fun s hs y ↦ (abs_le.mp (hCv s hs y)).2⟩
      ⟨-Cu, fun s hs y ↦ (abs_le.mp (hCu s hs y)).1⟩
      (fun y ↦ (congrFun h₀ y).ge) t ht x)

end IsViscositySolution

end TauCeti
