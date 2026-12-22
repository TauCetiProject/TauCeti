/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Cauchy
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Function.PreciseRepresentative.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Morrey estimates for the local Sobolev class with Banach values

Let `Ω` be an open subset of a real normed space `E` of finite dimension `n` with an additive Haar
measure `μ`, let `F` be a real Banach space, and let `n < p ≤ ∞`. This file proves that a map
`u ∈ W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`) agrees almost everywhere on `Ω` with a continuous map,
which is Hölder continuous of exponent `α = 1 - n / p` on compact subsets of `Ω`, and Lipschitz on
them when `p = ∞`. The continuous map is the precise representative `u*` of `u`
(`TauCeti.MeasureTheory.preciseRepresentative`), the limit of the averages of `u` over shrinking
balls. The estimates on balls assume only that `u` has a weak derivative `Du` on `Ω`. The main
estimate is, for every ball `B(z, r) ⊆ Ω` and all `x, y ∈ B(z, r)`,

`‖u*(x) - u*(y)‖ ≤ C r ^ α ‖Du‖_{Lᵖ(B(z, r))}`,

with a constant `C` that depends on `E`, `μ` and `p` but not on `F`, `Ω` or `u`.

The proof applies Morrey's inequality for `C¹` maps
(`TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt`) to the mollifications of `u` on a slightly
smaller ball, and passes to the limit at the points where the mollifications converge, which are
almost all points. For `p = ∞` it is used at one finite exponent above `n`, together with Hölder's
inequality on the ball.

No compactness of bounded subsets of `F` is asserted: `TauCeti.Examples.ellTwoConst` is a sequence
of constant maps to `ℓ²`, bounded in `W^{1,p}` of every ball, with no convergent subsequence.

## Main declarations

* `TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le`: the interior Morrey estimate
  on balls.
* `TauCeti.HasWeakFDerivOn.exists_dist_preciseRepresentative_le`: the same estimate between two
  points `x` and `y` with `closedBall x (2 ‖x - y‖) ⊆ Ω`, in terms of `‖x - y‖ ^ α`.
* `TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_le`: the bound
  `‖u*(x)‖ ≤ C (r ^ (-n / p) ‖u‖_{Lᵖ(B(x, r))} + r ^ α ‖Du‖_{Lᵖ(B(x, r))})`.
* `TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_le_of_isCompact` and
  `TauCeti.HasWeakFDerivOn.exists_holderOnWith_preciseRepresentative_of_isCompact`: on a compact
  subset of `Ω`, the supremum and the `α`-Hölder constant of `u*` are bounded by the `W^{1,p}` norm
  of `u` on a larger compact subset of `Ω`, uniformly in `u`.
* `TauCeti.MemW1pLoc.continuousOn_preciseRepresentative` and
  `TauCeti.MemW1pLoc.exists_continuousOn_ae_eq`: the continuous representative.
* `TauCeti.MemW1pLoc.exists_holderOnWith_preciseRepresentative_of_isCompact` and
  `TauCeti.MemW1pLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact`: Hölder continuity
  on compact subsets, and Lipschitz continuity for `p = ∞`.
* `TauCeti.uniformCauchySeqOn_preciseRepresentative_of_tendsto_eLpNorm_sub` and
  `TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm`: for a sequence
  with weak derivatives bounded in `Lᵖ` on compact subsets of `Ω`, the `Lᵖ` Cauchy property or
  `Lᵖ` convergence on compact subsets makes the precise representatives uniformly Cauchy on compact
  subsets, or convergent locally uniformly. Nothing is assumed about the `Lᵖ` limit.
* `TauCeti.MemW1pLoc.tendstoLocallyUniformlyOn_preciseRepresentative`: convergence in `W^{1,p}` on
  compact subsets of `Ω`, along any filter, implies locally uniform convergence of the precise
  representatives.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.2, Theorems 4 and 5: Morrey's
  inequality for smooth functions, extended by smooth approximation. The proofs here follow this
  route.
* W. Arendt, M. Kreuter, [*Mapping theorems for Sobolev-spaces of vector-valued
  functions*](https://arxiv.org/abs/1611.06161), Studia Math. 240 (2018), 275–299, Theorem 6.2:
  Hölder estimates for vector-valued functions, by a different route (transferring the scalar
  estimates by functionals) that this file does not follow.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

section Mollification

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {Du : E → E →L[ℝ] F}

/-- On a ball whose closed `δ`-thickening lies in `Ω`, the derivative of the mollification of a
weakly differentiable map by a normalized bump of outer radius at most `δ` is bounded in `L^q`, for
finite `q`, by the weak derivative on the `δ`-thickening. -/
private theorem eLpNorm_fderiv_normed_convolution_le (h : HasWeakFDerivOn μ Ω u Du) {z : E}
    {s δ : ℝ} (hz : closedBall z (s + δ) ⊆ Ω) {q : ℝ≥0} (hq1 : 1 ≤ q) (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut ≤ δ) :
    eLpNorm (fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (ball z (s + δ)).indicator u)) q (μ.restrict (ball z s)) ≤
      eLpNorm Du q (μ.restrict (ball z (s + δ))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ q) := ⟨mod_cast hq1⟩
  have hu : IntegrableOn u (ball z (s + δ)) μ :=
    (h.locallyIntegrableOn.integrableOn_compact_subset hz (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hDu : IntegrableOn Du (ball z (s + δ)) μ :=
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset hz
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hW : HasWeakFDerivOn μ ⟨ball z (s + δ), isOpen_ball⟩ u Du :=
    h.mono (ball_subset_closedBall.trans hz)
  -- On the smaller ball the derivative of the mollification is the mollification of `Du`.
  have hderiv : EqOn (fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      (ball z (s + δ)).indicator u)) (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (ball z (s + δ)).indicator Du) (ball z s) := fun w hw => by
    have hd := hW.fderiv_indicator_convolution_normed
      (memLp_one_iff_integrable.2 hu) (memLp_one_iff_integrable.2 hDu) le_rfl le_rfl φ w
      (closedBall_subset_ball' (by linarith [mem_ball.1 hw]))
    rwa [convolution_flip, convolution_flip, Opens.coe_mk] at hd
  have hthick : thickening δ (ball z s) ⊆ ball z (s + δ) :=
    (thickening_ball z δ s).trans_eq (by rw [add_comm])
  calc eLpNorm (fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          (ball z (s + δ)).indicator u)) q (μ.restrict (ball z s))
      = eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          (ball z (s + δ)).indicator Du) q (μ.restrict (ball z s)) :=
        eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball hderiv)
    _ ≤ eLpNorm ((ball z (s + δ)).indicator Du) q (μ.restrict (thickening δ (ball z s))) :=
        eLpNorm_normed_convolution_restrict_le ENNReal.coe_ne_top φ hφ _
    _ = eLpNorm Du q (μ.restrict (thickening δ (ball z s))) :=
        eLpNorm_congr_ae (ae_restrict_of_forall_mem isOpen_thickening.measurableSet fun w hw =>
          indicator_of_mem (hthick hw) Du)
    _ ≤ eLpNorm Du q (μ.restrict (ball z (s + δ))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hthick le_rfl)

/-- Two points of `B(z, r)` lie in `B(z, r - 2 / (k + 1))` for some `k`. -/
private theorem exists_mem_ball_sub_two_mul_one_div {X : Type*} [PseudoMetricSpace X] {z x y : X}
    {r : ℝ} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    ∃ k : ℕ, x ∈ ball z (r - 2 * (1 / ((k : ℝ) + 1))) ∧
      y ∈ ball z (r - 2 * (1 / ((k : ℝ) + 1))) := by
  have hlim : Tendsto (fun k : ℕ => r - 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (r - 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_sub r
  rw [mul_zero, sub_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (max_lt hx hy))).exists
  exact ⟨k, (le_max_left _ _).trans_lt hk, (le_max_right _ _).trans_lt hk⟩

/-- Morrey's inequality on a ball at a finite exponent, for almost all pairs of points. -/
private theorem ae_ae_enorm_sub_le (h : HasWeakFDerivOn μ Ω u Du) {z : E} {r : ℝ}
    (hz : ball z r ⊆ Ω) {q : ℝ≥0} (hq1 : 1 ≤ q) (hq : (finrank ℝ E : ℝ≥0) < q) :
    ∀ᵐ x ∂μ.restrict (ball z r), ∀ᵐ y ∂μ.restrict (ball z r), ‖u x - u y‖ₑ ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * μ.real (ball 0 1)) *
        (finrank ℝ E * μ.real (ball 0 1) * (q - 1) / (q - finrank ℝ E)) ^ (1 - 1 / (q : ℝ)) *
          (2 * r) ^ (1 - finrank ℝ E / (q : ℝ))) *
        eLpNorm Du q (μ.restrict (ball z r)) := by
  rcases le_or_gt r 0 with hr | _
  · simp [ball_eq_empty.2 hr]
  have := h.completeSpace
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun i => (ρ i).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking one_pos
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => Nat.one_div_pos_of_nat
  have hclosed : ∀ k, closedBall z (r - 2 * δ k + δ k) ⊆ (Ω : Set E) := fun k =>
    (closedBall_subset_ball (by linarith [hδ k])).trans hz
  have hloc : ∀ k, LocallyIntegrable ((ball z (r - 2 * δ k + δ k)).indicator u) μ := fun k =>
    ((integrable_indicator_iff measurableSet_ball).2
      ((h.locallyIntegrableOn.integrableOn_compact_subset (hclosed k)
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)).locallyIntegrable
  -- Almost everywhere, the mollifications of all the truncations of `u` converge.
  have hconv : ∀ᵐ x ∂μ, ∀ k : ℕ, Tendsto (fun i => ((ρ i).normed μ
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (ball z (r - 2 * δ k + δ k)).indicator u) x) atTop
        (𝓝 ((ball z (r - 2 * δ k + δ k)).indicator u x)) :=
    ae_all_iff.2 fun k => ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ
      (.of_forall fun i => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos i).le) (hloc k)
  have hgood := (ae_restrict_of_ae hconv).and (ae_restrict_mem (μ := μ) (s := ball z r)
    measurableSet_ball)
  filter_upwards [hgood] with x ⟨hx, hxr⟩
  filter_upwards [hgood] with y ⟨hy, hyr⟩
  obtain ⟨k, hxk, hyk⟩ := exists_mem_ball_sub_two_mul_one_div hxr hyr
  have hsub : ball z (r - 2 * δ k) ⊆ ball z (r - 2 * δ k + δ k) :=
    ball_subset_ball (by linarith [hδ k])
  have hxy := ((hx k).sub (hy k)).eNorm
  rw [indicator_of_mem (hsub hxk), indicator_of_mem (hsub hyk)] at hxy
  refine le_of_tendsto hxy ?_
  filter_upwards [hρ.eventually (ge_mem_nhds (hδ k))] with i hi
  have hsmooth : ContDiff ℝ 1 ((ρ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      (ball z (r - 2 * δ k + δ k)).indicator u) :=
    (ρ i).contDiff_normed_convolution (n := 1) (hloc k)
  refine (enorm_sub_le_of_mem_ball_of_finrank_lt (μ := μ) hsmooth.contDiffOn hxk hyk hq).trans ?_
  have hq1' : (0 : ℝ) ≤ q - 1 := sub_nonneg.2 (mod_cast hq1)
  have hq' : (0 : ℝ) < q - finrank ℝ E := sub_pos.2 (mod_cast hq)
  have hexp : 0 ≤ 1 - finrank ℝ E / (q : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (by linarith) q.coe_nonneg)
  have hD : eLpNorm (fderiv ℝ ((ρ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
      (ball z (r - 2 * δ k + δ k)).indicator u)) q (μ.restrict (ball z (r - 2 * δ k))) ≤
        eLpNorm Du q (μ.restrict (ball z r)) :=
    (eLpNorm_fderiv_normed_convolution_le h (hclosed k) hq1 (ρ i) hi).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono
        (ball_subset_ball (by linarith [hδ k])) le_rfl))
  have hpos : 0 ≤ r - 2 * δ k := dist_nonneg.trans hxk.le
  gcongr
  linarith [hδ k]

/-- The powers of the radius `r` in Morrey's inequality at a finite exponent, with
`e = 1 - n / q`, and in Hölder's inequality on a ball, where they are `r ^ c` times a constant `ω`,
combined. -/
private theorem mul_two_mul_rpow_mul_rpow_mul_eq {r : ℝ} (hr : 0 < r) (A e c ω : ℝ) :
    A * (2 * r) ^ e * (r ^ c * ω) = A * 2 ^ e * ω * r ^ (e + c) := by
  rw [Real.mul_rpow two_pos.le hr.le, Real.rpow_add hr]
  ring

/-- **Morrey's inequality on a ball, almost everywhere.** The case `p = ∞` is reduced to a finite
exponent by Hölder's inequality. -/
private theorem exists_ae_ae_enorm_sub_le [Nontrivial E] {p : ℝ≥0∞}
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
      {u : E → F} {Du : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u Du → ∀ {z : E} {r : ℝ}, 0 < r →
        ball z r ⊆ Ω →
          ∀ᵐ x ∂μ.restrict (ball z r), ∀ᵐ y ∂μ.restrict (ball z r), ‖u x - u y‖ₑ ≤
            C * ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
              eLpNorm Du p (μ.restrict (ball z r)) := by
  obtain ⟨q, hnq, hqp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hnq' : (finrank ℝ E : ℝ≥0) < q := mod_cast hnq
  have hn : (1 : ℝ≥0) ≤ finrank ℝ E := mod_cast (finrank_pos (R := ℝ) (M := E))
  have hq1 : 1 ≤ q := hn.trans hnq'.le
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set n : ℝ := (finrank ℝ E : ℝ)
  have hnR : 1 ≤ n := Nat.one_le_cast.2 finrank_pos
  have hnqR : n < q := by exact_mod_cast hnq'
  set ω := μ.real (ball (0 : E) 1)
  set A : ℝ := 2 ^ (finrank ℝ E + 1) / (n * ω) * (n * ω * (q - 1) / (q - n)) ^ (1 - 1 / (q : ℝ))
  have hA : 0 < A := by
    have h1 : 0 < (q : ℝ) - 1 := by linarith
    have : 0 < (q : ℝ) - n := by linarith
    positivity
  set β : ℝ := 1 / (q : ℝ) - 1 / p.toReal
  have hβ : 0 ≤ β := by
    simpa only [ENNReal.coe_toReal] using ENNReal.one_div_toReal_sub_one_div_toReal_nonneg
      (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hq1).ne') hqp.le
  refine ⟨Real.toNNReal (A * 2 ^ (1 - n / (q : ℝ)) * ω ^ β), Real.toNNReal_pos.2 (by positivity),
    fun {F _ _ Ω u Du} h {z r} hr hz => ?_⟩
  have hmeas : AEStronglyMeasurable Du (μ.restrict (ball z r)) :=
    h.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure (Measure.restrict_mono hz le_rfl)
  -- Hölder's inequality on the ball.
  have hholder : eLpNorm Du q (μ.restrict (ball z r)) ≤
      eLpNorm Du p (μ.restrict (ball z r)) * ENNReal.ofReal (μ.real (ball z r) ^ β) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp.le hmeas
    rwa [Measure.restrict_apply_univ, ENNReal.coe_toReal, ← ofReal_measureReal,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hβ] at this
  have hα : (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) = (1 - n / q) + n * β := by
    rw [ENNReal.coe_toNNReal_one_sub_div hp.le, ENNReal.toReal_natCast]
    ring
  filter_upwards [ae_ae_enorm_sub_le h hz hq1 hnq'] with x hx
  filter_upwards [hx] with y hy
  calc ‖u x - u y‖ₑ
      ≤ ENNReal.ofReal (A * (2 * r) ^ (1 - n / (q : ℝ))) *
          (eLpNorm Du p (μ.restrict (ball z r)) * ENNReal.ofReal (μ.real (ball z r) ^ β)) :=
        hy.trans (by gcongr)
    _ = ENNReal.ofReal (A * (2 * r) ^ (1 - n / (q : ℝ)) * μ.real (ball z r) ^ β) *
          eLpNorm Du p (μ.restrict (ball z r)) := by
        rw [ENNReal.ofReal_mul (p := A * (2 * r) ^ (1 - n / (q : ℝ))) (by positivity)]
        ring
    _ = _ := by
        rw [μ.addHaar_real_ball_rpow z hr, mul_two_mul_rpow_mul_rpow_mul_eq hr, ← hα,
          ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (by positivity)]

end Mollification

variable {p : ℝ≥0∞}

/-- **The interior Morrey estimate for weakly differentiable maps.** Let `n < p ≤ ∞`, where `n` is
the dimension of `E`, and let `α = 1 - n / p`. There is a constant `C > 0`, depending only on `E`,
the Haar measure `μ` and `p`, such that the following holds. Let `u` be a map to a real Banach space
with weak derivative `Du` on `Ω`, and let `B` be a ball of radius `r` contained in `Ω`. Then the
precise representative `u*` of `u` satisfies `‖u*(x) - u*(y)‖ ≤ C r ^ α ‖Du‖_{Lᵖ(B)}` for all
`x, y ∈ B`. -/
theorem HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
      {u : E → F} {Du : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u Du → ∀ {z : E} {r : ℝ},
        ball z r ⊆ Ω → ∀ x ∈ ball z r, ∀ y ∈ ball z r,
          ‖preciseRepresentative μ u x - preciseRepresentative μ u y‖ₑ ≤
            C * ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
              eLpNorm Du p (μ.restrict (ball z r)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun {F _ _ Ω u Du} _ {z r} _ x _ y _ => by simp [Subsingleton.elim x y]⟩
  obtain ⟨C, hC, hae⟩ := exists_ae_ae_enorm_sub_le (μ := μ) hp
  refine ⟨C, hC, fun {F _ _ Ω u Du} h {z r} hz x hx y hy => ?_⟩
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
  have hα : (0 : ℝ) < α := NNReal.coe_pos.2 (ENNReal.toNNReal_one_sub_div_pos hp)
  have hr : 0 < r := dist_nonneg.trans_lt hx
  rcases eq_or_ne (eLpNorm Du p (μ.restrict (ball z r))) ∞ with htop | htop
  · have : C * ENNReal.ofReal (r ^ (α : ℝ)) ≠ 0 :=
      mul_ne_zero (by simpa using hC.ne') (by simpa using Real.rpow_pos_of_pos hr _)
    rw [htop, ENNReal.mul_top this]
    exact le_top
  have := h.completeSpace
  have hbound : ∀ s : ℝ, 0 < s → C * ENNReal.ofReal (s ^ (α : ℝ)) *
      eLpNorm Du p (μ.restrict (ball z r)) =
        ENNReal.ofReal (C * (eLpNorm Du p (μ.restrict (ball z r))).toReal * s ^ (α : ℝ)) :=
    fun s _ => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]
      ring
  have hint : ∀ w ∈ ball z r, IntegrableAtFilter u (𝓝 w) μ := fun w hw => by
    simpa [Ω.isOpen.nhdsWithin_eq (hz hw)] using h.locallyIntegrableOn w (hz hw)
  -- The bound on smaller balls, in terms of the norm of `Du` on `ball z r`, passes to `u*`.
  have hxy := dist_preciseRepresentative_le_of_ae_ae_dist_le
    (C := C * (eLpNorm Du p (μ.restrict (ball z r))).toReal) hα hint (fun w s hs hws => by
    filter_upwards [hae h hs (hws.trans hz)] with a ha
    filter_upwards [ha] with b hb
    rw [dist_eq_norm, ← toReal_eNorm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hb.trans ?_)
    rw [← hbound s hs]
    gcongr) hx hy
  rw [hbound r hr, ← eDist_eq_eNorm_sub, edist_dist]
  exact ENNReal.ofReal_le_ofReal hxy

/-- The two-point form of an oscillation bound on the ball `B(x, 2 ‖x - y‖)`. -/
private theorem dist_le_of_enorm_sub_le_two_mul_dist {X G : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup G] {a b : G} {x y : X} {C : ℝ≥0} {α : ℝ} {N : ℝ≥0∞} (hN : N ≠ ∞)
    (h : ‖a - b‖ₑ ≤ C * ENNReal.ofReal ((2 * dist x y) ^ α) * N) :
    dist a b ≤ C * 2 ^ α * N.toReal * dist x y ^ α := by
  have h1 := ENNReal.toReal_mono (by finiteness) h
  rw [toReal_eNorm, ← dist_eq_norm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity), Real.mul_rpow two_pos.le dist_nonneg] at h1
  exact h1.trans_eq (by ring)

/-- **The local Morrey estimate between two points.** Let `n < p ≤ ∞`, where `n` is the dimension
of `E`, and let `α = 1 - n / p`. There is a constant `C > 0`, depending only on `E`, the Haar
measure `μ` and `p`, such that for every map `u` to a real Banach space with weak derivative `Du`
on `Ω` that is locally in `Lᵖ`, and all `x, y` with `closedBall x (2 ‖x - y‖) ⊆ Ω`, the precise
representative `u*` of `u` satisfies
`‖u*(x) - u*(y)‖ ≤ C ‖Du‖_{Lᵖ(B(x, 2 ‖x - y‖))} ‖x - y‖ ^ α`. -/
theorem HasWeakFDerivOn.exists_dist_preciseRepresentative_le
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
      {u : E → F} {Du : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u Du → MemLpLoc p Ω Du μ →
        ∀ {x y : E}, closedBall x (2 * dist x y) ⊆ Ω →
          dist (preciseRepresentative μ u x) (preciseRepresentative μ u y) ≤
            C * (eLpNorm Du p (μ.restrict (ball x (2 * dist x y)))).toReal *
              dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) := by
  obtain ⟨C, hC, hosc⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le (μ := μ) hp
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
  refine ⟨C * 2 ^ (α : ℝ), by positivity, fun {F _ _ Ω u Du} h hDu {x y} hxy => ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.2 hne
  have htop : eLpNorm Du p (μ.restrict (ball x (2 * dist x y))) ≠ ∞ :=
    ((memLpLoc_iff.1 hDu _ hxy (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).eLpNorm_ne_top
  exact dist_le_of_enorm_sub_le_two_mul_dist htop
    (hosc h (ball_subset_closedBall.trans hxy) x (mem_ball_self (by positivity)) y
      (by rw [mem_ball, dist_comm]; linarith))

/-- **The local Morrey bound on the values.** Let `n < p ≤ ∞`, where `n` is the dimension of `E`,
and let `α = 1 - n / p`. There is a constant `C > 0`, depending only on `E`, the Haar measure `μ`
and `p`, such that for every map `u` to a real Banach space with weak derivative `Du` on `Ω` and
every ball `B` of radius `r > 0` about `x` contained in `Ω`, the precise representative `u*` of `u`
satisfies `‖u*(x)‖ ≤ C (r ^ (-n / p) ‖u‖_{Lᵖ(B)} + r ^ α ‖Du‖_{Lᵖ(B)})`. -/
theorem HasWeakFDerivOn.exists_enorm_preciseRepresentative_le
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
      {u : E → F} {Du : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u Du → ∀ {x : E} {r : ℝ}, 0 < r →
        ball x r ⊆ Ω → ‖preciseRepresentative μ u x‖ₑ ≤
          C * (ENNReal.ofReal (r ^ (-(finrank ℝ E / p.toReal))) *
              eLpNorm u p (μ.restrict (ball x r)) +
            ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
              eLpNorm Du p (μ.restrict (ball x r))) := by
  obtain ⟨C, hC, hosc⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le (μ := μ) hp
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set ω := μ.real (ball (0 : E) 1)
  set M : ℝ≥0 := Real.toNNReal (ω ^ (-(1 / p.toReal)))
  have hM : 0 < M := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hω _)
  refine ⟨max M C, lt_max_of_lt_left hM, fun {F _ _ Ω u Du} h {x r} hr hx => ?_⟩
  have := h.completeSpace
  set a := ENNReal.ofReal (r ^ (-(finrank ℝ E / p.toReal)))
  set b := ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ))
  set U := eLpNorm u p (μ.restrict (ball x r))
  set D := eLpNorm Du p (μ.restrict (ball x r))
  suffices ‖preciseRepresentative μ u x‖ₑ ≤ M * (a * U) + C * (b * D) from
    this.trans (by
      rw [mul_add]
      gcongr; exacts [mod_cast le_max_left M C, mod_cast le_max_right M C])
  have ha : a ≠ 0 := by simpa [a] using Real.rpow_pos_of_pos hr _
  have hb : b ≠ 0 := by simpa [b] using Real.rpow_pos_of_pos hr _
  rcases eq_or_ne U ∞ with hU | hU
  · rw [hU, ENNReal.mul_top ha, ENNReal.mul_top (by simpa using hM.ne'), top_add]
    exact le_top
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, ENNReal.mul_top hb, ENNReal.mul_top (by simpa using hC.ne'), add_top]
    exact le_top
  have hL : C * (b * D) ≠ ∞ := by finiteness
  -- Average the oscillation estimate over the ball.
  have hdist : ∀ᵐ y ∂μ.restrict (ball x r),
      dist (preciseRepresentative μ u x) (u y) ≤ (C * (b * D)).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hx
      (ae_eq_restrict_preciseRepresentative Ω.isOpen h.locallyIntegrableOn),
      ae_restrict_mem measurableSet_ball] with y hy hyr
    rw [hy, dist_eq_norm, ← toReal_eNorm]
    refine ENNReal.toReal_mono hL ?_
    rw [← mul_assoc]
    exact hosc h hx x (mem_ball_self hr) y hyr
  have havg := norm_le_add_toReal_eLpNorm_div_of_ae_dist_le (bot_le.trans_lt hp).ne'
    (Measure.restrict_eq_zero.not.2 (measure_ball_pos μ x hr).ne') hU hdist
  have hMaU : (M * (a * U)).toReal =
      (ω ^ (1 / p.toReal))⁻¹ * ((r ^ (finrank ℝ E / p.toReal))⁻¹ * U.toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.coe_toReal, Real.coe_toNNReal _ (by positivity), Real.rpow_neg hω.le,
      Real.rpow_neg hr.le]
  have hscale : (eLpNorm u p (μ.restrict (ball x r))).toReal /
      ((μ.restrict (ball x r)) univ).toReal ^ (1 / p.toReal) = (M * (a * U)).toReal := by
    rw [hMaU, Measure.restrict_apply_univ, ← measureReal_def, μ.addHaar_real_ball_rpow x hr,
      mul_one_div]
    ring
  rw [hscale, ← ENNReal.toReal_add hL (by finiteness)] at havg
  rw [← ofReal_norm, add_comm]
  exact ENNReal.ofReal_le_of_le_toReal havg

/-- **The supremum on a compact set is bounded by the `W^{1,p}` norm.** Let `n < p ≤ ∞`, where `n`
is the dimension of `E`, and let `K` be a compact subset of `Ω`. There are a compact set `K'` with
`K ⊆ K' ⊆ Ω` and a constant `C` such that `‖u*(x)‖ ≤ C (‖u‖_{Lᵖ(K')} + ‖Du‖_{Lᵖ(K')})` for every
`x ∈ K` and every map `u` to a real Banach space with weak derivative `Du` on `Ω`. -/
theorem HasWeakFDerivOn.exists_enorm_preciseRepresentative_le_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (C : ℝ≥0) (K' : Set E), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {Du : E → E →L[ℝ] F},
        HasWeakFDerivOn μ Ω u Du → ∀ x ∈ K, ‖preciseRepresentative μ u x‖ₑ ≤
          C * (eLpNorm u p (μ.restrict K') + eLpNorm Du p (μ.restrict K')) := by
  obtain ⟨C, -, hsup⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_le (μ := μ) hp
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set a : ℝ := R ^ (-(finrank ℝ E / p.toReal))
  set b : ℝ := R ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  refine ⟨C * max a.toNNReal b.toNNReal, cthickening R K, hK.cthickening,
    self_subset_cthickening K, hRK, fun {F _ _ u Du} h x hx => ?_⟩
  have hball : ball x R ⊆ cthickening R K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hx R)
  refine (hsup h hR (hball.trans hRK)).trans ?_
  rw [ENNReal.coe_mul, mul_assoc, mul_add ((max a.toNNReal b.toNNReal : ℝ≥0) : ℝ≥0∞)]
  gcongr
  · exact ENNReal.coe_le_coe.2 (le_max_left a.toNNReal b.toNNReal)
  · exact ENNReal.coe_le_coe.2 (le_max_right a.toNNReal b.toNNReal)

/-- **The Hölder constant on a compact set is bounded by the `W^{1,p}` norm.** Let `n < p ≤ ∞`,
where `n` is the dimension of `E`, let `α = 1 - n / p` and let `K` be a compact subset of `Ω`. There
are a compact set `K'` with `K ⊆ K' ⊆ Ω` and a constant `C` such that, for every map `u` to a real
Banach space with weak derivative `Du` on `Ω` and every bound `N` for
`‖u‖_{Lᵖ(K')} + ‖Du‖_{Lᵖ(K')}`, the precise representative of `u` is `α`-Hölder continuous on `K`
with constant `C N`. -/
theorem HasWeakFDerivOn.exists_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (C : ℝ≥0) (K' : Set E), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ Ω ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {Du : E → E →L[ℝ] F}
        {N : ℝ≥0}, HasWeakFDerivOn μ Ω u Du →
          eLpNorm u p (μ.restrict K') + eLpNorm Du p (μ.restrict K') ≤ N →
            HolderOnWith (C * N) ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
              (preciseRepresentative μ u) K := by
  obtain ⟨C, -, hosc⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le (μ := μ) hp
  obtain ⟨M, K₁, hK₁, hKK₁, hK₁Ω, hsup⟩ :=
    HasWeakFDerivOn.exists_enorm_preciseRepresentative_le_of_isCompact (μ := μ) hp hK hKΩ
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
  set δ : ℝ≥0 := (R / 2).toNNReal
  have hδ : (δ : ℝ) = R / 2 := Real.coe_toNNReal _ (by positivity)
  refine ⟨C * 2 ^ (α : ℝ) + 2 * M * δ ^ (-(α : ℝ)), K₁ ∪ cthickening R K,
    hK₁.union hK.cthickening, hKK₁.trans subset_union_left, union_subset hK₁Ω hRK,
    fun {F _ _ u Du N} h hN => ?_⟩
  have hu : ∀ {S : Set E}, S ⊆ K₁ ∪ cthickening R K →
      eLpNorm u p (μ.restrict S) + eLpNorm Du p (μ.restrict S) ≤ N := fun hS =>
    (add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))
      (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))).trans hN
  refine (HolderOnWith.of_dist_lt_of_dist_le (K := C * 2 ^ (α : ℝ) * N) (D := 2 * (M * N))
    (δ := δ) (by simpa [δ] using hR) (fun x hx y _ hd => ?_) fun x hx y hy => ?_).mono_const
      (le_of_eq (by ring))
  · -- Nearby points: the interior estimate on the ball of radius `2 ‖x - y‖` about `x`.
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self]
      positivity
    have hpos : 0 < dist x y := dist_pos.2 hxy
    have hball : ball x (2 * dist x y) ⊆ cthickening R K :=
      (ball_subset_closedBall.trans (closedBall_subset_cthickening hx _)).trans
        (cthickening_mono (by linarith) K)
    have h1 := dist_le_of_enorm_sub_le_two_mul_dist ENNReal.coe_ne_top
      ((hosc h (hball.trans hRK) x (mem_ball_self (by positivity)) y
        (by rw [mem_ball, dist_comm]; linarith)).trans
          (mul_le_mul_right (le_add_self.trans (hu (hball.trans subset_union_right))) _))
    rw [ENNReal.coe_toReal] at h1
    exact h1.trans_eq (by push_cast; ring)
  · -- Distant points: the supremum bound.
    have h1 : ∀ w ∈ K, ‖preciseRepresentative μ u w‖ ≤ M * N := fun w hw => by
      have := ENNReal.toReal_mono (by finiteness)
        ((hsup h w hw).trans (mul_le_mul_right (hu subset_union_left) _))
      rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at this
    push_cast
    linarith [dist_le_norm_add_norm (preciseRepresentative μ u x) (preciseRepresentative μ u y),
      h1 x hx, h1 y hy]

section Representative

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : E → F}

/-- **Morrey's embedding on compact subsets.** If `p` exceeds the dimension `n` of `E`, the precise
representative of a map in `W^{1,p}_loc(Ω; F)`, for a real Banach space `F`, is Hölder continuous
with exponent `1 - n / p` on every compact subset of `Ω`. -/
theorem MemW1pLoc.exists_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (hu : MemW1pLoc p Ω u μ) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (preciseRepresentative μ u) K := by
  obtain ⟨Du, hDu, hDuLp⟩ := hu.exists_hasWeakFDerivOn
  obtain ⟨C, K', hK', -, hK'Ω, hC⟩ :=
    HasWeakFDerivOn.exists_holderOnWith_preciseRepresentative_of_isCompact (μ := μ) hp hK hKΩ
  have hN : eLpNorm u p (μ.restrict K') + eLpNorm Du p (μ.restrict K') ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨(memLpLoc_iff.1 hu.memLpLoc _ hK'Ω hK').eLpNorm_ne_top,
      (memLpLoc_iff.1 hDuLp _ hK'Ω hK').eLpNorm_ne_top⟩
  exact ⟨_, hC hDu (ENNReal.coe_toNNReal hN).ge⟩

/-- **Maps in `W^{1,∞}_loc` are locally Lipschitz.** The precise representative of a map in
`W^{1,∞}_loc(Ω; F)`, for a real Banach space `F`, is Lipschitz on every compact subset of `Ω`. -/
theorem MemW1pLoc.exists_lipschitzOnWith_preciseRepresentative_of_isCompact
    (hu : MemW1pLoc ∞ Ω u μ) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, LipschitzOnWith C (preciseRepresentative μ u) K := by
  obtain ⟨C, hC⟩ := hu.exists_holderOnWith_preciseRepresentative_of_isCompact
    (ENNReal.natCast_lt_top _) hK hKΩ
  simp only [ENNReal.div_top, tsub_zero, ENNReal.toNNReal_one] at hC
  exact ⟨C, holderOnWith_one.1 hC⟩

/-- **Continuity of maps in `W^{1,p}_loc` for `p` above the dimension.** The precise representative
of a map in `W^{1,p}_loc(Ω; F)`, which agrees with the map almost everywhere on `Ω`
(`TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`), is continuous on `Ω`. -/
theorem MemW1pLoc.continuousOn_preciseRepresentative
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (hu : MemW1pLoc p Ω u μ) :
    ContinuousOn (preciseRepresentative μ u) Ω := fun x hx => by
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  obtain ⟨C, hC⟩ := hu.exists_holderOnWith_preciseRepresentative_of_isCompact hp
    (isCompact_closedBall x ε) hsub
  exact ((hC.continuousOn (ENNReal.toNNReal_one_sub_div_pos hp)).continuousAt
    (closedBall_mem_nhds x hε)).continuousWithinAt

/-- **Morrey's embedding: the continuous representative.** If `p` exceeds the dimension of `E`, a
map in `W^{1,p}_loc(Ω; F)`, for a real Banach space `F`, agrees almost everywhere on `Ω` with a map
in `W^{1,p}_loc(Ω; F)` that is continuous on `Ω`. -/
theorem MemW1pLoc.exists_continuousOn_ae_eq (hp : (finrank ℝ E : ℝ≥0∞) < p)
    (hu : MemW1pLoc p Ω u μ) :
    ∃ g : E → F, ContinuousOn g Ω ∧ g =ᵐ[μ.restrict Ω] u ∧ MemW1pLoc p Ω g μ :=
  have := hu.completeSpace
  have hae := ae_eq_restrict_preciseRepresentative Ω.isOpen hu.locallyIntegrableOn
  ⟨_, hu.continuousOn_preciseRepresentative hp, hae.symm, hu.congr_ae hae⟩

/-- For `p` above the dimension, on `Ω` the precise representative of a difference of maps in
`W^{1,p}_loc(Ω; F)` is the difference of their precise representatives. -/
theorem MemW1pLoc.eqOn_preciseRepresentative_sub (hp : (finrank ℝ E : ℝ≥0∞) < p)
    (hu : MemW1pLoc p Ω u μ) (hv : MemW1pLoc p Ω v μ) :
    EqOn (preciseRepresentative μ (u - v))
      (preciseRepresentative μ u - preciseRepresentative μ v) Ω := by
  have := hu.completeSpace
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen (hu.sub hv).locallyIntegrableOn ?_
    ((hu.continuousOn_preciseRepresentative hp).sub
      (hv.continuousOn_preciseRepresentative hp))
  exact (ae_eq_restrict_preciseRepresentative Ω.isOpen hu.locallyIntegrableOn).sub
    (ae_eq_restrict_preciseRepresentative Ω.isOpen hv.locallyIntegrableOn)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Locally `Lᵖ` maps `f m` with weak derivatives `D m` on `Ω` bounded in `Lᵖ(K)` uniformly in `m`
for every compact `K ⊆ Ω` lie in `W^{1,p}_loc(Ω; F)`. -/
private theorem memW1pLoc_of_forall_eLpNorm_le (hp : p ≠ 0) {f : ℕ → E → F}
    {D : ℕ → E → E →L[ℝ] F} (hf : ∀ m, MemLpLoc p Ω (f m) μ)
    (hD : ∀ m, HasWeakFDerivOn μ Ω (f m) (D m))
    (hDbdd : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ≥0, ∀ m, eLpNorm (D m) p (μ.restrict K) ≤ M) (m : ℕ) :
    MemW1pLoc p Ω (f m) μ :=
  memW1pLoc_iff.2 ⟨hf m, D m, hD m, memLpLoc_iff.2 fun K hKΩ hK =>
    (memLp_iff_eLpNorm_of_ne_zero hp).2
      (((hDbdd K hK hKΩ).choose_spec m).trans_lt ENNReal.coe_lt_top)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A map that is the limit in `Lᵖ(K)`, for every compact `K ⊆ Ω`, of locally `Lᵖ` maps along a
nontrivial filter is locally `Lᵖ` on `Ω`. -/
private theorem memLpLoc_of_tendsto_eLpNorm {ι G : Type*} [NormedAddCommGroup G] {l : Filter ι}
    [l.NeBot] (hp : p ≠ 0) {v : ι → E → G} {w : E → G} (hv : ∀ i, MemLpLoc p Ω (v i) μ)
    (hlim : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i => eLpNorm (v i - w) p (μ.restrict K)) l (𝓝 0)) :
    MemLpLoc p Ω w μ :=
  memLpLoc_iff.2 fun K hKΩ hK => by
    obtain ⟨i, hi⟩ := ((hlim K hKΩ hK).eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
    simpa only [sub_sub_cancel] using
      (memLpLoc_iff.1 (hv i) K hKΩ hK).sub ((memLp_iff_eLpNorm_of_ne_zero hp).2 hi)

/-- **Uniform Cauchy property from the `Lᵖ` Cauchy property and `W^{1,p}` bounds.** Let `p` exceed
the dimension of `E`. Let `f m` be locally `Lᵖ` on `Ω` with weak derivatives `D m` on `Ω` which are
bounded in `Lᵖ(K)` uniformly in `m` for every compact `K ⊆ Ω`, and suppose that
`‖f m - f n‖_{Lᵖ(K)} → 0` as `m, n → ∞` for every compact `K ⊆ Ω`. Then the precise representatives
of the `f m` are uniformly Cauchy on every compact subset of `Ω`. The proof applies the sup bound
`TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_le` to `f m - f n` on balls of a small
radius `r`: the derivative term is small for small `r`, and the `Lᵖ` term for large `m` and `n`. -/
theorem uniformCauchySeqOn_preciseRepresentative_of_tendsto_eLpNorm_sub
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F}
    (hf : ∀ m, MemLpLoc p Ω (f m) μ) (hD : ∀ m, HasWeakFDerivOn μ Ω (f m) (D m))
    (hDbdd : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ≥0, ∀ m, eLpNorm (D m) p (μ.restrict K) ≤ M)
    (hfc : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      Tendsto (fun mn : ℕ × ℕ => eLpNorm (f mn.1 - f mn.2) p (μ.restrict K))
        (atTop ×ˢ atTop) (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    UniformCauchySeqOn (fun m => preciseRepresentative μ (f m)) atTop K := by
  have hf1 := memW1pLoc_of_forall_eLpNorm_le (bot_le.trans_lt hp).ne' hf hD hDbdd
  set α : ℝ := (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  have hα : 0 < α := NNReal.coe_pos.2 (ENNReal.toNNReal_one_sub_div_pos hp)
  obtain ⟨C, hC, hsup⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_le (μ := μ) hp
  have hC' : (0 : ℝ) < C := hC
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨M, hM⟩ := hDbdd _ hK.cthickening hRK
  -- The bound for the derivatives of the differences `f m - f n`.
  set M' : ℝ := (ENNReal.LpAddConst p * ((M : ℝ≥0∞) + M)).toReal
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  -- Fix a radius `r` making the derivative term of the bound less than `ε / 2`, then an index `N`
  -- beyond which the `Lᵖ` term is at most `ε / 2`, and bound pointwise by `hsup`.
  obtain ⟨r, ⟨hr0, hrR⟩, hrε⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hR)
    (eventually_mul_rpow_lt_nhdsGT_zero hα (C * M') (half_pos hε))).exists
  set T := r ^ (-(finrank ℝ E / p.toReal))
  have hT : 0 < T := Real.rpow_pos_of_pos hr0 _
  have hev := (hfc _ hK.cthickening hRK).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < ε / (2 * (C * T)) by positivity)))
  rw [prod_atTop_atTop_eq] at hev
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 hev
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have hball : ball x r ⊆ cthickening R K := ball_subset_closedBall.trans
    ((closedBall_subset_cthickening hx _).trans (cthickening_mono hrR K))
  have hb := hsup ((hD m).sub (hD n)) hr0 (hball.trans hRK)
  rw [(hf1 m).eqOn_preciseRepresentative_sub hp (hf1 n) (hRK (self_subset_cthickening K hx))]
    at hb
  -- The `Lᵖ` term.
  have h1 : eLpNorm (f m - f n) p (μ.restrict (ball x r)) ≤ ENNReal.ofReal (ε / (2 * (C * T))) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans (hN m n hm hn).le
  -- The derivative term.
  have h2 : eLpNorm (D m - D n) p (μ.restrict (ball x r)) ≤ ENNReal.ofReal M' := by
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne (by finiteness))]
    calc _ ≤ eLpNorm (D m - D n) p (μ.restrict (cthickening R K)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)
      _ ≤ ENNReal.LpAddConst p * (eLpNorm (D m) p (μ.restrict (cthickening R K)) +
          eLpNorm (D n) p (μ.restrict (cthickening R K))) := eLpNorm_sub_le' p
      _ ≤ ENNReal.LpAddConst p * ((M : ℝ≥0∞) + M) := by gcongr <;> exact hM _
  have hlt : C * (T * (ε / (2 * (C * T))) + r ^ α * M') < ε := by
    rw [mul_add, show (C : ℝ) * (T * (ε / (2 * (C * T)))) = ε / 2 by field_simp,
      show (C : ℝ) * (r ^ α * M') = C * M' * r ^ α by ring]
    linarith
  refine lt_of_le_of_lt ?_ hlt
  rw [dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine hb.trans ?_
  rw [ENNReal.ofReal_mul hC'.le, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hT.le,
    ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- **Locally uniform convergence from `Lᵖ` convergence and `W^{1,p}` bounds.** Let `p` exceed the
dimension of `E`. Let `f m` be locally `Lᵖ` on `Ω` with weak derivatives `D m` on `Ω` which are
bounded in `Lᵖ(K)` uniformly in `m` for every compact `K ⊆ Ω`, and suppose that `f m` converges in
`Lᵖ(K)` to a map `g` for every compact `K ⊆ Ω`. Then the precise representatives of the `f m`
converge to the precise representative of `g` locally uniformly on `Ω`; in particular the latter is
continuous on `Ω`. Nothing is assumed about `g`: no derivative of `g`, and not even that it is
locally `Lᵖ`. -/
theorem tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F} {g : E → F}
    (hf : ∀ m, MemLpLoc p Ω (f m) μ) (hD : ∀ m, HasWeakFDerivOn μ Ω (f m) (D m))
    (hDbdd : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ≥0, ∀ m, eLpNorm (D m) p (μ.restrict K) ≤ M)
    (hfg : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      Tendsto (fun m => eLpNorm (f m - g) p (μ.restrict K)) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun m => preciseRepresentative μ (f m))
      (preciseRepresentative μ g) atTop Ω := by
  have := (hD 0).completeSpace
  have hp0 : p ≠ 0 := (bot_le.trans_lt hp).ne'
  have hcauchy : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      UniformCauchySeqOn (fun m => preciseRepresentative μ (f m)) atTop K := fun K hK hKΩ =>
    uniformCauchySeqOn_preciseRepresentative_of_tendsto_eLpNorm_sub hp hf hD hDbdd
      (fun K hK hKΩ => tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub (hfg K hK hKΩ)) hK hKΩ
  -- The pointwise limit `h`, which is continuous on `Ω`.
  set h : E → F := fun y => limUnder atTop fun m => preciseRepresentative μ (f m) y
  have hpt : ∀ y ∈ (Ω : Set E),
      Tendsto (fun m => preciseRepresentative μ (f m) y) atTop (𝓝 (h y)) :=
    fun y hy => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((hcauchy {y} isCompact_singleton (singleton_subset_iff.2 hy)).cauchySeq
        (mem_singleton y)))
  have hloc : TendstoLocallyUniformlyOn (fun m => preciseRepresentative μ (f m)) h atTop Ω :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Ω.isOpen).2 fun K hKΩ hK =>
      (hcauchy K hK hKΩ).tendstoUniformlyOn_of_tendsto fun y hy => hpt y (hKΩ hy)
  have hcont : ContinuousOn h Ω :=
    hloc.continuousOn (Eventually.of_forall fun m =>
      (memW1pLoc_of_forall_eLpNorm_le hp0 hf hD hDbdd m).continuousOn_preciseRepresentative
        hp).frequently
  -- The limit `h` agrees with `g` almost everywhere near every point of `Ω`.
  refine hloc.congr_right fun x hx => ?_
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  have hKΩ : closedBall x (ρ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hρ)).trans hρΩ
  obtain ⟨ψ, hψ, hψae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    (hfg _ (isCompact_closedBall _ _) hKΩ)).exists_seq_tendsto_ae
  have hfae : ∀ᵐ y ∂μ.restrict (closedBall x (ρ / 2)),
      ∀ j, f (ψ j) y = preciseRepresentative μ (f (ψ j)) y :=
    ae_all_iff.2 fun j => ae_restrict_of_ae_restrict_of_subset hKΩ
      (ae_eq_restrict_preciseRepresentative Ω.isOpen (hD (ψ j)).locallyIntegrableOn)
  have hgh : g =ᵐ[μ.restrict (ball x (ρ / 2))] h := by
    refine ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall ?_
    filter_upwards [hψae, hfae, self_mem_ae_restrict measurableSet_closedBall]
      with y hy hy' hyK
    refine tendsto_nhds_unique hy ?_
    simpa only [hy', Function.comp_def] using (hpt y (hKΩ hyK)).comp hψ.tendsto_atTop
  have hcont' : ContinuousOn h (ball x (ρ / 2)) := hcont.mono (ball_subset_closedBall.trans hKΩ)
  exact (eqOn_preciseRepresentative_of_continuousOn isOpen_ball
    ((hcont'.locallyIntegrableOn measurableSet_ball).congr hgh.symm) hgh hcont'
    (mem_ball_self (half_pos hρ))).symm

/-- **Convergence in `W^{1,p}` implies locally uniform convergence.** Let `p` exceed the dimension
of `E`, let `v i` be maps in `W^{1,p}_loc(Ω; F)` with weak derivatives `Dv i`, and let `u` be a map
with weak derivative `Du` on `Ω`. If `v i → u` and `Dv i → Du` in `Lᵖ` on every compact subset of
`Ω`, then the precise representatives of `v i` converge to that of `u` locally uniformly on `Ω`.
That `u` is in `W^{1,p}_loc(Ω; F)` follows from the convergence and is not assumed. Unlike
`TauCeti.tendstoLocallyUniformlyOn_preciseRepresentative_of_tendsto_eLpNorm`, the index set and
the filter are arbitrary. -/
theorem MemW1pLoc.tendstoLocallyUniformlyOn_preciseRepresentative
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {ι : Type*} {l : Filter ι} {v : ι → E → F}
    {Dv : ι → E → E →L[ℝ] F} {Du : E → E →L[ℝ] F}
    (hv : ∀ i, MemW1pLoc p Ω (v i) μ) (hDu : HasWeakFDerivOn μ Ω u Du)
    (hDv : ∀ i, HasWeakFDerivOn μ Ω (v i) (Dv i))
    (hlim : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i => eLpNorm (v i - u) p (μ.restrict K)) l (𝓝 0))
    (hDlim : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i => eLpNorm (Dv i - Du) p (μ.restrict K)) l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun i => preciseRepresentative μ (v i))
      (preciseRepresentative μ u) l Ω := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ _ => ⟨univ, univ_mem, eventually_bot⟩
  have hp0 : p ≠ 0 := (bot_le.trans_lt hp).ne'
  have hu : MemW1pLoc p Ω u μ := memW1pLoc_iff.2
    ⟨memLpLoc_of_tendsto_eLpNorm hp0 (fun i => (hv i).memLpLoc) hlim, Du, hDu,
      memLpLoc_of_tendsto_eLpNorm hp0 (fun i => (hv i).memLpLoc_of_hasWeakFDerivOn (hDv i)) hDlim⟩
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact Ω.isOpen).2 fun K hKΩ hK => ?_
  obtain ⟨C, K', hK', -, hK'Ω, hC⟩ :=
    HasWeakFDerivOn.exists_enorm_preciseRepresentative_le_of_isCompact (μ := μ) hp hK hKΩ
  have hzero : Tendsto (fun i => C * (eLpNorm (v i - u) p (μ.restrict K') +
      eLpNorm (Dv i - Du) p (μ.restrict K'))) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((hlim K' hK'Ω hK').add (hDlim K' hK'Ω hK'))
      (Or.inr (ENNReal.coe_ne_top (r := C)))
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with i hi x hx
  rw [edist_comm, eDist_eq_eNorm_sub, ← Pi.sub_apply,
    ← (hv i).eqOn_preciseRepresentative_sub hp hu (hKΩ hx)]
  exact (hC ((hDv i).sub hDu) x hx).trans_lt hi

end Representative

end TauCeti
