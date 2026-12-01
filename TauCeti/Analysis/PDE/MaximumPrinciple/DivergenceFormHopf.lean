/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.LpDrift
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Annulus
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.Instances.Matrix

/-!
# Hopf's boundary-point lemma on the unit annulus

This file proves Hopf's boundary-point lemma for divergence-form weak supersolutions in a normal
form, on the annulus `D = {1/2 < ‖z‖ < 1}` of `ℝ^{n+1}` (`TauCeti.PDE.unitAnnulus`), with
coefficients close to a constant matrix and small lower-order terms. The general lemma at a point
of the sphere of an interior ball, in
`TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf.Ball`, is reduced to it by rescaling.

Let `b` be uniformly elliptic and `α`-Hölder, `0 < α < 1`, close to a matrix `A`, let `β ∈ L^q(D)`
be a drift and `0 ≤ c ∈ L^{q/2}(D)` a mass coefficient in the Morrey space `L^{1, n + α}(D)`,
`q > max 2 (n + 1)`, with all three small. Let `uε` be a weak supersolution of
`-div (b ∇uε) + β · ∇uε + c uε ≥ 0` on `D` with a continuous representative `ĝ` such that
`ĝ ≥ s₀` on the outer sphere, `ĝ ≥ s₀ + θ Φ` on the inner sphere and `c s₀ ≤ 0`, where
`Φ(z) = e^{-κ‖z‖²} - e^{-κ}` is the Gaussian barrier (`TauCeti.PDE.gaussBarrier`). Then `ĝ` grows
linearly into `D` at every point `ν` of the outer sphere:
`s₀ + θ κ e^{-κ} t / 2 ≤ ĝ ((1 - t) ν)` for `0 < t < 1/2`
(`TauCeti.PDE.exists_add_mul_le_of_forall_energyFormH1_nonneg_unitAnnulus`).

## The argument

For `κ` large, `Φ` is a strict classical subsolution of `div (A ∇·)` with margin `λ κ e^{-κ}`;
unlike Rosales we use this explicit barrier, so `A` need not be symmetric. Lax–Milgram gives
corrections `ψ, χ ∈ H¹₀(D)` with `-div (b ∇ψ) = div ((b - A) ∇Φ)` and
`-div (b ∇χ) = -((B + 2) |β| + 2 c)`, where `B` bounds `|∇Φ|`. Morrey's global `C^{1,α}` estimate
on `D` with data in `L^q` and in the Morrey space
(`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le`), fed by the
energy bounds, makes `∇ψ` and `∇χ` small, so that `s₀ + θ (Φ + ψ + χ)` is a weak subsolution:
`χ` absorbs the drift term `β · ∇(Φ + ψ + χ)` and the mass term `c (Φ + ψ + χ)`. The weak
comparison principle with a drift in `L^q` and an unbounded nonnegative mass coefficient
(`TauCeti.PDE.UniformlyEllipticOn.value_le_of_memLp_drift_of_nonneg_of_measure_ne_top`) gives
`s₀ + θ (Φ + ψ + χ) ≤ ĝ` on `D`, and the corrections have Lipschitz representatives vanishing at `ν`
with small constants.

## References

* L. Rosales, *Generalizing Hopf's boundary point lemma*, Canad. Math. Bull. **62** (2019),
  arXiv:1806.07003, Lemmas 3.1 and 3.2 and the proof of Theorem 4.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 3.4 (the classical barrier), Theorem 8.1 and the remark after Theorem 8.16 (the weak
  maximum principle with drifts in `L^q`) and Theorem 8.33 (the global `C^{1,α}` estimate).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace MeasureTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The unit annulus and its boundary chart at a point of the outer sphere -/

/-- The open annulus `{z | 1/2 < ‖z‖ < 1}` of `ℝⁿ⁺¹`, on which Hopf's lemma is proved in normal
form. -/
def unitAnnulus : Opens E :=
  ⟨ball 0 1 ∩ (closedBall 0 (1 / 2))ᶜ, isOpen_ball.inter isClosed_closedBall.isOpen_compl⟩

/-- The unit annulus as a set. -/
@[simp]
theorem coe_unitAnnulus :
    (unitAnnulus (n := n) : Set E) = ball 0 1 ∩ (closedBall 0 (1 / 2))ᶜ :=
  (rfl)

/-- A point lies in the unit annulus exactly when its norm lies in `(1/2, 1)`. -/
theorem mem_unitAnnulus {z : E} :
    z ∈ (unitAnnulus (n := n) : Set E) ↔ ‖z‖ < 1 ∧ 1 / 2 < ‖z‖ := by
  simp [coe_unitAnnulus]

/-- The unit annulus lies in the open unit ball. -/
theorem unitAnnulus_subset_ball : (unitAnnulus (n := n) : Set E) ⊆ ball 0 1 :=
  fun _ hz => mem_ball_zero_iff.2 (mem_unitAnnulus.1 hz).1

private theorem unitAnnulus_subset_closedBall : (unitAnnulus (n := n) : Set E) ⊆ closedBall 0 1 :=
  unitAnnulus_subset_ball.trans ball_subset_closedBall

private theorem closure_unitAnnulus_subset :
    closure (unitAnnulus (n := n) : Set E) ⊆ closedBall 0 1 :=
  (closure_mono unitAnnulus_subset_ball).trans closure_ball_subset_closedBall

private theorem volume_unitAnnulus_ne_top : volume (unitAnnulus (n := n) : Set E) ≠ ⊤ :=
  measure_ne_top_of_subset unitAnnulus_subset_ball measure_ball_lt_top.ne

private instance : IsFiniteMeasure (volume.restrict (unitAnnulus (n := n) : Set E)) :=
  isFiniteMeasure_restrict.2 volume_unitAnnulus_ne_top

private theorem aestronglyMeasurable_restrict_unitAnnulus
    {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hbc : ContinuousOn b (closedBall 0 1)) :
    AEStronglyMeasurable b (volume.restrict (unitAnnulus (n := n) : Set E)) :=
  (hbc.mono unitAnnulus_subset_closedBall).aestronglyMeasurable unitAnnulus.isOpen.measurableSet

/-! ### The Gaussian barrier on the annulus -/

/-- The Gaussian barrier `exp (-κ ‖z‖²) - exp (-κ)`, which vanishes on the unit sphere. For each
constant matrix `A` elliptic with constant `λ > 0` and trace at most `T`, it is a strict
subsolution of `div (A ∇·)` on the annulus `unitAnnulus` once `κ ≥ 1` and
`2 |T| + λ ≤ λ κ`; so the required `κ` depends on `λ` and `T`. -/
def gaussBarrier (κ : ℝ) (z : E) : ℝ :=
  Real.exp (-κ * ‖z‖ ^ 2) - Real.exp (-κ)

/-- The defining formula of `gaussBarrier`. -/
theorem gaussBarrier_apply (κ : ℝ) (z : E) :
    gaussBarrier κ z = Real.exp (-κ * ‖z‖ ^ 2) - Real.exp (-κ) :=
  (rfl)

private theorem contDiff_gaussBarrier (κ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussBarrier (n := n) κ) := by
  have h : ContDiff ℝ k fun z : E => -κ * ‖z‖ ^ 2 := contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (Real.contDiff_exp.comp h).sub contDiff_const

/-- On the annulus the Gaussian barrier is a strict classical subsolution of `div (A ∇·)`, with
margin `λ κ e^{-κ}`, once `κ ≥ 1` is large compared with the trace of `A` over its ellipticity
constant. -/
private theorem mul_exp_neg_le_divMatrixGradient_gaussBarrier
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam T κ : ℝ} (hlam : 0 ≤ lam)
    (hA : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (hT : A.trace ≤ T) (hκ : 1 ≤ κ)
    (hκT : 2 * |T| + lam ≤ lam * κ) {z : E} (hz : 1 / 2 ≤ ‖z‖) (hz1 : ‖z‖ ≤ 1) :
    lam * κ * Real.exp (-κ) ≤ divMatrixGradient (fun _ => A) (gaussBarrier κ) z := by
  -- The second derivatives of the barrier are those of `exp (-κ ‖·‖²)`, computed explicitly.
  have hD : fderiv ℝ (gaussBarrier (n := n) κ) = fderiv ℝ fun w : E => Real.exp (-κ * ‖w‖ ^ 2) :=
    funext fun w => fderiv_sub_const _
  have hformula := sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq A κ 0 z 0
  simp only [sub_zero, map_zero, add_zero, inner_zero_right, mul_zero, WithLp.ofLp_zero]
    at hformula
  have h : lam * κ * Real.exp (-κ) ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (gaussBarrier κ)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [hD, hformula]
    have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
    have hexp : Real.exp (-κ) ≤ Real.exp (-κ * ‖z‖ ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hz2 (zero_le_one.trans hκ)])
    have hT' : A.trace ≤ |T| := hT.trans (le_abs_self T)
    -- The factor `4 κ² Q(z) - 2 κ tr A` is at least `λ κ`, since `Q(z) ≥ λ ‖z‖² ≥ λ / 4`.
    have hQ : lam / 4 ≤ A.toQuadraticForm' z :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ ‖z‖ ^ 2 by nlinarith) hlam])
        (hA z)
    have hfac : lam * κ ≤ 4 * κ ^ 2 * A.toQuadraticForm' z - 2 * κ * A.trace := by
      nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2),
        mul_le_mul_of_nonneg_left hT' (by linarith : (0 : ℝ) ≤ 2 * κ),
        mul_le_mul_of_nonneg_left hκT (by linarith : (0 : ℝ) ≤ κ)]
    calc lam * κ * Real.exp (-κ) ≤ lam * κ * Real.exp (-κ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
  have hdiff : Differentiable ℝ (fderiv ℝ (gaussBarrier (n := n) κ)) :=
    ((contDiff_gaussBarrier κ (k := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply (Omega := ⊤)
    ((contDiff_gaussBarrier κ).contDiffOn) (mem_univ z)]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [fderiv_clm_apply (hdiff z) (differentiableAt_const _)]
  simp

/-- **The barrier is a strict weak subsolution.** A Sobolev function on the annulus equal to the
Gaussian barrier satisfies `∫ ⟨A ∇Φ, ∇v⟩ ≤ -λ κ e^{-κ} ∫ v` for every nonnegative `v ∈ H¹₀`. -/
private theorem energyFormH1_gaussBarrier_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam T κ : ℝ} (hlam : 0 ≤ lam) (hA : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hT : A.trace ≤ T) (hκ : 1 ≤ κ) (hκT : 2 * |T| + lam ≤ lam * κ)
    {W : W1p volume (unitAnnulus (n := n)) 2}
    (hW : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    (v : W1p0 volume (unitAnnulus (n := n)) 2)
    (hv : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      0 ≤ W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z) :
    energyFormH1 (fun _ => A) 0 0 W (v : W1p volume (unitAnnulus (n := n)) 2) ≤
      -(lam * κ * Real.exp (-κ)) * ∫ z in (unitAnnulus (n := n) : Set E),
        W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z := by
  set f : E → ℝ := fun z => -divMatrixGradient (fun _ => A) (gaussBarrier κ) z
  have hcont : ContinuousOn f (closedBall 0 1) :=
    (continuousOn_divMatrixGradient (Omega := ⊤) (A := A)
      (contDiff_gaussBarrier (n := n) κ).contDiffOn).neg.mono (subset_univ _)
  have hf : MemLp f 2 (volume.restrict (unitAnnulus (n := n) : Set E)) :=
    hcont.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      unitAnnulus.isOpen.measurableSet unitAnnulus_subset_closedBall 2
  have hweak := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (memLp_energyIntegrand_const_zero_zero A) (hf.toLp f) W).2 (fun φ => by
      rw [ContDiffOn.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
        (contDiff_gaussBarrier κ).contDiffOn
        (fun i => ((contDiff_gaussBarrier (k := 2) κ).contDiffOn).matrixBilinearForm_gradient _) hW
        φ, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with z hz
      rw [hz]
      simp [f, mul_comm]) v
  rw [hweak, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
    (((Lp.memLp _).integrable one_le_two).const_mul _) ?_
  filter_upwards [hf.coeFn_toLp, hv, ae_restrict_mem unitAnnulus.isOpen.measurableSet]
    with z hz hvz hzD
  rw [hz]
  have hmargin := mul_exp_neg_le_divMatrixGradient_gaussBarrier hlam hA hT hκ hκT
    (mem_unitAnnulus.1 hzD).2.le (mem_unitAnnulus.1 hzD).1.le
  simp only [f]
  nlinarith

/-! ### The correction of the frozen barrier -/

private theorem contDiff_gradient_gaussBarrier (κ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (∇ (gaussBarrier (n := n) κ)) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((contDiff_gaussBarrier κ (k := k + 1)).fderiv_right le_rfl)

/-- On the closed unit ball the gradient of the barrier is bounded and Hölder continuous. -/
private theorem exists_holderOnWith_gradient_gaussBarrier (κ : ℝ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K B : ℝ≥0, HolderOnWith K α (∇ (gaussBarrier (n := n) κ)) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : E) 1, ‖∇ (gaussBarrier κ) z‖ ≤ B := by
  have hc : ContDiff ℝ 1 (∇ (gaussBarrier (n := n) κ)) := contDiff_gradient_gaussBarrier κ
  obtain ⟨L, hL⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1)
    (isCompact_closedBall 0 1)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  exact ⟨_, B.toNNReal, hL.holderOnWith_of_norm_le
    (fun z hz => (hB z hz).trans (Real.le_coe_toNNReal B)) hα,
    fun z hz => (hB z hz).trans (Real.le_coe_toNNReal B)⟩

/-- The correction field `(b - A) ∇Φ`: the defect of the barrier `Φ` for the frozen matrix `A`
when tested against the coefficients `b`. -/
private def correctionField (b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (κ : ℝ) (z : E) : E :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (b z - A) (∇ (gaussBarrier κ) z)

private theorem inner_correctionField (b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (κ : ℝ) (z η : E) :
    ⟪correctionField b A κ z, η⟫_ℝ = matrixBilinearForm (b z) η (∇ (gaussBarrier κ) z) -
      matrixBilinearForm A η (∇ (gaussBarrier κ) z) := by
  rw [correctionField, real_inner_comm, Matrix.inner_toEuclideanCLM, matrixBilinearForm_apply,
    matrixBilinearForm_apply, Matrix.sub_mulVec, dotProduct_sub]

/-- The correction field is small with the oscillation of `b` about `A`: if
`‖b - A‖ ≤ η` and `b` is `α`-Hölder with constant at most `η` on the closed unit ball, the field
is bounded by `η B` and `α`-Hölder with constant `η (K + B)`, for the bound `B` and Hölder
constant `K` of the gradient of the barrier. -/
private theorem holderOnWith_correctionField {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {κ : ℝ} {α K B Kb : ℝ≥0} {η : ℝ}
    (hK : HolderOnWith K α (∇ (gaussBarrier (n := n) κ)) (closedBall 0 1))
    (hB : ∀ z ∈ closedBall (0 : E) 1, ‖∇ (gaussBarrier κ) z‖ ≤ B)
    (hb : HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1))
    (hKb : (Kb : ℝ) ≤ η)
    (hbA : ∀ z ∈ closedBall (0 : E) 1, ‖matrixBilinearForm (b z) - matrixBilinearForm A‖ ≤ η) :
    HolderOnWith (η * (K + B)).toNNReal α (correctionField b A κ) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : E) 1, ‖correctionField b A κ z‖ ≤ η * B := by
  have hη : 0 ≤ η := Kb.coe_nonneg.trans hKb
  have hnorm (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ = ‖matrixBilinearForm M‖ :=
    (norm_matrixBilinearForm_eq_norm_toEuclideanCLM M).symm
  have hf : HolderOnWith Kb α (fun z => Matrix.toEuclideanCLM (𝕜 := ℝ) (b z - A))
      (closedBall 0 1) :=
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, hnorm, matrixBilinearForm_sub]
      simpa only [dist_eq_norm] using hb.dist_le hx hy
  have hfn : ∀ z ∈ closedBall (0 : E) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (b z - A)‖ ≤ η.toNNReal := fun z hz => by
    rw [hnorm, matrixBilinearForm_sub, Real.coe_toNNReal _ hη]
    exact hbA z hz
  have h := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderOnWith_comp₂ hf hK hfn hB
  refine ⟨h.mono_const ?_, fun z hz => ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rw [Real.coe_toNNReal _ hη]
    have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h0 : 0 ≤ η * K + B * Kb := by positivity
    calc ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ * (η * K + B * Kb) ≤ 1 * (η * K + B * η) :=
          mul_le_mul hid (by gcongr) h0 zero_le_one
      _ = η * (K + B) := by ring
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hnorm, matrixBilinearForm_sub]
    exact mul_le_mul (hbA z hz) (hB z hz) (norm_nonneg _) hη

/-- The energy form of coefficients uniformly elliptic on the annulus is coercive on `H¹₀`, with
constant `λ / 10` from the Poincaré inequality in the unit ball. -/
private theorem div_ten_mul_norm_sq_le_energyFormH1 {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (hb : UniformlyEllipticOn (unitAnnulus (n := n) : Set E) b lam Lam)
    (hm : AEStronglyMeasurable b (volume.restrict (unitAnnulus (n := n) : Set E)))
    (w : W1p0 volume (unitAnnulus (n := n)) 2) :
    lam / 10 * ‖w‖ ^ 2 ≤
      energyFormH1 b 0 0 (w : W1p volume unitAnnulus 2) (w : W1p volume unitAnnulus 2) := by
  have h := hb.mul_norm_sq_le_energyFormH1_self_of_subset_ball (b := 0) (c := 0) (beta := 0)
    (gamma := 0) hm aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => le_rfl) unitAnnulus_subset_ball w.property
  refine (le_of_eq ?_).trans h
  have := hb.pos
  congr 1
  field_simp
  ring

/-- **The correction.** For coefficients `b`, uniformly elliptic and continuous on the closed unit
ball, there is `ψ ∈ H¹₀` of the annulus solving `-div (b ∇ψ) = div ((b - A) ∇Φ)`, with
`‖ψ‖ ≤ (λ / 10)⁻¹ ‖(b - A) ∇Φ‖_{L²}`. -/
private theorem exists_correction_of_uniformlyEllipticOn
    {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {κ lam Lam : ℝ} (hb : UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam)
    (hbc : ContinuousOn b (closedBall 0 1))
    (hH : ContinuousOn (correctionField b A κ) (closedBall 0 1)) :
    ∃ ψ : W1p0 volume (unitAnnulus (n := n)) 2,
      (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
        energyFormH1 b 0 0 (ψ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
          -∫ z in (unitAnnulus (n := n) : Set E),
            ⟪correctionField b A κ z, W1p.gradient (v : W1p volume unitAnnulus 2) z⟫_ℝ) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ z ∈ closedBall (0 : E) 1, ‖correctionField b A κ z‖ ≤ M) →
        ‖ψ‖ ≤ 10 / lam * ((measureUnivNNReal (volume.restrict (unitAnnulus (n := n) : Set E)) : ℝ) ^
          ((2 : ℝ≥0∞).toReal⁻¹) * M) := by
  have hbD := hb.mono_set unitAnnulus_subset_closedBall
  have hm := aestronglyMeasurable_restrict_unitAnnulus hbc
  have hHL : MemLp (correctionField b A κ) 2 (volume.restrict (unitAnnulus (n := n) : Set E)) :=
    hH.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      unitAnnulus.isOpen.measurableSet unitAnnulus_subset_closedBall 2
  obtain ⟨ψ, hψ⟩ := hbD.exists_forall_energyFormH1_eq_divergence_of_measure_ne_top hm
    volume_unitAnnulus_ne_top hHL
  refine ⟨ψ, hψ, fun M hM hHM => ?_⟩
  have := hb.pos
  -- The `L²` norm of the field is at most `V M`; the energy estimate then gives
  -- `(λ / 10) ‖ψ‖ ≤ ‖H‖_{L²}`.
  have hL2 : ‖hHL.toLp (correctionField b A κ)‖ ≤
      (measureUnivNNReal (volume.restrict (unitAnnulus (n := n) : Set E)) : ℝ) ^
        ((2 : ℝ≥0∞).toReal⁻¹) * M := by
    refine Lp.norm_le_of_ae_bound hM ?_
    filter_upwards [hHL.coeFn_toLp, ae_restrict_mem unitAnnulus.isOpen.measurableSet]
      with z h1 h2
    rw [h1]
    exact hHM z (unitAnnulus_subset_closedBall h2)
  have h := norm_sub_le_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (hbD.memLp_energyIntegrand_zero_zero hm) (by positivity : 0 < lam / 10)
    (div_ten_mul_norm_sq_le_energyFormH1 hbD hm) (b := 0) (c := 0) (g := 0)
    (ℓ := divergenceForcing (hHL.toLp (correctionField b A κ)))
    (by rw [sub_zero]; exact ψ.property)
    fun v => by rw [hψ v, divergenceForcing_toLp_apply]
  rw [sub_zero, norm_zero, mul_zero, add_zero, Submodule.norm_coe] at h
  calc ‖ψ‖ ≤ ‖hHL.toLp (correctionField b A κ)‖ / (lam / 10) :=
        h.trans (div_le_div_of_nonneg_right (norm_divergenceForcing_le _) (by positivity))
    _ = 10 / lam * ‖hHL.toLp (correctionField b A κ)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- **The `C^{1,β}` estimate on the annulus.** For exponents as in
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded`, there is `C ≥ 0` such that for
coefficients `b`, uniformly elliptic on the closed unit ball and `α`-Hölder there with constant at
most one, every solution `w ∈ H¹₀` on the annulus of `-div (b ∇w) = f - div G`, with `G`
`α`-Hölder with constant `K_G` on the closed unit ball and `f ∈ L^q`, has gradient bounded by
`C (K_G + ‖f‖_{L^q} + ‖w‖)` almost everywhere. The annulus has smooth boundary
(`TauCeti.exists_affineIsometryEquiv_graph_of_mem_frontier_annulus`), so this is the global
estimate on a domain with `C^{1,α}` boundary. -/
private theorem exists_ae_norm_gradient_le {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hα1 : α ≤ 1) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (lam Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : W1p0 volume (unitAnnulus (n := n)) 2}
      {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E} {f : E → ℝ} {Kb KG : ℝ≥0},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam →
      HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1) → (Kb : ℝ) ≤ 1 →
      HolderOnWith KG α G (closedBall 0 1) →
      MemLp f q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ φ : 𝓓(unitAnnulus (n := n), ℝ), energyFormH1 b 0 0 (w : W1p volume unitAnnulus 2)
          (W1p.ofTestFunctionₗ volume unitAnnulus 2 φ) =
        (∫ z in (unitAnnulus (n := n) : Set E), ⟪G z, ∇ (φ : E → ℝ) z⟫_ℝ) +
          ∫ z in (unitAnnulus (n := n) : Set E), f z * φ z) →
      ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
        ‖W1p.gradient (w : W1p volume unitAnnulus 2) z‖ ≤
          C * (KG + (eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
            ‖w‖) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_isBounded hβ hβ1 hβα hq hβq
    (Ω := unitAnnulus (n := n)) (isBounded_ball.subset unitAnnulus_subset_ball)
    (fun x hx => by
      rw [coe_unitAnnulus] at hx
      simpa only [← SetLike.mem_coe, coe_unitAnnulus] using
        exists_affineIsometryEquiv_graph_of_mem_frontier_annulus (by norm_num) (by norm_num) hx
          hα1) lam Lam 1
  refine ⟨C, hC, fun {w b G f Kb KG} hb hbh hKb hG hf hw => ?_⟩
  obtain ⟨g, hg, -, hgb⟩ := H (hb.mono_set closure_unitAnnulus_subset)
    (hbh.mono closure_unitAnnulus_subset) hKb (hG.mono closure_unitAnnulus_subset) hf hw
  filter_upwards [hg, ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z hz hzD
  rw [hz]
  exact hgb z (subset_closure hzD)

/-- A function `w ∈ H¹₀` of the annulus with gradient bounded by `L` has a representative that is
`L`-Lipschitz on `B(ν, 3)`, which contains the closed unit ball, vanishes at the point `ν` of the
unit sphere, and is therefore bounded by `2 L` on the closed unit ball. -/
private theorem exists_lipschitzOnWith_of_ae_norm_gradient_le (ν : E) (hν : ‖ν‖ = 1) {L : ℝ}
    (hL : 0 ≤ L) (w : W1p0 volume (unitAnnulus (n := n)) 2)
    (hw : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (w : W1p volume unitAnnulus 2) z‖ ≤ L) :
    ∃ w' : E → ℝ, W1p.value (w : W1p volume unitAnnulus 2) =ᵐ[volume.restrict
        (unitAnnulus (n := n) : Set E)] w' ∧ LipschitzOnWith L.toNNReal w' (ball ν 3) ∧
      w' ν = 0 ∧ ∀ z ∈ closedBall (0 : E) 1, |w' z| ≤ 2 * L := by
  obtain ⟨w', hae, hLip, h0⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closedBall unitAnnulus_subset_closedBall w (x := ν)
    (by rw [closure_compl, interior_closedBall _ one_ne_zero]; simp [hν])
    (by norm_num : (0 : ℝ) < 3) (M := L.toNNReal) (by
      filter_upwards [(ae_restrict_iff' unitAnnulus.isOpen.measurableSet).1 hw] with z hz hzD
      exact (hz hzD.1).trans (Real.le_coe_toNNReal _))
  refine ⟨w', hae, hLip, h0, fun z hz => ?_⟩
  have hzν : dist z ν ≤ 2 := (dist_le_norm_add_norm z ν).trans (by
    rw [mem_closedBall_zero_iff] at hz
    linarith)
  have hd := hLip.dist_le_mul z (mem_ball.2 (by linarith)) ν (mem_ball_self (by norm_num))
  rw [h0, dist_zero_right, Real.norm_eq_abs, Real.coe_toNNReal _ hL] at hd
  nlinarith

/-- **The correction of the barrier.** Fix a point `ν` of the unit sphere, an exponent
`0 < α ≤ 1`, ellipticity constants and `κ`. There is `C ≥ 0` such that for every coefficient field
`b`, uniformly elliptic on the closed unit ball with these constants and `α`-Hölder there with
constant at most `η ≤ 1`, and every matrix `A` with `‖b - A‖ ≤ η` there, the correction
`ψ ∈ H¹₀` of `exists_correction_of_uniformlyEllipticOn` has gradient bounded by `C η` almost
everywhere, and a representative that is `C η`-Lipschitz on `B(ν, 3)`, vanishes at `ν`, and is
bounded by `C η` on the closed unit ball. This combines the energy bound for `ψ` with the
`C^{1,β}` estimate on the annulus. -/
private theorem exists_correction (ν : E) (hν : ‖ν‖ = 1) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Kb : ℝ≥0} {η : ℝ},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam →
      HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1) → (Kb : ℝ) ≤ η →
      η ≤ 1 → (∀ z ∈ closedBall (0 : E) 1,
        ‖matrixBilinearForm (b z) - matrixBilinearForm A‖ ≤ η) →
      ∃ ψ : W1p0 volume (unitAnnulus (n := n)) 2, ∃ ψ' : E → ℝ,
        (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
          energyFormH1 b 0 0 (ψ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
            -∫ z in (unitAnnulus (n := n) : Set E),
              ⟪correctionField b A κ z, W1p.gradient (v : W1p volume unitAnnulus 2) z⟫_ℝ) ∧
        W1p.value (ψ : W1p volume unitAnnulus 2) =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
          ψ' ∧ LipschitzOnWith (C * η).toNNReal ψ' (ball ν 3) ∧ ψ' ν = 0 ∧
        (∀ z ∈ closedBall (0 : E) 1, |ψ' z| ≤ C * η) ∧
        ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          ‖W1p.gradient (ψ : W1p volume unitAnnulus 2) z‖ ≤ C * η := by
  obtain ⟨K, B, hK, hB⟩ := exists_holderOnWith_gradient_gaussBarrier (n := n) κ hα1
  set β : ℝ≥0 := min α (1 / 2)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨κ', hκ', H⟩ := exists_ae_norm_gradient_le (n := n) hβ hβ1 (min_le_left _ _) hα1
    (q := ⊤) le_top (by simp [hβ1.le]) lam Lam
  -- The volume factor in the `L²` bound of the correction field.
  set V : ℝ := (measureUnivNNReal (volume.restrict (unitAnnulus (n := n) : Set E)) : ℝ) ^
    ((2 : ℝ≥0∞).toReal⁻¹)
  have : 0 ≤ V := by positivity
  set C₁ := κ' * ((K + B) + 10 / lam * (V * B))
  refine ⟨2 * C₁, by positivity, fun {b A Kb η} hb hbh hKb hη1 hbA => ?_⟩
  have hη : 0 ≤ η := Kb.coe_nonneg.trans hKb
  obtain ⟨hHh, hHb⟩ := holderOnWith_correctionField (κ := κ) hK hB hbh hKb hbA
  obtain ⟨ψ, hψ, hψn⟩ := exists_correction_of_uniformlyEllipticOn hb
    (continuousOn_of_continuousOn_matrixBilinearForm (hbh.continuousOn hα)) (hHh.continuousOn hα)
  have hψb := hψn (η * B) (by positivity) hHb
  -- The `C^{1,β}` estimate on the annulus for `-div (b ∇ψ) = -div (-(b - A) ∇Φ)`.
  have hgrad := H (w := ψ) (b := b) (G := -correctionField b A κ) (f := 0)
    (Kb := Kb) (KG := (η * (K + B)).toNNReal) hb hbh (hKb.trans hη1) hHh.neg MemLp.zero
    (fun φ => by
      rw [hψ ⟨W1p.ofTestFunctionₗ volume unitAnnulus 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
      simp only [Pi.neg_apply, inner_neg_left, integral_neg, Pi.zero_apply, zero_mul,
        integral_zero, add_zero]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with z hz
      rw [W1p.gradient_ofTestFunctionₗ, hz])
  have hC₁ : 0 ≤ C₁ * η := mul_nonneg (by positivity) hη
  have hgrad' : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (ψ : W1p volume unitAnnulus 2) z‖ ≤ C₁ * η := by
    filter_upwards [hgrad] with z hz
    refine hz.trans ?_
    rw [Real.coe_toNNReal _ (by positivity), eLpNorm_zero, ENNReal.toReal_zero, add_zero]
    calc κ' * (η * (K + B) + ‖ψ‖) ≤ κ' * (η * (K + B) + 10 / lam * (V * (η * B))) := by
          gcongr
      _ = C₁ * η := by ring
  obtain ⟨ψ', hae, hLip, h0, hbd⟩ := exists_lipschitzOnWith_of_ae_norm_gradient_le ν hν hC₁ ψ hgrad'
  refine ⟨ψ, ψ', hψ, hae, hLip.weaken (Real.toNNReal_le_toNNReal (by linarith)), h0,
    fun z hz => (hbd z hz).trans_eq (by ring), ?_⟩
  filter_upwards [hgrad'] with z hz
  linarith

/-- The exponent `q / 2` of the mass coefficient, for `q > max 2 (n + 1)`: it is finite, larger than
one, and larger than the dual Sobolev exponent `2 (n + 1) / (n + 3)`, so that `L^{q/2}` functions
act on `H¹₀`. -/
private theorem half_exponent {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal) :
    ((q / 2).toNNReal : ℝ≥0∞) = q / 2 ∧ 1 < (q / 2).toNNReal ∧
      (Module.finrank ℝ E : ℝ) * (2 - (q / 2).toNNReal) < 2 * (q / 2).toNNReal := by
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hqtop : q ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hq0).2.ne
  have hq2r : 2 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).2 hq2
  have hr : (((q / 2).toNNReal : ℝ≥0) : ℝ) = q.toReal / 2 := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine ⟨ENNReal.coe_toNNReal (ENNReal.div_ne_top hqtop two_ne_zero), ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, hr, NNReal.coe_one]
    linarith
  · rw [hr, finrank_euclideanSpace_fin]
    push_cast
    exact mul_two_sub_lt_two_mul_of_lt_two_mul (by positivity) (by linarith) (by linarith)

/-- The cast form `card (Fin (n + 1)) < q` of `n + 1 < q`, as the comparison principle and the
Sobolev embedding state it. -/
private theorem card_fin_lt_toReal {q : ℝ≥0∞} (hqn : (n : ℝ) + 1 < q.toReal) :
    ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ) < q.toReal := by
  rw [Fintype.card_fin]; push_cast; exact hqn

/-- For `c ∈ L^{q/2}` of the annulus, `q > max 2 (n + 1)`, an essentially bounded `u` and
`v ∈ H¹₀` of the annulus, the mass pairing `c u v` is integrable. -/
private theorem integrable_mul_mul_value {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    {c u : E → ℝ} (hc : MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hu : MemLp u ⊤ (volume.restrict (unitAnnulus (n := n) : Set E)))
    (v : W1p0 volume (unitAnnulus (n := n)) 2) :
    Integrable (fun z => c z * u z * W1p.value (v : W1p volume unitAnnulus 2) z)
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
  obtain ⟨hr, hr1, hrn⟩ := half_exponent hq2 hqn
  have hcu : MemLp (fun z => c z * u z) ((q / 2).toNNReal)
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    rw [hr]
    exact hc.fun_mul hu
  exact W1p0.integrable_mul_value_of_memLp volume_unitAnnulus_ne_top hr1 hrn hcu v

/-- On the annulus, for `q > max 2 (n + 1)`, there is `V ≥ 0` with
`‖f + h‖_{L^{q/2}} ≤ V ‖f‖_{L^q} + ‖h‖_{L^{q/2}}` for all `f ∈ L^q` and `h ∈ L^{q/2}`. -/
private theorem exists_toReal_eLpNorm_add_le {q : ℝ≥0∞} (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {f h : E → ℝ},
      MemLp f q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      MemLp h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (eLpNorm (fun z => f z + h z) (q / 2)
        (volume.restrict (unitAnnulus (n := n) : Set E))).toReal ≤
        V * (eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
          (eLpNorm h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal := by
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hr, hr1, -⟩ := half_exponent hq2 hqn
  have hq2le : (1 : ℝ≥0∞) ≤ q / 2 := by
    rw [← hr]
    exact_mod_cast hr1.le
  set μ := volume.restrict (unitAnnulus (n := n) : Set E)
  have hVt : μ univ ^ (1 / (q / 2).toReal - 1 / q.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le (half_pos hq0) (half_le_self hq0.le)
  refine ⟨(μ univ ^ (1 / (q / 2).toReal - 1 / q.toReal)).toReal, ENNReal.toReal_nonneg,
    fun {f h} hf hh => ?_⟩
  have hfq : MemLp f (q / 2) μ := hf.mono_exponent ENNReal.half_le_self
  -- Minkowski's inequality in `L^{q/2}`, then Hölder's inequality `‖f‖_{q/2} ≤ V ‖f‖_q`.
  calc (eLpNorm (fun z => f z + h z) (q / 2) μ).toReal
      ≤ (eLpNorm f (q / 2) μ + eLpNorm h (q / 2) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfq.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩)
          (eLpNorm_add_le (f := f) (g := h) hq2le)
    _ = (eLpNorm f (q / 2) μ).toReal + (eLpNorm h (q / 2) μ).toReal :=
        ENNReal.toReal_add hfq.eLpNorm_ne_top hh.eLpNorm_ne_top
    _ ≤ _ := by
        gcongr
        calc (eLpNorm f (q / 2) μ).toReal
            ≤ (eLpNorm f q μ * μ univ ^ (1 / (q / 2).toReal - 1 / q.toReal)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hVt)
                (eLpNorm_le_eLpNorm_mul_rpow_measure_univ ENNReal.half_le_self
                  hf.aestronglyMeasurable)
          _ = _ := by rw [ENNReal.toReal_mul, mul_comm]

/-- The final step of an energy estimate: from `C x² ≤ F x` with `C > 0` and `x, F ≥ 0`, the
bound `x ≤ F / C`. -/
private theorem le_div_of_mul_sq_le_mul {x C F : ℝ} (hC : 0 < C) (hF : 0 ≤ F) (hx : 0 ≤ x)
    (h : C * x ^ 2 ≤ F * x) : x ≤ F / C := by
  rcases hx.eq_or_lt with rfl | hpos
  · positivity
  · rw [le_div_iff₀ hC]
    nlinarith

/-- **The solution with a nonnegative datum in `L^q + L^{q/2}`.** Fix ellipticity constants and
an exponent `q > max 2 (n + 1)`. There is `C ≥ 0` such that for coefficients `b`, uniformly
elliptic and continuous on the closed unit ball, and nonnegative `f ∈ L^q`, `h ∈ L^{q/2}` of the
annulus, the solution `χ ∈ H¹₀` of `-div (b ∇χ) = -(f + h)` on the annulus is nonpositive and has
`‖χ‖ ≤ C (‖f‖_{L^q} + ‖h‖_{L^{q/2}})`. -/
private theorem exists_nonpos_solution {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f h : E → ℝ},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam → ContinuousOn b (closedBall 0 1) →
      MemLp f q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), 0 ≤ f z) →
      MemLp h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), 0 ≤ h z) →
      ∃ χ : W1p0 volume (unitAnnulus (n := n)) 2,
        (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
          energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
            -∫ z in (unitAnnulus (n := n) : Set E),
              (f z + h z) * W1p.value (v : W1p volume unitAnnulus 2) z) ∧
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          W1p.value (χ : W1p volume unitAnnulus 2) z ≤ 0) ∧
        ‖χ‖ ≤ C * ((eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
          (eLpNorm h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal) := by
  obtain ⟨hr, hr1, hrn⟩ := half_exponent hq2 hqn
  have hfin : volume (unitAnnulus (n := n) : Set E) ≠ ⊤ := volume_unitAnnulus_ne_top
  obtain ⟨CP, hCP, HP⟩ := W1p0.exists_norm_setIntegral_mul_value_le hfin hr1 hrn
  obtain ⟨V, hV, HV⟩ := exists_toReal_eLpNorm_add_le (n := n) hq2 hqn
  refine ⟨10 / lam * CP * (V + 1), by positivity, fun {b f h} hb hbc hf hf0 hh hh0 => ?_⟩
  have hbD := hb.mono_set unitAnnulus_subset_closedBall
  have hm := aestronglyMeasurable_restrict_unitAnnulus hbc
  have hF : MemLp (fun z => f z + h z) ((q / 2).toNNReal)
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    rw [hr]
    exact (hf.mono_exponent ENNReal.half_le_self).add hh
  obtain ⟨χ, hχ, -⟩ := hbD.existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp (c := 0)
    (gamma := 0) hm aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hfin hr1
    (by simpa using hrn) hF.neg
  have hχ' : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          (f z + h z) * W1p.value (v : W1p volume unitAnnulus 2) z :=
    fun v => by
      rw [hχ v, ← integral_neg]
      simp only [Pi.neg_apply, neg_mul]
  have hcoer := div_ten_mul_norm_sq_le_energyFormH1 hbD hm
  -- `χ ≤ 0`, since `-div (b ∇χ) = -(f + h) ≤ 0` and `χ` vanishes on the boundary.
  have hneg : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      W1p.value (χ : W1p volume unitAnnulus 2) z ≤ 0 :=
    value_nonpos_of_energyFormH1_nonpos (W1p.posPart_mem_w1p0Submodule (by norm_num) χ.property)
      (C := lam / 10) (by positivity) hcoer fun v hv => by
        rw [hχ' v, neg_nonpos]
        exact integral_nonneg_of_ae (by
          filter_upwards [hf0, hh0, hv] with z h1 h2 h3
          positivity)
  -- The energy bound `(λ / 10) ‖χ‖² ≤ -∫ (f + h) χ ≤ C_P ‖f + h‖_{L^{q/2}} ‖χ‖`.
  have hen : lam / 10 * ‖χ‖ ^ 2 ≤ CP * (eLpNorm (fun z => f z + h z) ((q / 2).toNNReal)
      (volume.restrict (unitAnnulus (n := n) : Set E))).toReal * ‖χ‖ := by
    refine (hcoer χ).trans ?_
    rw [hχ' χ]
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (HP hF χ))
  rw [hr] at hen
  have hFn := HV hf hh
  refine ⟨χ, hχ', hneg, ?_⟩
  set a := (eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  set e := (eLpNorm h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  calc ‖χ‖ ≤ CP * (eLpNorm (fun z => f z + h z) (q / 2)
        (volume.restrict (unitAnnulus (n := n) : Set E))).toReal / (lam / 10) :=
        le_div_of_mul_sq_le_mul (by positivity) (by positivity) (norm_nonneg χ) hen
    _ = 10 / lam * (CP * (eLpNorm (fun z => f z + h z) (q / 2)
        (volume.restrict (unitAnnulus (n := n) : Set E))).toReal) := by field_simp
    _ ≤ 10 / lam * CP * (V + 1) * (a + e) := by
        rw [mul_assoc (10 / lam * CP), ← mul_assoc (10 / lam)]
        gcongr
        nlinarith [hFn, (by positivity : 0 ≤ V * e), (by positivity : 0 ≤ a)]

/-- **The correction for the drift and the mass.** Fix a point `ν` of the unit sphere, an exponent
`0 < α < 1`, ellipticity constants and an exponent `q > max 2 (n + 1)`. There is `C ≥ 0` such that
for every coefficient field `b`, uniformly elliptic on the closed unit ball with these constants
and `α`-Hölder there with constant at most one, every nonnegative `f ∈ L^q` of the annulus and
every nonnegative `h ∈ L^{q/2}` of the annulus with Morrey norm `‖h‖_{L^{1, n + α}} ≤ K_h`, the
solution `χ ∈ H¹₀` of `-div (b ∇χ) = -(f + h)` on the annulus is nonpositive, has gradient bounded
by `L = C (‖f‖_{L^q} + ‖h‖_{L^{q/2}} + K_h)` almost everywhere, and has a representative that is
`L`-Lipschitz on `B(ν, 3)`, vanishes at `ν` and is bounded by `2 L` on the closed unit ball. -/
private theorem exists_drift_correction (ν : E) (hν : ‖ν‖ = 1) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Kb Kh : ℝ≥0}
      {f h : E → ℝ},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam →
      HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1) → (Kb : ℝ) ≤ 1 →
      MemLp f q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), 0 ≤ f z) →
      MemLp h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), 0 ≤ h z) →
      morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α) h ≤ Kh →
      ∃ χ : W1p0 volume (unitAnnulus (n := n)) 2, ∃ χ' : E → ℝ,
        (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
          energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
            -∫ z in (unitAnnulus (n := n) : Set E),
              (f z + h z) * W1p.value (v : W1p volume unitAnnulus 2) z) ∧
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          W1p.value (χ : W1p volume unitAnnulus 2) z ≤ 0) ∧
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          ‖W1p.gradient (χ : W1p volume unitAnnulus 2) z‖ ≤
            C * ((eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
              (eLpNorm h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
              Kh)) ∧
        W1p.value (χ : W1p volume unitAnnulus 2) =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
          χ' ∧ LipschitzOnWith (C * ((eLpNorm f q
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + (eLpNorm h (q / 2)
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kh)).toNNReal χ'
            (ball ν 3) ∧ χ' ν = 0 ∧
        ∀ z ∈ closedBall (0 : E) 1, |χ' z| ≤ 2 * (C * ((eLpNorm f q
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + (eLpNorm h (q / 2)
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kh)) := by
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hδ : 0 < 1 - ((n : ℝ) + 1) / q.toReal := by rw [sub_pos, div_lt_one hq0]; exact hqn
  set β : ℝ≥0 := min α (1 - ((n : ℝ) + 1) / q.toReal).toNNReal
  have hβ : 0 < β := lt_min hα (Real.toNNReal_pos.2 hδ)
  have hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal :=
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (Real.coe_toNNReal _ hδ.le).le
  -- Morrey's `C^{1,β}` estimate on the annulus, which has smooth boundary.
  obtain ⟨κ', hκ', H⟩ := exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le
    hβ (min_le_left _ _) hα1 hq2.le hβq (Ω := unitAnnulus (n := n))
    (isBounded_ball.subset unitAnnulus_subset_ball)
    (fun x hx => by
      rw [coe_unitAnnulus] at hx
      simpa only [← SetLike.mem_coe, coe_unitAnnulus] using
        exists_affineIsometryEquiv_graph_of_mem_frontier_annulus (by norm_num) (by norm_num) hx
          hα1.le) lam Lam 1
  obtain ⟨hr, hr1, hrn⟩ := half_exponent hq2 hqn
  have hfin : volume (unitAnnulus (n := n) : Set E) ≠ ⊤ := volume_unitAnnulus_ne_top
  obtain ⟨C₀, hC₀, H₀⟩ := exists_nonpos_solution (n := n) hq2 hqn hlam Lam
  set C₁ := κ' * (1 + C₀)
  refine ⟨C₁, by positivity, fun {b Kb Kh f h} hb hbh hKb hf hf0 hh hh0 hhM => ?_⟩
  obtain ⟨χ, hχ', hneg, hχn⟩ := H₀ hb
    (continuousOn_of_continuousOn_matrixBilinearForm (hbh.continuousOn hα)) hf hf0 hh hh0
  have hfq : MemLp f (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) :=
    hf.mono_exponent ENNReal.half_le_self
  -- Morrey's `C^{1,β}` estimate on the annulus for `-div (b ∇χ) = -f - h`.
  have hint : ∀ {k : E → ℝ}, MemLp k (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      ∀ φ : 𝓓(unitAnnulus (n := n), ℝ), Integrable (fun z => k z * φ z)
        (volume.restrict (unitAnnulus (n := n) : Set E)) := fun {k} hk φ => by
    refine (W1p0.integrable_mul_value_of_memLp hfin hr1 hrn (by rw [hr]; exact hk)
      ⟨W1p.ofTestFunctionₗ volume unitAnnulus 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).congr ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with z hz
    rw [hz]
  obtain ⟨g, hg, -, hgb⟩ := H (u := χ) (a := b) (G := 0) (f := fun z => -f z)
    (h := fun z => -h z) (Ka := Kb) (KG := 0) (Kh := Kh)
    (hb.mono_set closure_unitAnnulus_subset) (hbh.mono closure_unitAnnulus_subset) hKb
    (HolderWith.zero.holderOnWith _) hf.neg hh.aestronglyMeasurable.neg
    (morreyNormPow_neg.trans_le hhM) (fun φ => by
      rw [hχ' ⟨W1p.ofTestFunctionₗ volume unitAnnulus 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
      simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_add]
      rw [← integral_add (hint (k := fun z => -f z) hfq.neg φ) (hint (k := fun z => -h z) hh.neg φ),
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with z hz
      simp only [hz]
      ring)
  set a := (eLpNorm f q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  set e := (eLpNorm h (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  have hgrad : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (χ : W1p volume unitAnnulus 2) z‖ ≤ C₁ * (a + e + Kh) := by
    filter_upwards [hg, ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z hz hzD
    rw [hz]
    refine (hgb z (subset_closure hzD)).trans ?_
    have ha : (eLpNorm (fun z => -f z) q
        (volume.restrict (unitAnnulus (n := n) : Set E))).toReal = a := by
      simp only [a]
      exact congrArg ENNReal.toReal (eLpNorm_neg f q _)
    rw [ha, NNReal.coe_zero, zero_add]
    -- `κ' (a + K_h + C₀ (a + e)) ≤ κ' (1 + C₀) (a + e + K_h)`.
    calc κ' * (a + Kh + ‖χ‖) ≤ κ' * (a + Kh + C₀ * (a + e)) := by gcongr
      _ ≤ C₁ * (a + e + Kh) := by
        rw [mul_assoc]
        gcongr
        nlinarith [(by positivity : 0 ≤ e), (by positivity : 0 ≤ C₀ * (Kh : ℝ))]
  obtain ⟨χ', hae, hLip, h0, hbd⟩ := exists_lipschitzOnWith_of_ae_norm_gradient_le ν hν
    (by positivity) χ hgrad
  exact ⟨χ, χ', hχ', hneg, hgrad, hae, hLip, h0, hbd⟩

/-- **The correction for a drift and a mass coefficient.** In the setting of
`exists_drift_correction`, fix `B ≥ 0`. There is `C ≥ 0` such that for every drift `β ∈ L^q` and
every mass coefficient `0 ≤ c ∈ L^{q/2}` of the annulus with Morrey norm `‖c‖_{L^{1, n + α}} ≤ K_c`,
the correction `χ` for the weight `(B + 2) |β| + 2 c` has the conclusions of
`exists_drift_correction` with `L = C (B + 2) (‖β‖_{L^q} + ‖c‖_{L^{q/2}} + K_c)`. -/
private theorem exists_drift_mass_correction (ν : E) (hν : ‖ν‖ = 1) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {q : ℝ≥0∞} (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {B : ℝ} (hB0 : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Kb Kc : ℝ≥0} {β : E → E}
      {c : E → ℝ},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam →
      HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1) → (Kb : ℝ) ≤ 1 →
      MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ z ∈ (unitAnnulus (n := n) : Set E), 0 ≤ c z) →
      morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α) c ≤ Kc →
      ∃ χ : W1p0 volume (unitAnnulus (n := n)) 2, ∃ χ' : E → ℝ,
        (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
          energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
            -∫ z in (unitAnnulus (n := n) : Set E),
              ((B + 2) * ‖β z‖ + 2 * c z) * W1p.value (v : W1p volume unitAnnulus 2) z) ∧
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          W1p.value (χ : W1p volume unitAnnulus 2) z ≤ 0) ∧
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          ‖W1p.gradient (χ : W1p volume unitAnnulus 2) z‖ ≤
            C * (B + 2) * ((eLpNorm β q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
              (eLpNorm c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
              Kc)) ∧
        W1p.value (χ : W1p volume unitAnnulus 2) =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
          χ' ∧ LipschitzOnWith (C * (B + 2) * ((eLpNorm β q
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + (eLpNorm c (q / 2)
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kc)).toNNReal χ'
            (ball ν 3) ∧ χ' ν = 0 ∧
        ∀ z ∈ closedBall (0 : E) 1, |χ' z| ≤ 2 * (C * (B + 2) * ((eLpNorm β q
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + (eLpNorm c (q / 2)
            (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kc)) := by
  obtain ⟨C₂, hC₂, Hχ⟩ := exists_drift_correction (n := n) ν hν hα hα1 hq2 hqn hlam Lam
  refine ⟨C₂, hC₂, fun {b Kb Kc β c} hb hbh hKb hβ hcq hc0 hcM => ?_⟩
  have hf : MemLp (fun z => (B + 2) * ‖β z‖) q
      (volume.restrict (unitAnnulus (n := n) : Set E)) := hβ.norm.const_mul (B + 2)
  set Nβ := (eLpNorm β q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  set Nc := (eLpNorm c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal
  -- The weight has `L^q`, `L^{q/2}` and Morrey norms `(B + 2) ‖β‖_{L^q}`, `2 ‖c‖_{L^{q/2}}` and at
  -- most `2 K_c`.
  have hsmul : (fun z => 2 * c z) = (2 : ℝ) • c := funext fun z => (smul_eq_mul _ _).symm
  have hNβ : (eLpNorm (fun z => (B + 2) * ‖β z‖) q
      (volume.restrict (unitAnnulus (n := n) : Set E))).toReal = (B + 2) * Nβ := by
    rw [show (fun z => (B + 2) * ‖β z‖) = (B + 2) • fun z => ‖β z‖ from
        funext fun z => (smul_eq_mul _ _).symm, eLpNorm_const_smul,
      eLpNorm_norm _ hβ.aestronglyMeasurable, ENNReal.toReal_mul,
      toReal_eNorm, Real.norm_of_nonneg (by positivity)]
  have hNc : (eLpNorm (fun z => 2 * c z) (q / 2)
      (volume.restrict (unitAnnulus (n := n) : Set E))).toReal = 2 * Nc := by
    rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg zero_le_two]
  have hfn : C₂ * ((eLpNorm (fun z => (B + 2) * ‖β z‖) q
      (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + (eLpNorm (fun z => 2 * c z)
        (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
        ((2 * Kc : ℝ≥0) : ℝ)) ≤ C₂ * (B + 2) * (Nβ + Nc + Kc) := by
    rw [hNβ, hNc, NNReal.coe_mul, NNReal.coe_two, mul_assoc]
    have hNc0 : 0 ≤ Nc := ENNReal.toReal_nonneg
    gcongr C₂ * ?_
    nlinarith [mul_nonneg hB0 hNc0, mul_nonneg hB0 Kc.coe_nonneg, Kc.coe_nonneg]
  have hM : morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α) (fun z => 2 * c z) ≤
      ((2 * Kc : ℝ≥0) : ℝ≥0∞) := by
    rw [hsmul, morreyNormPow_smul zero_le_one, ENNReal.rpow_one, ENNReal.coe_mul]
    gcongr
    rw [Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
  obtain ⟨χ, χ', hχ, hχ0, hχg, hχae, hχLip, hχ0', hχb⟩ := Hχ hb hbh hKb hf
    (ae_of_all _ fun z => by positivity) (hcq.const_mul 2)
    ((ae_restrict_iff' unitAnnulus.isOpen.measurableSet).2 (ae_of_all _ fun z hz =>
      mul_nonneg zero_le_two (hc0 z hz))) hM
  refine ⟨χ, χ', hχ, hχ0, ?_, hχae, hχLip.weaken (Real.toNNReal_le_toNNReal hfn), hχ0',
    fun z hz => (hχb z hz).trans (by linarith)⟩
  filter_upwards [hχg] with z hz using hz.trans hfn

/-! ### The comparison -/

/-- The corrected barrier `W + ψ` has, for the coefficients `b`, the energy that the barrier `W`
has for the frozen matrix `A`. -/
private theorem energyFormH1_add_correction {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {κ : ℝ}
    (hcb : MemLp (fun z => energyIntegrand (b z) ((0 : E → E) z) ((0 : E → ℝ) z)) ⊤
      (volume.restrict (unitAnnulus (n := n) : Set E)))
    {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWg : W1p.gradient W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
      ∇ (gaussBarrier κ))
    {ψ : W1p volume (unitAnnulus (n := n)) 2}
    (hψ : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 ψ (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          ⟪correctionField b A κ z, W1p.gradient (v : W1p volume unitAnnulus 2) z⟫_ℝ)
    (v : W1p0 volume (unitAnnulus (n := n)) 2) :
    energyFormH1 b 0 0 (W + ψ) (v : W1p volume unitAnnulus 2) =
      energyFormH1 (fun _ => A) 0 0 W (v : W1p volume unitAnnulus 2) := by
  have hcA := memLp_energyIntegrand_const_zero_zero (mu := volume)
    (Omega := unitAnnulus (n := n)) A
  have hsub := energyFormH1_sub hcb hcA W (v : W1p volume unitAnnulus 2)
  simp only [sub_self] at hsub
  -- The energy of `W` for `b - A` is the pairing of the correction field with `∇v`.
  have hpair : energyFormH1 (b - fun _ => A) 0 0 W (v : W1p volume unitAnnulus 2) =
      ∫ z in (unitAnnulus (n := n) : Set E),
        ⟪correctionField b A κ z, W1p.gradient (v : W1p volume unitAnnulus 2) z⟫_ℝ := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hWg] with z hz
    rw [hz, inner_correctionField, Pi.sub_apply, matrixBilinearForm_sub, sub_apply, sub_apply]
  rw [energyFormH1_add_left hcb, hψ v, ← hpair, hsub]
  ring

/-- Along the inward normal at a point `ν` of the unit sphere the Gaussian barrier grows at least
linearly: `κ e^{-κ} t ≤ Φ((1 - t) ν)` for `0 ≤ t ≤ 1`. -/
private theorem mul_le_gaussBarrier_smul {κ : ℝ} (hκ : 0 ≤ κ) {ν : E} (hν : ‖ν‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : κ * Real.exp (-κ) * t ≤ gaussBarrier κ ((1 - t) • ν) := by
  rw [gaussBarrier, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  simpa using mul_exp_neg_mul_sq_mul_le_exp_neg_mul_sub_sq_sub hκ ht0 ht1

/-- On the closed unit ball the Gaussian barrier is at most `1`. -/
private theorem gaussBarrier_le_one {κ : ℝ} (hκ : 0 ≤ κ) (z : E) : gaussBarrier κ z ≤ 1 := by
  have h1 : Real.exp (-κ * ‖z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg z])
  have h2 := Real.exp_pos (-κ)
  rw [gaussBarrier]
  linarith

/-- The value of the corrected barrier `θ (W + ψ + χ) + s₀` on the annulus. -/
private theorem value_smul_add_add_const_ae {κ : ℝ} {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWv : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    (θ : ℝ) (ψ χ : W1p volume (unitAnnulus (n := n)) 2) (s₀ : ℝ) :
    W1p.value (θ • (W + ψ + χ) + W1p.const s₀) =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
      fun z => θ * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z) + s₀ := by
  filter_upwards [W1p.value_add_const_ae (θ • (W + ψ + χ)) s₀, W1p.value_smul_ae θ (W + ψ + χ),
    W1p.value_add_ae (W + ψ) χ, W1p.value_add_ae W ψ, hWv] with z e1 e2 e3 e4 e5
  simp only [e1, e2, Pi.smul_apply, smul_eq_mul, e3, Pi.add_apply, e4, e5]

/-- The gradient of the corrected barrier `θ (W + ψ + χ) + s₀` on the annulus. -/
private theorem gradient_smul_add_add_const_ae {κ : ℝ} {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWg : W1p.gradient W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
      ∇ (gaussBarrier κ)) (θ : ℝ) (ψ χ : W1p volume (unitAnnulus (n := n)) 2) (s₀ : ℝ) :
    W1p.gradient (θ • (W + ψ + χ) + W1p.const s₀) =ᵐ[volume.restrict
      (unitAnnulus (n := n) : Set E)]
      fun z => θ • (∇ (gaussBarrier κ) z + W1p.gradient ψ z + W1p.gradient χ z) := by
  rw [W1p.gradient_add_const]
  filter_upwards [W1p.gradient_smul_ae θ (W + ψ + χ), W1p.gradient_add_ae (W + ψ) χ,
    W1p.gradient_add_ae W ψ, hWg] with z e1 e2 e3 e4
  simp only [e1, Pi.smul_apply, e2, Pi.add_apply, e3, e4]

/-- On the closed unit ball the Gaussian barrier lies between `-1` and `1`. -/
private theorem abs_gaussBarrier_le_one {κ : ℝ} (hκ : 0 ≤ κ) (z : E) : |gaussBarrier κ z| ≤ 1 := by
  refine abs_le.2 ⟨?_, gaussBarrier_le_one hκ z⟩
  have h1 := Real.exp_pos (-κ * ‖z‖ ^ 2)
  have h2 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [gaussBarrier]
  linarith

/-- The corrected barrier `θ (W + ψ + χ) + s₀` is essentially bounded when `|ψ| ≤ 1` and
`|χ| ≤ 2`. -/
private theorem memLp_top_value_smul_add_add_const {κ : ℝ} (hκ : 0 ≤ κ)
    {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWv : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    {θ : ℝ} (hθ : 0 ≤ θ) {ψ χ : W1p volume (unitAnnulus (n := n)) 2}
    (hψb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), |W1p.value ψ z| ≤ 1)
    (hχb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), |W1p.value χ z| ≤ 2)
    (s₀ : ℝ) :
    MemLp (W1p.value (θ • (W + ψ + χ) + W1p.const s₀)) ⊤
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (θ * 4 + |s₀|) ?_
  filter_upwards [value_smul_add_add_const_ae hWv θ ψ χ s₀, hψb, hχb] with z e1 e2 e3
  rw [e1, Real.norm_eq_abs]
  have hΦ := abs_gaussBarrier_le_one hκ z
  calc |θ * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z) + s₀|
      ≤ |θ * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z)| + |s₀| := abs_add_le _ _
    _ = θ * |gaussBarrier κ z + W1p.value ψ z + W1p.value χ z| + |s₀| := by
        rw [abs_mul, abs_of_nonneg hθ]
    _ ≤ θ * 4 + |s₀| := by
        gcongr
        exact (abs_add_three _ _ _).trans (by linarith)

/-- **The drift term.** For a drift `β ∈ L^q`, `q ≥ 2`, and `V` with `|∇V| ≤ θ K` almost everywhere,
the drift pairing of `V` against `w ≥ 0` in `H¹₀` is integrable and at most `θ ∫ K |β| w`. -/
private theorem integrable_and_setIntegral_inner_le {β : E → E} {q : ℝ≥0∞}
    (hβ : MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E))) (hq2 : 2 ≤ q)
    {V : W1p volume (unitAnnulus (n := n)) 2} {θ K : ℝ}
    (hV : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), ‖W1p.gradient V z‖ ≤ θ * K)
    (w : W1p0 volume (unitAnnulus (n := n)) 2)
    (hw : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      0 ≤ W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) :
    Integrable (fun z => K * ‖β z‖ * W1p.value (w : W1p volume unitAnnulus 2) z)
        (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      Integrable (fun z => ⟪β z, W1p.gradient V z⟫_ℝ *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z)
        (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      ∫ z in (unitAnnulus (n := n) : Set E), ⟪β z, W1p.gradient V z⟫_ℝ *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z ≤
      θ * ∫ z in (unitAnnulus (n := n) : Set E), K * ‖β z‖ *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z := by
  have hweight : Integrable (fun z => K * ‖β z‖ * W1p.value (w : W1p volume unitAnnulus 2) z)
      (volume.restrict (unitAnnulus (n := n) : Set E)) :=
    ((hβ.mono_exponent hq2).norm.const_mul K).integrable_mul (Lp.memLp _)
  -- Pointwise, `⟪β, ∇V⟫ w ≤ |β| θ K w`.
  have hpt : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖⟪β z, W1p.gradient V z⟫_ℝ‖ * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z ≤
        θ * (K * ‖β z‖ * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) := by
    filter_upwards [hV, hw] with z h1 h2
    calc ‖⟪β z, W1p.gradient V z⟫_ℝ‖ * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z ≤
          ‖β z‖ * (θ * K) * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z :=
        mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) h2
      _ = _ := by ring
  have hint : Integrable (fun z => ⟪β z, W1p.gradient V z⟫_ℝ *
      W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z)
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    refine (hweight.const_mul θ).mono' ((hβ.aestronglyMeasurable.inner
      (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hpt, hw] with z h1 h2
    rwa [norm_mul, Real.norm_of_nonneg h2]
  refine ⟨hweight, hint, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hint (hweight.const_mul θ) ?_
  filter_upwards [hpt, hw] with z h1 h2
  exact (mul_le_mul_of_nonneg_right (Real.le_norm_self _) h2).trans h1

/-- **The mass term.** For `0 ≤ c ∈ L^{q/2}` and the corrected barrier
`V = s₀ + θ (Φ + ψ + χ)` with `θ ≥ 0`, `|ψ| ≤ 1`, `-2 ≤ χ ≤ 0` and `c s₀ ≤ 0`, the pairings
`c w` and `c V w` against `w ≥ 0` in `H¹₀` are integrable and `∫ c V w ≤ 2 θ ∫ c w`, since
`Φ ≤ 1`. -/
private theorem integrable_and_setIntegral_mass_le {c : E → ℝ} {q : ℝ≥0∞} (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hc0 : ∀ z ∈ (unitAnnulus (n := n) : Set E), 0 ≤ c z) {κ : ℝ} (hκ : 1 ≤ κ)
    {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWv : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    {θ : ℝ} (hθ : 0 ≤ θ) {ψ χ : W1p volume (unitAnnulus (n := n)) 2}
    (hψb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), |W1p.value ψ z| ≤ 1)
    (hχ0 : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), W1p.value χ z ≤ 0)
    (hχb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E), |W1p.value χ z| ≤ 2) {s₀ : ℝ}
    (hcs : ∀ z ∈ (unitAnnulus (n := n) : Set E), c z * s₀ ≤ 0)
    (w : W1p0 volume (unitAnnulus (n := n)) 2)
    (hw : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      0 ≤ W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) :
    Integrable (fun z => c z * W1p.value (w : W1p volume unitAnnulus 2) z)
        (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      Integrable (fun z => c z * W1p.value (θ • (W + ψ + χ) + W1p.const s₀) z *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z)
        (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      ∫ z in (unitAnnulus (n := n) : Set E), c z * W1p.value (θ • (W + ψ + χ) + W1p.const s₀) z *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z ≤
      θ * (2 * ∫ z in (unitAnnulus (n := n) : Set E),
        c z * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) := by
  have hcw : Integrable (fun z => c z * W1p.value (w : W1p volume unitAnnulus 2) z)
      (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    simpa only [mul_one] using integrable_mul_mul_value hq2 hqn hcq (memLp_top_const (1 : ℝ)) w
  have hint := integrable_mul_mul_value hq2 hqn hcq
    (memLp_top_value_smul_add_add_const (zero_le_one.trans hκ) hWv hθ hψb hχb s₀) w
  refine ⟨hcw, hint, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae hint ((hcw.const_mul 2).const_mul θ) ?_
  filter_upwards [value_smul_add_add_const_ae hWv θ ψ χ s₀, hψb, hχ0, hw,
    ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z e1 e6 e8 e7 hz
  rw [e1]
  have hΦ1 := gaussBarrier_le_one (zero_le_one.trans hκ) z
  have hψz := (le_abs_self _).trans e6
  -- `c (θ (Φ + ψ + χ) + s₀) ≤ 2 θ c`, tested against `w ≥ 0`.
  have h3 : c z * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z) ≤ c z * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (hc0 z hz)
  have hpt : c z * (θ * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z) + s₀) ≤
      θ * (2 * c z) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hθ, hcs z hz]
  calc c z * (θ * (gaussBarrier κ z + W1p.value ψ z + W1p.value χ z) + s₀) *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z ≤
        θ * (2 * c z) * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z :=
      mul_le_mul_of_nonneg_right hpt e7
    _ = _ := by ring

/-- **The corrected barrier is a weak subsolution with a drift and a mass term.** Let `|∇Φ| ≤ B`
on the closed unit ball, and let the corrections satisfy `|ψ| ≤ 1`, `|∇ψ| ≤ 1`, `|χ| ≤ 2` and
`|∇χ| ≤ 1`, where `χ ≤ 0` solves `-div (b ∇χ) = -((B + 2) |β| + 2 c)`. For a drift `β ∈ L^q` and a
mass coefficient `0 ≤ c ∈ L^{q/2}`, `q > max 2 (n + 1)`, with `c s₀ ≤ 0`, the function
`s₀ + θ (Φ + ψ + χ)`, `θ ≥ 0`, satisfies `-div (b ∇·) + β · ∇· + c · ≤ 0` weakly on the annulus.
The correction `χ` absorbs the drift, since `|β · ∇(Φ + ψ + χ)| ≤ (B + 2) |β|`, and the mass,
since `c (Φ + ψ + χ) ≤ 2 c`. -/
private theorem energyFormH1_add_mul_correction_nonpos
    {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {β : E → E} {c : E → ℝ} {κ lam Lam T B : ℝ} {q : ℝ≥0∞}
    (hb : UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam)
    (hA : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (hT : A.trace ≤ T) (hκ : 1 ≤ κ)
    (hκT : 2 * |T| + lam ≤ lam * κ)
    (hcb : MemLp (fun z => energyIntegrand (b z) ((0 : E → E) z) ((0 : E → ℝ) z)) ⊤
      (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hβ : MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E))) (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hc0 : ∀ z ∈ (unitAnnulus (n := n) : Set E), 0 ≤ c z)
    (hB : ∀ z ∈ closedBall (0 : E) 1, ‖∇ (gaussBarrier κ) z‖ ≤ B)
    {ψ χ : W1p0 volume (unitAnnulus (n := n)) 2}
    (hψ : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 (ψ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          ⟪correctionField b A κ z, W1p.gradient (v : W1p volume (unitAnnulus (n := n)) 2) z⟫_ℝ)
    (hψb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      |W1p.value (ψ : W1p volume (unitAnnulus (n := n)) 2) z| ≤ 1)
    (hψg : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (ψ : W1p volume (unitAnnulus (n := n)) 2) z‖ ≤ 1)
    (hχ : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          ((B + 2) * ‖β z‖ + 2 * c z) * W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z)
    (hχ0 : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      W1p.value (χ : W1p volume (unitAnnulus (n := n)) 2) z ≤ 0)
    (hχb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      |W1p.value (χ : W1p volume (unitAnnulus (n := n)) 2) z| ≤ 2)
    (hχg : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (χ : W1p volume (unitAnnulus (n := n)) 2) z‖ ≤ 1)
    {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWv : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    (hWg : W1p.gradient W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
      ∇ (gaussBarrier κ)) {s₀ θ : ℝ}
    (hcs : ∀ z ∈ (unitAnnulus (n := n) : Set E), c z * s₀ ≤ 0) (hθ : 0 ≤ θ)
    (w : W1p0 volume (unitAnnulus (n := n)) 2)
    (hw : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      0 ≤ W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) :
    energyFormH1 b β c
      (θ • (W + (ψ : W1p volume (unitAnnulus (n := n)) 2) +
        (χ : W1p volume (unitAnnulus (n := n)) 2)) + W1p.const s₀) (w : W1p volume unitAnnulus 2)
      ≤ 0 := by
  obtain ⟨hcw, hmassInt, hmass⟩ :=
    integrable_and_setIntegral_mass_le hq2 hqn hcq hc0 hκ hWv hθ hψb hχ0 hχb hcs w hw
  obtain ⟨Vf, hVf⟩ : ∃ Vf : W1p volume (unitAnnulus (n := n)) 2, Vf = θ • (W +
      (ψ : W1p volume (unitAnnulus (n := n)) 2) + (χ : W1p volume (unitAnnulus (n := n)) 2)) +
        W1p.const s₀ :=
    ⟨_, rfl⟩
  rw [← hVf]
  rw [← hVf] at hmassInt hmass
  -- The gradient of `Vf` is at most `θ (B + 2)`, so the drift term is at most `θ (B + 2) |β| w`.
  have hgV : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient Vf z‖ ≤ θ * (B + 2) := by
    rw [hVf]
    filter_upwards [gradient_smul_add_add_const_ae hWg θ (ψ : W1p volume unitAnnulus 2)
      (χ : W1p volume unitAnnulus 2) s₀, hψg, hχg,
      ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z h1 h2 h3 hz
    rw [h1, norm_smul, Real.norm_of_nonneg hθ]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hB z (unitAnnulus_subset_closedBall hz)) h2)) h3)
      |>.trans_eq (by ring)) hθ
  obtain ⟨hweight, hdriftInt, hdrift⟩ := integrable_and_setIntegral_inner_le hβ hq2.le hgV w hw
  -- The principal part: the barrier for `A`, and `-div (b ∇χ) = -((B + 2) |β| + 2 c)`.
  have hprin : energyFormH1 b 0 0 Vf (w : W1p volume (unitAnnulus (n := n)) 2) =
      θ * energyFormH1 (fun _ => A) 0 0 W (w : W1p volume (unitAnnulus (n := n)) 2) -
        θ * (∫ z in (unitAnnulus (n := n) : Set E), (B + 2) * ‖β z‖ *
          W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) -
        θ * (2 * ∫ z in (unitAnnulus (n := n) : Set E),
          c z * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) := by
    have hsum : ∫ z in (unitAnnulus (n := n) : Set E), ((B + 2) * ‖β z‖ + 2 * c z) *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z =
        (∫ z in (unitAnnulus (n := n) : Set E), (B + 2) * ‖β z‖ *
          W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) +
        2 * ∫ z in (unitAnnulus (n := n) : Set E),
          c z * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z := by
      rw [← integral_const_mul, ← integral_add hweight (hcw.const_mul 2)]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [hVf, energyFormH1_add_const_left, energyFormH1_smul_left, energyFormH1_add_left hcb,
      energyFormH1_add_correction hcb hWg hψ w, hχ w, hsum]
    ring
  have hE : energyFormH1 (fun _ => A) 0 0 W (w : W1p volume (unitAnnulus (n := n)) 2) ≤ 0 :=
    (energyFormH1_gaussBarrier_le hb.pos.le hA hT hκ hκT hWv w hw).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by
        have := hb.pos
        positivity)) (integral_nonneg_of_ae hw))
  have hsplit : ∫ z in (unitAnnulus (n := n) : Set E),
      (⟪β z, W1p.gradient Vf z⟫_ℝ + c z * W1p.value Vf z) *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z =
      (∫ z in (unitAnnulus (n := n) : Set E), ⟪β z, W1p.gradient Vf z⟫_ℝ *
        W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z) +
      ∫ z in (unitAnnulus (n := n) : Set E),
        c z * W1p.value Vf z * W1p.value (w : W1p volume (unitAnnulus (n := n)) 2) z := by
    rw [← integral_add hdriftInt hmassInt]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [energyFormH1_eq_principal_add_setIntegral_of_integrable hcb hdriftInt hmassInt, hsplit, hprin]
  linarith [mul_nonpos_of_nonneg_of_nonpos hθ hE]

/-- Under the hypotheses of `energyFormH1_add_mul_correction_nonpos`, the energy form of an
essentially bounded `u` splits into its principal part, the drift pairing and the mass pairing, as
the comparison principle with an unbounded mass coefficient takes it. -/
private theorem energyFormH1_eq_split {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β : E → E}
    {c : E → ℝ} {q : ℝ≥0∞}
    (hcb : MemLp (fun z => energyIntegrand (b z) ((0 : E → E) z) ((0 : E → ℝ) z)) ⊤
      (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hβ : MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E))) (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)))
    {u : W1p volume (unitAnnulus (n := n)) 2}
    (hu : MemLp (W1p.value u) ⊤ (volume.restrict (unitAnnulus (n := n) : Set E)))
    (φ : W1p0 volume (unitAnnulus (n := n)) 2) :
    energyFormH1 b 0 0 u (φ : W1p volume (unitAnnulus (n := n)) 2) +
        (∫ z in (unitAnnulus (n := n) : Set E), W1p.value u z *
          ⟪(0 : E → E) z, W1p.gradient (φ : W1p volume (unitAnnulus (n := n)) 2) z⟫_ℝ) +
        (∫ z in (unitAnnulus (n := n) : Set E), ⟪β z, W1p.gradient u z⟫_ℝ *
          W1p.value (φ : W1p volume (unitAnnulus (n := n)) 2) z) +
        ∫ z in (unitAnnulus (n := n) : Set E),
          c z * W1p.value u z * W1p.value (φ : W1p volume (unitAnnulus (n := n)) 2) z =
      energyFormH1 b β c u (φ : W1p volume (unitAnnulus (n := n)) 2) := by
  have hfin : volume (unitAnnulus (n := n) : Set E) ≠ ⊤ := volume_unitAnnulus_ne_top
  have hcard := card_fin_lt_toReal hqn
  obtain ⟨qs, hpq, S, hsob⟩ :=
    exists_inv_add_inv_eq_and_forall_eLpNorm_value_le_of_measure_ne_top (mu := volume)
      (Omega := unitAnnulus (n := n)) hfin hq2 hcard
  have hdrift := integrable_inner_gradient_mul_value (beta := 0) (d := fun z => ‖β z‖)
    hβ.aestronglyMeasurable hβ.norm (fun z _ => by simp) hpq u
    (W1p.memLp_value_of_eLpNorm_le (hsob _ φ.property))
  have hmass := integrable_mul_mul_value hq2 hqn hcq hu φ
  have hsum : ∫ z in (unitAnnulus (n := n) : Set E),
      (⟪β z, W1p.gradient u z⟫_ℝ + c z * W1p.value u z) *
        W1p.value (φ : W1p volume (unitAnnulus (n := n)) 2) z =
      (∫ z in (unitAnnulus (n := n) : Set E), ⟪β z, W1p.gradient u z⟫_ℝ *
        W1p.value (φ : W1p volume (unitAnnulus (n := n)) 2) z) +
      ∫ z in (unitAnnulus (n := n) : Set E),
        c z * W1p.value u z * W1p.value (φ : W1p volume (unitAnnulus (n := n)) 2) z := by
    rw [← integral_add hdrift hmass]
    exact integral_congr_ae (.of_forall fun z => by ring)
  rw [energyFormH1_eq_principal_add_setIntegral_of_integrable hcb hdrift hmass, hsum]
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, integral_zero, add_zero, add_assoc]

/-- **Boundary values of the comparison.** If `ĝ ≥ s₀` on the outer sphere and `ĝ ≥ s₀ + θ Φ` on
the inner sphere, then `(s₀ + θ (Φ + ψ + χ) - uε)⁺` vanishes on the boundary of the annulus in the
Sobolev sense, since the corrections `ψ, χ ∈ H¹₀` do. -/
private theorem posPart_sub_mem_w1p0Submodule {κ : ℝ} {W : W1p volume (unitAnnulus (n := n)) 2}
    (hWv : W1p.value W =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] gaussBarrier κ)
    (θ : ℝ) (ψ χ : W1p0 volume (unitAnnulus (n := n)) 2) (s₀ : ℝ)
    {uε : W1p volume (unitAnnulus (n := n)) 2} {ĝ : E → ℝ} (hĝ : ContinuousOn ĝ (closedBall 0 1))
    (huĝ : W1p.value uε =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] ĝ)
    (h1 : ∀ z ∈ sphere (0 : E) 1, s₀ ≤ ĝ z)
    (h2 : ∀ z ∈ sphere (0 : E) (1 / 2), s₀ + θ * gaussBarrier κ z ≤ ĝ z) :
    W1p.posPart (by norm_num) (θ • (W + (ψ : W1p volume (unitAnnulus (n := n)) 2) +
      (χ : W1p volume (unitAnnulus (n := n)) 2)) + W1p.const s₀ - uε) ∈
      w1p0Submodule volume (unitAnnulus (n := n)) 2 := by
  have hrw : θ • (W + (ψ : W1p volume (unitAnnulus (n := n)) 2) +
      (χ : W1p volume (unitAnnulus (n := n)) 2)) + W1p.const s₀ - uε =
      θ • ((ψ : W1p volume (unitAnnulus (n := n)) 2) +
        (χ : W1p volume (unitAnnulus (n := n)) 2)) + (θ • W + W1p.const s₀ - uε) := by
    simp only [smul_add]
    abel
  rw [hrw]
  refine W1p.posPart_add_mem_w1p0Submodule _ (isBounded_ball.subset unitAnnulus_subset_ball)
    (Submodule.smul_mem _ θ (add_mem ψ.property χ.property))
    (g := fun z => s₀ + θ * gaussBarrier κ z - ĝ z)
    (((continuousOn_const.add (continuousOn_const.mul
      (contDiff_gaussBarrier κ (k := 0)).continuous.continuousOn)).sub hĝ).mono
      closure_unitAnnulus_subset) (fun z hz => ?_) ?_
  · rcases frontier_ball_inter_compl_closedBall_subset (0 : E) (1 / 2) 1 hz with h | h
    · have h0 : gaussBarrier κ z = 0 := by
        rw [gaussBarrier, mem_sphere_zero_iff_norm.1 h]
        simp
      rw [h0, mul_zero, add_zero]
      linarith [h1 z h]
    · linarith [h2 z h]
  · filter_upwards [W1p.value_sub_ae (θ • W + W1p.const s₀) uε,
      W1p.value_add_ae (θ • W) (W1p.const s₀), W1p.value_smul_ae θ W,
      W1p.value_const_ae (mu := volume) (Omega := unitAnnulus (n := n)) (p := 2) s₀,
      hWv, huĝ] with z e1 e2 e3 e4 e5 e6
    simp only [e1, Pi.sub_apply, e2, Pi.add_apply, e3, e4, Pi.smul_apply, smul_eq_mul, e5, e6]
    ring

/-- **The comparison on the annulus.** Let `uε ∈ H¹` of the annulus be a weak supersolution of
`-div (b ∇uε) + β · ∇uε + c uε ≥ 0` for coefficients `b`, uniformly elliptic and continuous on the
closed unit ball, a drift `β ∈ L^q` with `q > max 2 (n + 1)` and a mass coefficient
`0 ≤ c ∈ L^{q/2}`, and let `uε` equal almost everywhere a function `ĝ` continuous there. If
`ĝ ≥ s₀` on the outer sphere and `ĝ ≥ s₀ + θ Φ` on the inner sphere, with `θ ≥ 0` and `c s₀ ≤ 0`,
then `s₀ + θ (Φ + ψ + χ) ≤ ĝ` almost everywhere on the annulus, for corrections `ψ` and `χ` as in
`energyFormH1_add_mul_correction_nonpos`. This is the weak comparison principle with a drift in
`L^q` and an unbounded nonnegative mass coefficient. -/
private theorem ae_add_mul_le_of_supersolution {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β : E → E} {c : E → ℝ} {κ lam Lam T B : ℝ}
    {q : ℝ≥0∞} (hb : UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam)
    (hbc : ContinuousOn b (closedBall 0 1)) (hA : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hT : A.trace ≤ T) (hκ : 1 ≤ κ) (hκT : 2 * |T| + lam ≤ lam * κ)
    (hcq : MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)))
    (hc0 : ∀ z ∈ (unitAnnulus (n := n) : Set E), 0 ≤ c z)
    (hβ : MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E))) (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal)
    (hB : ∀ z ∈ closedBall (0 : E) 1, ‖∇ (gaussBarrier κ) z‖ ≤ B)
    {ψ χ : W1p0 volume (unitAnnulus (n := n)) 2}
    (hψ : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 (ψ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          ⟪correctionField b A κ z, W1p.gradient (v : W1p volume (unitAnnulus (n := n)) 2) z⟫_ℝ)
    (hψb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      |W1p.value (ψ : W1p volume (unitAnnulus (n := n)) 2) z| ≤ 1)
    (hψg : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (ψ : W1p volume (unitAnnulus (n := n)) 2) z‖ ≤ 1)
    (hχ : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      energyFormH1 b 0 0 (χ : W1p volume unitAnnulus 2) (v : W1p volume unitAnnulus 2) =
        -∫ z in (unitAnnulus (n := n) : Set E),
          ((B + 2) * ‖β z‖ + 2 * c z) * W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z)
    (hχ0 : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      W1p.value (χ : W1p volume (unitAnnulus (n := n)) 2) z ≤ 0)
    (hχb : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      |W1p.value (χ : W1p volume (unitAnnulus (n := n)) 2) z| ≤ 2)
    (hχg : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      ‖W1p.gradient (χ : W1p volume (unitAnnulus (n := n)) 2) z‖ ≤ 1)
    {uε : W1p volume (unitAnnulus (n := n)) 2}
    (huε : ∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
      (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
        0 ≤ W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z) →
      0 ≤ energyFormH1 b β c uε (v : W1p volume (unitAnnulus (n := n)) 2))
    {ĝ : E → ℝ} (hĝ : ContinuousOn ĝ (closedBall 0 1))
    (huĝ : W1p.value uε =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] ĝ) {s₀ θ : ℝ}
    (hcs : ∀ z ∈ (unitAnnulus (n := n) : Set E), c z * s₀ ≤ 0)
    (hθ : 0 ≤ θ) (h1 : ∀ z ∈ sphere (0 : E) 1, s₀ ≤ ĝ z)
    (h2 : ∀ z ∈ sphere (0 : E) (1 / 2), s₀ + θ * gaussBarrier κ z ≤ ĝ z) :
    ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      s₀ + θ * (gaussBarrier κ z + W1p.value (ψ : W1p volume (unitAnnulus (n := n)) 2) z +
        W1p.value (χ : W1p volume (unitAnnulus (n := n)) 2) z) ≤ ĝ z := by
  obtain ⟨W, hWv, hWg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (Omega := unitAnnulus (n := n)) (mu := volume) (p := 2) isOpen_univ
    (contDiff_gaussBarrier κ).contDiffOn (isCompact_closedBall 0 1) unitAnnulus_subset_closedBall
    (subset_univ _)
  have hbD := hb.mono_set unitAnnulus_subset_closedBall
  have hm := aestronglyMeasurable_restrict_unitAnnulus hbc
  have hcb := hbD.memLp_energyIntegrand_zero_zero hm
  have hfin : volume (unitAnnulus (n := n) : Set E) ≠ ⊤ := volume_unitAnnulus_ne_top
  have hcard := card_fin_lt_toReal hqn
  obtain ⟨Vf, hVf⟩ : ∃ Vf : W1p volume (unitAnnulus (n := n)) 2, Vf = θ • (W +
      (ψ : W1p volume (unitAnnulus (n := n)) 2) + (χ : W1p volume (unitAnnulus (n := n)) 2)) +
        W1p.const s₀ :=
    ⟨_, rfl⟩
  -- Both sides are essentially bounded: the barrier by construction, `uε` by continuity of `ĝ`.
  have hVtop : MemLp (W1p.value Vf) ⊤ (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    rw [hVf]
    exact memLp_top_value_smul_add_add_const (zero_le_one.trans hκ) hWv hθ hψb hχb s₀
  have huεtop : MemLp (W1p.value uε) ⊤ (volume.restrict (unitAnnulus (n := n) : Set E)) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hĝ
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) Mg ?_
    filter_upwards [huĝ, ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z h hz
    rw [h]
    exact hMg z (unitAnnulus_subset_closedBall hz)
  have hbd : W1p.posPart (by norm_num) (Vf - uε) ∈
      w1p0Submodule volume (unitAnnulus (n := n)) 2 := by
    rw [hVf]
    exact posPart_sub_mem_w1p0Submodule hWv θ ψ χ s₀ hĝ huĝ h1 h2
  -- The comparison principle with the unbounded mass coefficient `c ∈ L^{q/2} ⊆ L^r`,
  -- `1/r = 1/2 + 1/q`, tested on essentially bounded functions.
  have hrq : ((2 : ℝ≥0∞)⁻¹ + q⁻¹)⁻¹ ≤ q / 2 := by
    rw [← ENNReal.inv_le_inv, inv_inv, ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top)
      (Or.inl two_ne_zero), div_eq_mul_inv, two_mul]
    exact add_le_add (ENNReal.inv_le_inv.2 hq2.le) le_rfl
  have hcomp := hbD.value_le_of_memLp_drift_of_nonneg_of_measure_ne_top hm hβ hq2 hcard
    (c := 0) (e := 0) aestronglyMeasurable_const aestronglyMeasurable_const
    (gamma := 0) (sigma := 0) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun φ _ => by simp) hc0 (hcq.mono_exponent hrq) (s := ⊤)
    (by rw [inv_inv, ENNReal.inv_top, add_zero]) hfin hVtop huεtop hbd fun φ hφ => by
      rw [energyFormH1_eq_split hcb hβ hq2 hqn hcq hVtop φ,
        energyFormH1_eq_split hcb hβ hq2 hqn hcq huεtop φ, hVf]
      exact (energyFormH1_add_mul_correction_nonpos hb hA hT hκ hκT hcb hβ hq2 hqn hcq hc0 hB hψ
        hψb hψg hχ hχ0 hχb hχg hWv hWg hcs hθ φ hφ).trans (huε φ hφ)
  have hV := value_smul_add_add_const_ae hWv θ (ψ : W1p volume (unitAnnulus (n := n)) 2)
    (χ : W1p volume (unitAnnulus (n := n)) 2) s₀
  rw [← hVf] at hV
  filter_upwards [hcomp, hV, huĝ] with z h e2 e7
  rw [e2, e7] at h
  linarith

/-- **From the comparison to linear growth.** Let `ĝ` be continuous on the closed unit ball, let
`ψ'` and `χ'` be Lipschitz on `B(ν, 3)` with constants `L₁, L₂ ≥ 0`, `L₁ + L₂ ≤ κ e^{-κ} / 2`, and
vanish at the point `ν` of the unit sphere, and let `s₀ + θ (Φ + ψ' + χ') ≤ ĝ` almost everywhere on
the annulus, `θ ≥ 0`. Then `s₀ + θ κ e^{-κ} t / 2 ≤ ĝ ((1 - t) ν)` for `0 < t < 1/2`: the
inequality holds everywhere on the annulus by continuity, the barrier grows like `κ e^{-κ} t`
along the inward normal, and the corrections lose at most `(L₁ + L₂) t`. -/
private theorem add_mul_le_of_ae_add_mul_le (ν : E) (hν : ‖ν‖ = 1) {κ : ℝ} (hκ : 1 ≤ κ)
    {ψ' χ' ĝ : E → ℝ} {L₁ L₂ s₀ θ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hL : L₁ + L₂ ≤ κ * Real.exp (-κ) / 2) (hψ : LipschitzOnWith L₁.toNNReal ψ' (ball ν 3))
    (hψ0 : ψ' ν = 0) (hχ : LipschitzOnWith L₂.toNNReal χ' (ball ν 3)) (hχ0 : χ' ν = 0)
    (hĝ : ContinuousOn ĝ (closedBall 0 1)) (hθ : 0 ≤ θ)
    (h : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      s₀ + θ * (gaussBarrier κ z + ψ' z + χ' z) ≤ ĝ z) :
    ∀ t ∈ Ioo (0 : ℝ) (1 / 2), s₀ + θ * (κ * Real.exp (-κ) / 2) * t ≤ ĝ ((1 - t) • ν) := by
  intro t ht
  set O : Set E := (unitAnnulus (n := n) : Set E)
  have hOb : O ⊆ ball ν 3 := fun z hz => mem_ball.2 ((dist_le_norm_add_norm z ν).trans_lt (by
    rw [hν]
    linarith [(mem_unitAnnulus.1 hz).1]))
  -- On the annulus the inequality holds pointwise, by continuity.
  set F : E → ℝ := fun z => max (s₀ + θ * (gaussBarrier κ z + ψ' z + χ' z) - ĝ z) 0
  have hF : ContinuousOn F O :=
    ((continuousOn_const.add (continuousOn_const.mul
      ((((contDiff_gaussBarrier κ (k := 0)).continuous.continuousOn).add
        (hψ.continuousOn.mono hOb)).add (hχ.continuousOn.mono hOb)))).sub
      (hĝ.mono unitAnnulus_subset_closedBall)).sup continuousOn_const
  have hF0 : EqOn F 0 O := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ unitAnnulus.isOpen hF continuousOn_const
    filter_upwards [h] with z hz
    exact max_eq_right (by linarith)
  have ht0 := ht.1
  have hdist : dist ((1 - t) • ν) ν = t := by
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_of_pos ht0]
  have hzt : (1 - t) • ν ∈ O := by
    refine mem_unitAnnulus.2 ?_
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2])]
    constructor <;> linarith [ht.2]
  have hFz := hF0 hzt
  simp only [F, Pi.zero_apply, max_eq_right_iff, sub_nonpos] at hFz
  -- The barrier grows like `κ e^{-κ} t`; the corrections are Lipschitz and vanish at `ν`.
  have hΦ := mul_le_gaussBarrier_smul (zero_le_one.trans hκ) hν ht0.le (by linarith [ht.2])
  have hlip {w : E → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hw : LipschitzOnWith L.toNNReal w (ball ν 3))
      (hw0 : w ν = 0) : -(L * t) ≤ w ((1 - t) • ν) := by
    have hd := hw.dist_le_mul ((1 - t) • ν) (hOb hzt) ν (mem_ball_self (by norm_num))
    rw [hw0, dist_zero_right, Real.norm_eq_abs, hdist, Real.coe_toNNReal _ hL0] at hd
    linarith [neg_abs_le (w ((1 - t) • ν))]
  have hψ' := hlip hL₁ hψ hψ0
  have hχ' := hlip hL₂ hχ hχ0
  have hsum : L₁ * t + L₂ * t ≤ κ * Real.exp (-κ) / 2 * t := by nlinarith
  have hgrow : κ * Real.exp (-κ) / 2 * t ≤
      gaussBarrier κ ((1 - t) • ν) + ψ' ((1 - t) • ν) + χ' ((1 - t) • ν) := by linarith
  linarith [mul_le_mul_of_nonneg_left hgrow hθ]

/-- **Hopf's lemma on the annulus.** Fix a point `ν` of the unit sphere, an exponent `0 < α < 1`,
an exponent `q > max 2 (n + 1)`, ellipticity constants `λ > 0`, `Λ` and `κ ≥ 1`. There are
`C, D ≥ 0` with the following property. On the annulus `{1/2 < ‖z‖ < 1}`, let `b` be uniformly
elliptic and `α`-Hölder with constant `K_b ≤ η ≤ 1` on the closed unit ball, with `‖b - A‖ ≤ η`
for a matrix `A` elliptic with constant `λ`, `tr A ≤ T` and `2 |T| + λ ≤ λ κ`, closely enough that
`C η ≤ min 1 (κ e^{-κ} / 4)`. Let `β ∈ L^q` be a drift and `0 ≤ c ∈ L^{q/2}` a mass coefficient
with Morrey norm `‖c‖_{L^{1, n + α}} ≤ K_c`, small in the sense
`D (‖β‖_{L^q} + ‖c‖_{L^{q/2}} + K_c) ≤ min 1 (κ e^{-κ} / 4)`. Then a weak supersolution of
`-div (b ∇uε) + β · ∇uε + c uε ≥ 0` on the annulus whose continuous representative `ĝ` is at least
`s₀` on the outer sphere and at least `s₀ + θ Φ` on the inner sphere, with `θ ≥ 0`, `c s₀ ≤ 0`
and `Φ = gaussBarrier κ`, grows linearly into the annulus along the inward normal at `ν`:
`s₀ + θ κ e^{-κ} t / 2 ≤ ĝ ((1 - t) ν)` for `0 < t < 1/2`. -/
theorem exists_add_mul_le_of_forall_energyFormH1_nonneg_unitAnnulus (ν : E) (hν : ‖ν‖ = 1)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {q : ℝ≥0∞} (hq2 : 2 < q)
    (hqn : (n : ℝ) + 1 < q.toReal) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β : E → E} {c : E → ℝ} {Kb Kc : ℝ≥0}
      {η T : ℝ} {uε : W1p volume (unitAnnulus (n := n)) 2} {ĝ : E → ℝ} {s₀ θ : ℝ},
      UniformlyEllipticOn (closedBall (0 : E) 1) b lam Lam →
      HolderOnWith Kb α (fun z => matrixBilinearForm (b z)) (closedBall 0 1) → (Kb : ℝ) ≤ η →
      η ≤ 1 → (∀ z ∈ closedBall (0 : E) 1,
        ‖matrixBilinearForm (b z) - matrixBilinearForm A‖ ≤ η) →
      C * η ≤ min 1 (κ * Real.exp (-κ) / 4) →
      MemLp β q (volume.restrict (unitAnnulus (n := n) : Set E)) →
      MemLp c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E)) →
      (∀ z ∈ (unitAnnulus (n := n) : Set E), 0 ≤ c z) →
      morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α) c ≤ Kc →
      D * ((eLpNorm β q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
        (eLpNorm c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kc) ≤
        min 1 (κ * Real.exp (-κ) / 4) →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      A.trace ≤ T → 2 * |T| + lam ≤ lam * κ →
      (∀ v : W1p0 volume (unitAnnulus (n := n)) 2,
        (∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
          0 ≤ W1p.value (v : W1p volume (unitAnnulus (n := n)) 2) z) →
        0 ≤ energyFormH1 b β c uε (v : W1p volume (unitAnnulus (n := n)) 2)) →
      ContinuousOn ĝ (closedBall 0 1) →
      W1p.value uε =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)] ĝ →
      (∀ z ∈ (unitAnnulus (n := n) : Set E), c z * s₀ ≤ 0) → 0 ≤ θ →
      (∀ z ∈ sphere (0 : E) 1, s₀ ≤ ĝ z) →
      (∀ z ∈ sphere (0 : E) (1 / 2), s₀ + θ * gaussBarrier κ z ≤ ĝ z) →
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2), s₀ + θ * (κ * Real.exp (-κ) / 2) * t ≤ ĝ ((1 - t) • ν) := by
  obtain ⟨K, B, -, hB⟩ := exists_holderOnWith_gradient_gaussBarrier (n := n) κ hα1.le
  obtain ⟨C, hC, Hψ⟩ := exists_correction (n := n) ν hν hα hα1.le hlam Lam κ
  obtain ⟨C₂, hC₂, Hχ⟩ := exists_drift_mass_correction (n := n) ν hν hα hα1 hq2 hqn hlam Lam
    B.coe_nonneg
  refine ⟨C, C₂ * (B + 2), hC, by positivity, fun {b A β c Kb Kc η T uε ĝ s₀ θ} hb hbh hKb hη1
    hbA hCη hβ hcq hc0 hcM hDβ hA hT hκT huε hĝ huĝ hcs hθ h1 h2 t ht => ?_⟩
  have hη : 0 ≤ η := Kb.coe_nonneg.trans hKb
  have hm1 : min 1 (κ * Real.exp (-κ) / 4) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (κ * Real.exp (-κ) / 4) ≤ κ * Real.exp (-κ) / 4 := min_le_right _ _
  obtain ⟨ψ, ψ', hψ, hae, hLip, h0, hψ'b, hψg⟩ := Hψ hb hbh hKb hη1 hbA
  -- The correction for the weight `(B + 2) |β| + 2 c`.
  obtain ⟨χ, χ', hχ, hχ0, hχg, hχae, hχLip, hχ0', hχb⟩ :=
    Hχ hb hbh (hKb.trans hη1) hβ hcq hc0 hcM
  set Lχ := C₂ * (B + 2) * ((eLpNorm β q (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
    (eLpNorm c (q / 2) (volume.restrict (unitAnnulus (n := n) : Set E))).toReal + Kc)
  have hL : Lχ ≤ min 1 (κ * Real.exp (-κ) / 4) := hDβ
  have hcomp := ae_add_mul_le_of_supersolution hb
    (continuousOn_of_continuousOn_matrixBilinearForm (hbh.continuousOn hα)) hA hT hκ hκT hcq hc0
    hβ hq2 hqn hB hψ
    (by filter_upwards [hae, ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z h hz
        rw [h]
        exact (hψ'b z (unitAnnulus_subset_closedBall hz)).trans (hCη.trans hm1))
    (by filter_upwards [hψg] with z hz; linarith) hχ hχ0
    (by filter_upwards [hχae, ae_restrict_mem unitAnnulus.isOpen.measurableSet] with z h hz
        rw [h]
        exact (hχb z (unitAnnulus_subset_closedBall hz)).trans (by linarith))
    (by filter_upwards [hχg] with z hz; linarith) huε hĝ huĝ hcs hθ h1 h2
  -- The comparison holds for the Lipschitz representatives of the corrections.
  have hcomp' : ∀ᵐ z ∂volume.restrict (unitAnnulus (n := n) : Set E),
      s₀ + θ * (gaussBarrier κ z + ψ' z + χ' z) ≤ ĝ z := by
    filter_upwards [hcomp, hae, hχae] with z h1 h2 h3
    rwa [← h2, ← h3]
  have hLχ : 0 ≤ Lχ := mul_nonneg (mul_nonneg hC₂ (by positivity)) (by positivity)
  exact add_mul_le_of_ae_add_mul_le ν hν hκ (mul_nonneg hC hη) hLχ
    (by linarith only [hCη.trans hm2, hL.trans hm2]) hLip h0 hχLip hχ0' hĝ hθ hcomp' t ht

end PDE

end TauCeti
