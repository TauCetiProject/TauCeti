/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.WeightedEnergy
public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Transport
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Characteristic-monotone cones for transport

For transport `∂ₜu + a ∂ₓu = 0` on the line and the weight `χ(t, x) = 1 - M t - |x|` on
`[0, 1] × ℝ`, the condition `σ(dχ) ≤ 0` reads `-M - a sgn(x) ≤ 0`. The lens `{χ > 0}` contains
points of both signs, so the weight is characteristic-monotone exactly when `|a| ≤ M`
(`Examples.isCharacteristicMonotone_transportSystem_cone_iff`).

For `a = 1` the weight `1 - t - |x|` is therefore characteristic-monotone and `1 - t / 2 - |x|` is
not. For the second one the conclusion of local uniqueness fails as well: by
`Examples.Sharpness.exists_norm_lt_and_transportSolution_pos`, a bump travelling to the right that
starts outside the base `|x| < 1` enters the lens `|x| < 1 - t / 2`.
-/

public section

open Matrix MeasureTheory Set

namespace TauCeti.SymmetricHyperbolic.Examples

variable {a M : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin 1)}

private theorem hasDerivAt_cone_time (M : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ 1 - M * s - ‖q.2‖) (-M) q.1 := by
  simpa using (((hasDerivAt_id q.1).const_mul M).const_sub 1).sub_const ‖q.2‖

/-- The time derivative of the cone is `-M`. -/
private theorem fderiv_cone_time (hd : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q) :
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q (1, 0) = -M := by
  rw [DifferentiableAt.fderiv_apply_mk_zero (a := q.1) (b := q.2) hd]
  exact (hasDerivAt_cone_time M q).deriv

/-- The symbol of transport is the scalar `ζ(1, 0) + a ζ(0, e₁)`. -/
private theorem posSemidef_neg_symbol_transportSystem_iff
    (ζ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) :
    (-(transportSystem a).symbol q.1 q.2 ζ).PosSemidef ↔
      ζ (1, 0) + a * ζ (0, EuclideanSpace.single 0 1) ≤ 0 := by
  have : -(transportSystem a).symbol q.1 q.2 ζ = diagonal fun _ ↦
      -(ζ (1, 0) + a * ζ (0, EuclideanSpace.single 0 1)) := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [LinearSystem.symbol_def, mul_comm]
  rw [this, posSemidef_diagonal_iff]
  simp only [Left.nonneg_neg_iff, forall_const]

/-- On the side `σ x > 0` of the axis the space derivative of the cone is `-σ`. -/
private theorem fderiv_cone_space {σ : ℝ} (hσ : |σ| = 1) (hx : 0 < σ * q.2 0) :
    DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q ∧
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q
      (0, EuclideanSpace.single 0 1) = -σ := by
  have hxc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ σ * q.2 0 := by fun_prop
  have hnorm : (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) =ᶠ[nhds q]
      fun p ↦ 1 - M * p.1 - σ * p.2 0 := by
    filter_upwards [(isOpen_lt continuous_const hxc).mem_nhds hx] with p hp
    have hp' : 0 < σ * p.2 0 := hp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs, ← abs_of_pos hp', abs_mul, hσ, one_mul]
  refine ⟨hnorm.differentiableAt_iff.2 (by fun_prop), ?_⟩
  have h : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * p.1 - σ * p.2 0) _ q :=
    ((hasFDerivAt_fst.const_mul M).const_sub 1).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp q
        hasFDerivAt_snd).const_mul σ)
  rw [hnorm.fderiv_eq]
  simp [h.fderiv]

/-- The space derivative of the cone is at most `1` in absolute value. -/
private theorem abs_fderiv_cone_space_le (hd : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q) :
    |fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q
      (0, EuclideanSpace.single 0 1)| ≤ 1 := by
  have hL : LipschitzWith 1 fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖y‖ :=
    .of_dist_le_mul fun y z ↦ by
      simpa [Real.dist_eq, abs_sub_comm, dist_eq_norm] using abs_norm_sub_norm_le y z
  rw [DifferentiableAt.fderiv_apply_zero_mk (a := q.1) (b := q.2) hd]
  simpa using (ContinuousLinearMap.le_opNorm _
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))

/-- Both sides of the axis meet the open lens of the cone at positive times. -/
private theorem nonempty_side (M : ℝ) {σ : ℝ} (hσ : |σ| = 1) :
    {q : ℝ × EuclideanSpace ℝ (Fin 1) |
      0 < q.1 ∧ q.1 < 1 ∧ 0 < 1 - M * q.1 - ‖q.2‖ ∧ 0 < σ * q.2 0}.Nonempty := by
  have hM : 0 < 2 * (|M| + 1) := by positivity
  refine ⟨((2 * (|M| + 1))⁻¹, EuclideanSpace.single 0 (σ / 2)), inv_pos.2 hM,
    inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg M]), ?_, ?_⟩
  · have : M * (2 * (|M| + 1))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hM]
      linarith [le_abs_self M]
    have hn : ‖EuclideanSpace.single (0 : Fin 1) (σ / 2)‖ = 1 / 2 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_div, hσ, abs_two]
    rw [hn]
    linarith
  · have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    simp only [PiLp.single_apply, ↓reduceIte]
    linarith [mul_div_assoc σ σ 2]

/-- The weight `1 - M t - |x|` is characteristic-monotone for transport with speed `a` exactly when
`|a| ≤ M`. -/
theorem isCharacteristicMonotone_transportSystem_cone_iff (a M : ℝ) :
    (transportSystem a).IsCharacteristicMonotone 0 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) ↔ |a| ≤ M := by
  simp only [LinearSystem.isCharacteristicMonotone_iff, posSemidef_neg_symbol_transportSystem_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ .of_forall fun q _ ↦ ?_⟩
  · -- On the side of the lens where `σ x > 0` the condition reads `-M - a σ ≤ 0`.
    have hside (σ : ℝ) (hσ : |σ| = 1) : -M + a * -σ ≤ 0 := by
      have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 1) |
          0 < q.1 ∧ q.1 < 1 ∧ 0 < 1 - M * q.1 - ‖q.2‖ ∧ 0 < σ * q.2 0} :=
        (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const (g := fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
              1 - M * q.1 - ‖q.2‖) (by fun_prop)).inter
              (isOpen_lt continuous_const (g := fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
                σ * q.2 0) (by fun_prop))))
      obtain ⟨q, ⟨h0, h1, hq, hx⟩, hq'⟩ :=
        (Measure.dense_of_ae h).inter_open_nonempty _ hopen (nonempty_side M hσ)
      obtain ⟨hd, hs⟩ := fderiv_cone_space (M := M) hσ hx
      simpa only [fderiv_cone_time hd, hs] using hq' (mem_lens.2 ⟨⟨h0.le, h1.le⟩, hq⟩)
    have h1 := hside 1 (by simp)
    have h2 := hside (-1) (by simp)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases hd : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - M * q.1 - ‖q.2‖) q
    · rw [fderiv_cone_time hd]
      linarith [(le_abs_self _).trans ((abs_mul a _).trans_le
        (mul_le_mul_of_nonneg_left (abs_fderiv_cone_space_le hd) (abs_nonneg a)))]
    · simp [fderiv_zero_of_not_differentiableAt hd]

/-- For transport with speed `1` the weight `1 - t - |x|` is characteristic-monotone. -/
example : (transportSystem 1).IsCharacteristicMonotone 0 1
    (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - 1 * q.1 - ‖q.2‖) :=
  (isCharacteristicMonotone_transportSystem_cone_iff 1 1).2 (by simp)

/-- For transport with speed `1` the weight `1 - t / 2 - |x|` is not characteristic-monotone. -/
example : ¬ (transportSystem 1).IsCharacteristicMonotone 0 1
    (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - 1 / 2 * q.1 - ‖q.2‖) := by
  rw [isCharacteristicMonotone_transportSystem_cone_iff]
  norm_num

end TauCeti.SymmetricHyperbolic.Examples
