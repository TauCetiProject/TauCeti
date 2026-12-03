/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Law
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Biot–Savart law in three dimensions

In three dimensions the vorticity tensor `Ω = ∇u - (∇u)†` of a velocity field is the cross
product with the vorticity vector, `Ω h = ω × h` with `ω = curl u`
(`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`). The Biot–Savart law of every dimension
then becomes the classical formula

`u x = (4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` for almost every `x`,

for a solenoidal field `u ∈ Lᵖ`, `1 ≤ p < ∞`, with a weak derivative and an integrable vorticity
(`TauCeti.HasWeakFDerivOn.ae_eq_integral_euclideanCrossProduct`).

The orientation of the formula, `ω y × (x - y)` rather than `(x - y) × ω y`, is the right-hand
rule. Let `ω y = g y • a` be parallel to a fixed axis `a`, with `g ≥ 0` of positive total mass and
vanishing outside the tube `‖a ⨯₃ y‖ ≤ r` around the line `ℝ a`. Then the Biot–Savart integral is
orthogonal to `a` at every point (`TauCeti.inner_integral_euclideanCrossProduct_smul_eq_zero`),
and at every point `x` outside the tube it has a positive component along `a ⨯₃ x`
(`TauCeti.inner_integral_euclideanCrossProduct_smul_pos`): it turns counterclockwise about `a`. For
`a = e₃` the direction `a ⨯₃ x` is `(-x₂, x₁, 0)`. These statements concern the integral, which is
defined for every integrable `ω`. A field `g • a` with `g` integrable and nonzero is not itself the
vorticity of a velocity field, since a vorticity is divergence-free and `g` would have to be
constant along every line parallel to `a`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.16.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module TopologicalSpace WithLp
open scoped Convolution ENNReal InnerProductSpace

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- In three dimensions the divergence kernel is `x / (4π ‖x‖³)`. -/
theorem divergenceKernel_euclideanSpace_three (x : ℝ³) :
    divergenceKernel volume x = (4 * Real.pi * ‖x‖ ^ 3)⁻¹ • x := by
  have hball : volume.real (ball (0 : ℝ³) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [divergenceKernel_apply, hball, finrank_euclideanSpace_fin, smul_smul,
    Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, ← mul_inv]
  congr 2
  push_cast
  ring

/-- **The Biot–Savart law in three dimensions.** Let `u ∈ Lᵖ`, `1 ≤ p < ∞`, be a solenoidal
field on `ℝ³` with weak derivative `U`, and let `ω` be an integrable vorticity vector of `u`,
that is, `(U - U†) v = ω × v` for every `v`, almost everywhere. Then
`u x = (4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` for almost every `x`. By
`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`, the hypothesis on `ω` says that
`ω = curl u`. -/
theorem HasWeakFDerivOn.ae_eq_integral_euclideanCrossProduct {u ω : ℝ³ → ℝ³}
    {U : ℝ³ → ℝ³ →L[ℝ] ℝ³} (hU : HasWeakFDerivOn volume ⊤ u U)
    (hu : IsSolenoidalOn volume ⊤ u) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hup : MemLp u p)
    (hω : Integrable ω)
    (hUω : ∀ᵐ x, ∀ v, (U x - ContinuousLinearMap.adjoint (U x)) v =
      euclideanCrossProduct (ω x) v) :
    u =ᵐ[volume] fun x ↦ (4 * Real.pi)⁻¹ •
      ∫ y, (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (ω y) (x - y) := by
  -- The cross product as a continuous linear map into the operators.
  let T : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct)
  have hT (w v : ℝ³) : T w v = euclideanCrossProduct w v := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  have hae : (fun x ↦ T (ω x)) =ᵐ[volume] fun x ↦ U x - ContinuousLinearMap.adjoint (U x) := by
    filter_upwards [hUω] with x hx
    ext1 v
    rw [hx v, hT]
  have h := hU.ae_eq_convolution_divergenceKernel hu hp hp' hup ((T.integrable_comp hω).congr hae)
  refine h.trans (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [convolution_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hUω] with y hy
  rw [ContinuousLinearMap.id_apply, hy, divergenceKernel_euclideanSpace_three, map_smul,
    smul_smul, mul_inv]

/-! ### The sense of rotation about an axis -/

/-- **The Biot–Savart integral of a field parallel to an axis has no axial component.** If
`ω y = g y • a` for a fixed axis `a`, then `(4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` is orthogonal to
`a` at every point `x`. -/
theorem inner_integral_euclideanCrossProduct_smul_eq_zero (g : ℝ³ → ℝ) (a x : ℝ³) :
    ⟪(4 * Real.pi)⁻¹ • ∫ y, (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (g y • a) (x - y), a⟫_ℝ =
      0 := by
  rw [real_inner_smul_left]
  by_cases hi : Integrable fun y ↦ (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (g y • a) (x - y)
  · rw [real_inner_comm, ← integral_inner hi]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      inner_self_euclideanCrossProduct, mul_zero, integral_zero]
  · rw [integral_undef hi, inner_zero_left, mul_zero]

/-- Seen from a point `x` outside the tube `‖a ⨯₃ y‖ ≤ r`, a point `y` of the tube satisfies
`‖a ⨯₃ x‖ - r ≤ ‖a ⨯₃ (x - y)‖` and `‖a ⨯₃ x‖ (‖a ⨯₃ x‖ - r) ≤ ⟪a ⨯₃ x, a ⨯₃ (x - y)⟫`. -/
private theorem sub_le_norm_and_mul_sub_le_inner_euclideanCrossProduct_sub {a x y : ℝ³} {r : ℝ}
    (hy : ‖euclideanCrossProduct a y‖ ≤ r) :
    ‖euclideanCrossProduct a x‖ - r ≤ ‖euclideanCrossProduct a (x - y)‖ ∧
      ‖euclideanCrossProduct a x‖ * (‖euclideanCrossProduct a x‖ - r) ≤
        ⟪euclideanCrossProduct a x, euclideanCrossProduct a (x - y)⟫_ℝ := by
  rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
  refine ⟨by linarith [norm_sub_norm_le (euclideanCrossProduct a x) (euclideanCrossProduct a y)],
    ?_⟩
  nlinarith [real_inner_le_norm (euclideanCrossProduct a x) (euclideanCrossProduct a y),
    norm_nonneg (euclideanCrossProduct a x)]

/-- Where `a ⨯₃ w` has norm at least `δ > 0`, the Biot–Savart kernel `‖w‖⁻³ (a ⨯₃ w)` has norm at
most `‖a‖³ / δ²`. -/
private theorem norm_inv_pow_smul_euclideanCrossProduct_le {a w : ℝ³} {δ : ℝ} (hδ : 0 < δ)
    (hw : δ ≤ ‖euclideanCrossProduct a w‖) :
    ‖(‖w‖ ^ 3)⁻¹ • euclideanCrossProduct a w‖ ≤ ‖a‖ ^ 3 / δ ^ 2 := by
  have hle := norm_euclideanCrossProduct_le a w
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by simp only [h, map_zero, norm_zero] at hw; linarith
  rw [norm_smul, norm_inv, norm_pow, norm_norm, inv_mul_le_iff₀ (by positivity), mul_div_assoc',
    le_div_iff₀ (pow_pos hδ 2)]
  calc ‖euclideanCrossProduct a w‖ * δ ^ 2 ≤ ‖euclideanCrossProduct a w‖ ^ 3 := by
        rw [pow_succ' _ 2]; gcongr
    _ ≤ (‖a‖ * ‖w‖) ^ 3 := by gcongr
    _ = ‖w‖ ^ 3 * ‖a‖ ^ 3 := by ring

/-- **The Biot–Savart integral turns counterclockwise about the axis of a tube.** Let
`ω y = g y • a` for a fixed axis `a`, with `g ≥ 0` of positive total mass, vanishing outside the
tube `‖a ⨯₃ y‖ ≤ r` around the line `ℝ a`. At every point `x` outside the tube, `r < ‖a ⨯₃ x‖`,
the integral `(4π)⁻¹ ∫ ω y × (x - y) / ‖x - y‖³ dy` has a positive component along `a ⨯₃ x`. For
a unit vector `a`, `‖a ⨯₃ y‖` is the distance from `y` to the axis; for `a = e₃`,
`a ⨯₃ x = (-x₂, x₁, 0)`. -/
theorem inner_integral_euclideanCrossProduct_smul_pos {g : ℝ³ → ℝ} {a x : ℝ³} {r : ℝ}
    (hg₀ : 0 ≤ᵐ[volume] g) (hgr : ∀ᵐ y, r < ‖euclideanCrossProduct a y‖ → g y = 0)
    (hpos : 0 < ∫ y, g y) (hx : r < ‖euclideanCrossProduct a x‖) :
    0 < ⟪(4 * Real.pi)⁻¹ • ∫ y, (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (g y • a) (x - y),
      euclideanCrossProduct a x⟫_ℝ := by
  have hg : Integrable g := Integrable.of_integral_ne_zero hpos.ne'
  set b := euclideanCrossProduct a x with hb_def
  have hδ : 0 < ‖b‖ - r := sub_pos.2 hx
  -- Write the integrand as `g y • k y`, with `k` the kernel seen from `x`.
  let k (y : ℝ³) : ℝ³ := (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct a (x - y)
  have hF (y : ℝ³) : (‖x - y‖ ^ 3)⁻¹ • euclideanCrossProduct (g y • a) (x - y) = g y • k y := by
    rw [map_smul, LinearMap.smul_apply, smul_comm]
  simp_rw [hF]
  -- The kernel is bounded on the tube, where `g` lives, so the integrand is integrable.
  have hkm : Measurable k :=
    ((measurable_const.sub measurable_id).norm.pow_const 3).inv.smul
      ((LinearMap.continuous_of_finiteDimensional _).comp
        (continuous_const.sub continuous_id)).measurable
  have hint : Integrable fun y ↦ g y • k y := by
    refine Integrable.mono' (hg.norm.const_mul (‖a‖ ^ 3 / (‖b‖ - r) ^ 2))
      (hg.aestronglyMeasurable.smul hkm.aestronglyMeasurable) ?_
    filter_upwards [hgr] with y hy
    rw [norm_smul, mul_comm]
    by_cases hgy : g y = 0
    · simp [hgy]
    · exact mul_le_mul_of_nonneg_right (norm_inv_pow_smul_euclideanCrossProduct_le hδ
        (sub_le_norm_and_mul_sub_le_inner_euclideanCrossProduct_sub
          (not_lt.1 fun h ↦ hgy (hy h))).1) (norm_nonneg _)
  rw [real_inner_smul_left, real_inner_comm, ← integral_inner hint]
  refine mul_pos (by positivity) ?_
  -- The integrand is nonnegative, and positive wherever `g` is.
  have hpt : ∀ᵐ y, 0 ≤ ⟪b, g y • k y⟫_ℝ ∧ (g y ≠ 0 → ⟪b, g y • k y⟫_ℝ ≠ 0) := by
    filter_upwards [hg₀, hgr] with y hy₀ hy
    by_cases hgy : g y = 0
    · simp [hgy]
    have hyr : ‖euclideanCrossProduct a y‖ ≤ r := not_lt.1 fun h ↦ hgy (hy h)
    obtain ⟨hm, hi⟩ := sub_le_norm_and_mul_sub_le_inner_euclideanCrossProduct_sub (x := x) hyr
    rw [← hb_def] at hm hi
    have hb : 0 < ‖b‖ := by linarith [norm_nonneg (euclideanCrossProduct a y)]
    have hn : 0 < ‖x - y‖ := norm_pos_iff.2 fun h ↦ by
      rw [h, map_zero, norm_zero] at hm; linarith
    have hpos' : 0 < ⟪b, g y • k y⟫_ℝ := by
      simp only [k, real_inner_smul_right]
      exact mul_pos (lt_of_le_of_ne hy₀ (Ne.symm hgy))
        (mul_pos (by positivity) ((mul_pos hb hδ).trans_le hi))
    exact ⟨hpos'.le, fun _ ↦ hpos'.ne'⟩
  refine (integral_pos_iff_support_of_nonneg_ae (hpt.mono fun _ h ↦ h.1)
    (hint.const_inner b)).2 ((((integral_pos_iff_support_of_nonneg_ae hg₀ hg).1 hpos).trans_le
      (measure_mono_ae ?_)))
  filter_upwards [hpt] with y hy using hy.2

end TauCeti
