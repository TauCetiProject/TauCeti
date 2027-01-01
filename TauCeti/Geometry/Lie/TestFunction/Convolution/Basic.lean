/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Group.Convolution.Norm
import TauCeti.MeasureTheory.Group.Convolution.Support
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution of test functions on a Lie group

Let `G` be a real Lie group and `μ` a measure on `G` that is finite on compact sets, for instance
a left Haar measure. The convolution of two test functions `a b` is

`(a * b) g = ∫ x, a x * b (x⁻¹ * g) ∂μ`.

It is again a test function: it is smooth by differentiation under the integral sign
(`ContinuousLinearMap.contMDiff_integral_inv_mul`) and supported in the product of the supports
(`TauCeti.hasCompactSupport_integral_of_inv_mul_mem`). We bundle it as a `ℂ`-bilinear map.

For a left-invariant measure the convolution is associative, it commutes with left translation of
the first factor, and the involution `a^* g = conj (a g⁻¹)` reverses convolution products,
`(a * b)^* = b^* * a^*`. The last identity uses only left invariance, so it holds on every Lie
group. On a unimodular group this is also the involution for which the integrated action of `a^*`
in a unitary representation is the adjoint of that of `a`.

## Main definitions

* `TauCeti.LieTestFunction.convolution μ`: the convolution of test functions, a `ℂ`-bilinear map.

## Main results

* `TauCeti.LieTestFunction.support_convolution_subset`,
  `TauCeti.LieTestFunction.tsupport_convolution_subset`: `supp (a * b) ⊆ supp a * supp b`.
* `TauCeti.LieTestFunction.norm_convolution_le_integral_norm_mul`,
  `TauCeti.LieTestFunction.norm_convolution_le_mul_integral_norm_inv`: pointwise bounds of a
  convolution by the supremum norm of one factor and an `L¹` norm of the other.
* `TauCeti.LieTestFunction.conj_convolution`: `conj (a * b) = conj a * conj b`.
* `TauCeti.LieTestFunction.rightTranslate_convolution`: `R(y) (a * b) = a * R(y) b`.
* `TauCeti.LieTestFunction.leftTranslate_convolution`: `L(y) (a * b) = L(y) a * b`.
* `TauCeti.LieTestFunction.convolution_assoc`: convolution is associative.
* `TauCeti.LieTestFunction.integral_convolution`: `∫ a * b = (∫ a) * ∫ b`.
* `TauCeti.LieTestFunction.inversion_convolution`: `(a * b)^∨ = b^∨ * a^∨` for inversion.
* `TauCeti.LieTestFunction.involution_convolution`: `(a * b)^* = b^* * a^*`.

## References

* J. R. Getz, *An introduction to automorphic representations*, §3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-! ### The convolution integrand -/

section Integrand

variable (a b : LieTestFunction I G)

omit [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The convolution integrand `x ↦ a x * b (x⁻¹ * g)` vanishes unless `x ∈ support a` and
`x⁻¹ * g ∈ support b`. -/
private theorem mem_support_of_mul_ne_zero {x g : G} (h : a x * b (x⁻¹ * g) ≠ 0) :
    x ∈ support a ∧ x⁻¹ * g ∈ support b :=
  mem_support_and_inv_mul_mem_support h (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

omit [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The convolution integrand `x ↦ a x * b (x⁻¹ * g)` vanishes unless `x ∈ tsupport a` and
`x⁻¹ * g ∈ tsupport b`. -/
private theorem mem_tsupport_of_mul_ne_zero {x g : G} (h : a x * b (x⁻¹ * g) ≠ 0) :
    x ∈ tsupport a ∧ x⁻¹ * g ∈ tsupport b :=
  mem_tsupport_and_inv_mul_mem_tsupport h (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The convolution integrand is jointly continuous. -/
private theorem continuous_integrand :
    Continuous (uncurry fun (g x : G) ↦ a x * b (x⁻¹ * g)) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [uncurry_def]
  fun_prop

/-- The convolution integrand is integrable against any measure finite on compact sets. -/
theorem integrable_mul_inv_mul (g : G) : Integrable (fun x ↦ a x * b (x⁻¹ * g)) μ :=
  ((continuous_integrand a b).comp (.prodMk_right g)).integrable_of_hasCompactSupport
    a.hasCompactSupport.mul_right

end Integrand

/-! ### The convolution -/

/-- The convolution of two test functions, before bundling. -/
private def convolutionAux (a b : LieTestFunction I G) : LieTestFunction I G :=
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  { toFun g := ∫ x, a x * b (x⁻¹ * g) ∂μ
    contMDiff' := by
      simpa using (ContinuousLinearMap.mul ℝ ℂ).contMDiff_integral_inv_mul (ν := μ) a.continuous
        a.hasCompactSupport a.hasCompactSupport.isCompact.measure_lt_top.ne b.contMDiff
    hasCompactSupport' := hasCompactSupport_integral_of_inv_mul_mem μ a.hasCompactSupport
      b.hasCompactSupport fun _ _ ↦ mem_tsupport_of_mul_ne_zero a b }

private theorem convolutionAux_apply (a b : LieTestFunction I G) (g : G) :
    convolutionAux μ a b g = ∫ x, a x * b (x⁻¹ * g) ∂μ :=
  rfl

/-- The convolution `(a * b) g = ∫ x, a x * b (x⁻¹ * g) ∂μ` of test functions on a Lie group, as a
`ℂ`-bilinear map. -/
def convolution : LieTestFunction I G →ₗ[ℂ] LieTestFunction I G →ₗ[ℂ] LieTestFunction I G :=
  LinearMap.mk₂ ℂ (convolutionAux μ)
    (fun a₁ a₂ b ↦ ext fun g ↦ by
      simp only [convolutionAux_apply, add_apply, add_mul]
      exact integral_add (integrable_mul_inv_mul μ a₁ b g) (integrable_mul_inv_mul μ a₂ b g))
    (fun c a b ↦ ext fun g ↦ by
      simp only [convolutionAux_apply, smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul c _)
    (fun a b₁ b₂ ↦ ext fun g ↦ by
      simp only [convolutionAux_apply, add_apply, mul_add]
      exact integral_add (integrable_mul_inv_mul μ a b₁ g) (integrable_mul_inv_mul μ a b₂ g))
    (fun c a b ↦ ext fun g ↦ by
      simp only [convolutionAux_apply, smul_apply, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul c _)

@[simp]
theorem convolution_apply (a b : LieTestFunction I G) (g : G) :
    convolution μ a b g = ∫ x, a x * b (x⁻¹ * g) ∂μ :=
  (rfl)

/-- A convolution of test functions is bounded by the `L¹` norm of the first factor times a bound of
the second. -/
theorem norm_convolution_le_integral_norm_mul (a : LieTestFunction I G) {b : LieTestFunction I G}
    {B : ℝ} (hb : ∀ x, ‖b x‖ ≤ B) (g : G) :
    ‖convolution μ a b g‖ ≤ (∫ x, ‖a x‖ ∂μ) * B := by
  rw [convolution_apply, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((a.continuous.integrable_of_hasCompactSupport
    a.hasCompactSupport).norm.mul_const B) (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- A convolution of test functions is supported in the product of the supports. -/
theorem support_convolution_subset (a b : LieTestFunction I G) :
    support (convolution μ a b) ⊆ support a * support b :=
  support_integral_subset_mul μ fun _ _ ↦ mem_support_of_mul_ne_zero a b

/-- The support closure of a convolution of test functions lies in the product of the support
closures. -/
theorem tsupport_convolution_subset (a b : LieTestFunction I G) :
    tsupport (convolution μ a b) ⊆ tsupport a * tsupport b := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact closure_minimal ((support_convolution_subset μ a b).trans
    (mul_subset_mul (subset_tsupport a) (subset_tsupport b)))
    (a.hasCompactSupport.isCompact.mul b.hasCompactSupport.isCompact).isClosed

/-- Right translation acts on the second factor of a convolution: `R(y) (a * b) = a * R(y) b`. -/
theorem rightTranslate_convolution (y : G) (a b : LieTestFunction I G) :
    rightTranslate y (convolution μ a b) = convolution μ a (rightTranslate y b) :=
  ext fun g ↦ by simp [convolution_apply, mul_assoc]

/-- Complex conjugation distributes over convolution: `conj (a * b) = conj a * conj b`. -/
theorem conj_convolution (a b : LieTestFunction I G) :
    conj (convolution μ a b) = convolution μ (conj a) (conj b) := by
  ext g
  simp only [conj_apply, convolution_apply, ← integral_conj, map_mul]

/-! ### Left-invariant measures -/

section LeftInvariant

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- For a left-invariant measure, left translation acts on the first factor of a convolution:
`L(y) (a * b) = L(y) a * b`. -/
theorem leftTranslate_convolution (y : G) (a b : LieTestFunction I G) :
    leftTranslate y (convolution μ a b) = convolution μ (leftTranslate y a) b := by
  ext g
  simp only [leftTranslate_apply, convolution_apply]
  conv_rhs => rw [← integral_mul_left_eq_self _ y]
  simp [mul_assoc]

/-- Convolution of test functions with respect to a left-invariant measure is associative. -/
theorem convolution_assoc (a b c : LieTestFunction I G) :
    convolution μ (convolution μ a b) c = convolution μ a (convolution μ b c) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ext g
  simpa only [convolution_apply, mconvolution_def] using
    mconvolution_assoc_apply_of_hasCompactSupport (μ := μ) (ν := μ) a.continuous
      a.hasCompactSupport b.continuous b.hasCompactSupport c.continuous g

/-- For a left-invariant measure, a convolution of test functions is bounded by a bound of the first
factor times the `L¹` norm of `b^∨ x = b x⁻¹`, where `b` is the second factor. -/
theorem norm_convolution_le_mul_integral_norm_inv {a : LieTestFunction I G} {A : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ A) (b : LieTestFunction I G) (g : G) :
    ‖convolution μ a b g‖ ≤ A * ∫ x, ‖b x⁻¹‖ ∂μ := by
  have hb : Integrable (fun x ↦ b x⁻¹) μ := by
    simpa only [← inversion_apply] using
      (inversion b).continuous.integrable_of_hasCompactSupport (inversion b).hasCompactSupport
  have h (x : G) : ‖b (x⁻¹ * g)‖ = ‖b (g⁻¹ * x)⁻¹‖ := by rw [mul_inv_rev, inv_inv]
  rw [convolution_apply, ← integral_mul_left_eq_self (fun x ↦ ‖b x⁻¹‖) g⁻¹, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hb.norm.comp_mul_left g⁻¹).const_mul A)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, h]
  exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)

/-- The integral of a convolution with respect to a left-invariant measure is the product of the
integrals. -/
theorem integral_convolution (a b : LieTestFunction I G) :
    ∫ g, convolution μ a b g ∂μ = (∫ g, a g ∂μ) * ∫ g, b g ∂μ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simp only [convolution_apply]
  exact integral_integral_mul_inv_mul μ a.continuous b.continuous a.hasCompactSupport
    b.hasCompactSupport

/-- Inversion `a g ↦ a g⁻¹` reverses convolution products with respect to a left-invariant measure:
`(a * b)^∨ = b^∨ * a^∨`. -/
theorem inversion_convolution (a b : LieTestFunction I G) :
    inversion (convolution μ a b) = convolution μ (inversion b) (inversion a) := by
  ext g
  simp only [inversion_apply, convolution_apply]
  conv_rhs => rw [← integral_mul_left_eq_self _ g]
  congr 1 with x
  simp [mul_comm]

/-- The involution `a^* g = conj (a g⁻¹)` reverses convolution products with respect to a
left-invariant measure: `(a * b)^* = b^* * a^*`. -/
theorem involution_convolution (a b : LieTestFunction I G) :
    involution (convolution μ a b) = convolution μ (involution b) (involution a) := by
  simp only [involution_eq_conj_inversion, inversion_convolution, conj_convolution]

end LeftInvariant

end LieTestFunction

end TauCeti
