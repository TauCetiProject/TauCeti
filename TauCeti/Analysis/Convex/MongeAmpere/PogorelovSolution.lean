/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Perspective
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Radial.Stretch
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Concave
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.LinearAlgebra.Determinant.RankOne

/-!
# Pogorelov's singular solution of the Monge–Ampère equation

Let `E` be a real inner product space of finite dimension `n` and `e` a unit vector of `E`. Write
`x₁ = ⟪e, x⟫` and `x' = x - ⟪e, x⟫ • e` for the components of `x` along `e` and orthogonal to `e`.
This file studies the function

  `u(x) = ‖x'‖ ^ a * (1 + x₁ ^ 2)`   (`TauCeti.pogorelovSolution e a`).

For `1 < a` it is convex on the slab `x₁ ^ 2 ≤ (a - 1) / (a + 1)`, and on every open set where it is
convex it is an Aleksandrov solution of `det D²u = f`, where

  `f(x) = 2 a ^ (n - 1) (1 + x₁ ^ 2) ^ (n - 2) ((a - 1) - (a + 1) x₁ ^ 2) ‖x'‖ ^ (n (a - 2) + 2)`.

In dimension `n ≥ 3` take `a = 2 - 2 / n`. The power of `‖x'‖` disappears, and `f` is a polynomial
in `x₁`, which lies between two positive constants on every slab `x₁ ^ 2 ≤ r` with
`r < (a - 1) / (a + 1) = (n - 2) / (3 n - 2)`. But `u` vanishes on the axis `ℝ e`, so it is not
strictly convex, and it is not of class `C²` at any point of the axis: its gradient is locally
Hölder with exponent `a - 1 = 1 - 2 / n` and with no larger exponent. So strict convexity cannot be
omitted from the theorems of Caffarelli by which a strictly convex Aleksandrov solution of
`det D²u = f`, with `f` between two positive constants, is of class `C^{2,α}` when `f` is of class
`C^{0,α}`, and smooth when `f` is
(`MeasureTheory.Measure.exists_mongeAmpereMeasure_ball_eq_withDensity_and_not_contDiffOn_two`).
In accordance with `TauCeti.eq_singleton_of_mem_extremePoints_of_smul_le_mongeAmpereMeasure`, the
segment on which `u` vanishes extends to the boundary of the domain.

The slab of convexity cannot be enlarged, because the determinant of the Hessian is negative beyond
it (`TauCeti.not_convexOn_pogorelovSolution`). For `n = 2` the exponent is `a = 1` and the
determinant is `-4 x₁ ^ 2`, so `u` is convex on no nonempty open set. This agrees with a theorem of
Aleksandrov: in the plane, every solution of `det D²u ≥ λ > 0` is strictly convex.

Convexity comes from the formula `u = ‖x'‖ ^ a * g ^ (1 - a)`, where the function
`g = (1 + x₁ ^ 2) ^ (-1 / (a - 1))` is concave on the slab
(`TauCeti.concaveOn_one_add_sq_rpow_neg`, `ConvexOn.rpow_mul_rpow_one_sub`). The gradient of `u` is
a `C¹` function of `x` and of the radial stretch `‖x'‖ ^ (a - 2) x'`, which is `(a - 1)`-Hölder
(`TauCeti.holderWith_norm_rpow_smul_self`). Off the axis, the Hessian of `u` is a multiple of the
identity plus two endomorphisms of rank one, which reduces its determinant to a determinant of size
two (`LinearMap.det_smul_one_add_sum_smulRight`). The axis is a null set where `u` need not be twice
differentiable. It is also null for the Monge–Ampère measure of `u`, since `∇ u` vanishes there, so
this measure is `det D²u` times the Haar measure
(`MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_withDensity_det_of_null`).

## Main definitions

* `TauCeti.pogorelovSolution e a`: the function `‖x'‖ ^ a * (1 + x₁ ^ 2)`.

## Main statements

* `TauCeti.convexOn_pogorelovSolution`, `TauCeti.not_convexOn_pogorelovSolution`: `u` is convex on
  the slab `x₁ ^ 2 ≤ (a - 1) / (a + 1)` and, in dimension at least two, near no point outside of it.
* `TauCeti.not_strictConvexOn_pogorelovSolution`: `u` is not strictly convex near any point of the
  axis.
* `TauCeti.contDiff_pogorelovSolution`, `TauCeti.hasGradientAt_pogorelovSolution`: `u` is of class
  `C¹`, and its gradient.
* `TauCeti.exists_holderOnWith_gradient_pogorelovSolution`,
  `TauCeti.not_holderOnWith_gradient_pogorelovSolution`: the gradient of `u` is `(a - 1)`-Hölder on
  compact sets, and is not `β`-Hölder near any point of the axis for `β > a - 1`.
* `TauCeti.not_contDiffAt_pogorelovSolution`: for `a < 2`, `u` is not `C²` at any point of the axis.
* `TauCeti.hasFDerivAt_gradient_pogorelovSolution`, `TauCeti.det_fderiv_gradient_pogorelovSolution`:
  the Hessian of `u` off the axis, and its determinant.
* `MeasureTheory.Measure.mongeAmpereMeasure_ite_pogorelovSolution`: `u` is an Aleksandrov
  solution of the equation above;
  `MeasureTheory.Measure.mongeAmpereMeasure_ite_pogorelovSolution_of_eq_two_sub`: the case
  `a = 2 - 2 / n`, and `TauCeti.two_mul_pow_mul_one_add_inner_sq_pow_mul_mem_Icc`: the bounds for
  its right-hand side.
* `MeasureTheory.Measure.exists_mongeAmpereMeasure_ball_eq_withDensity_and_not_contDiffOn_two`:
  **Pogorelov's example**, in dimension `n ≥ 3`, of an Aleksandrov solution on a ball which is not
  of class `C²`, although its right-hand side is smooth and bounded between two positive constants.

## References

* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1), equation (2.26)
  (arXiv p. 18). The determinant and the domain printed there, `c_n (1 + x₁ ^ 2) ^ (n - 2)
  (1 - x₁ ^ 2)` in the ball of radius `1 / 2`, have to be replaced by those above: for `n = 3` the
  determinant is a multiple of `(1 + x₁ ^ 2) (1 - 7 x₁ ^ 2)`.
* A. V. Pogorelov, *The Minkowski multidimensional problem*, V. H. Winston & Sons, 1978.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E} {a : ℝ}

/-- Pogorelov's function `u(x) = ‖x'‖ ^ a * (1 + x₁ ^ 2)`, where `x₁ = ⟪e, x⟫` is the coordinate of
`x` along a unit vector `e` and `x' = x - ⟪e, x⟫ • e` is the component of `x` orthogonal to `e`. -/
def pogorelovSolution (e : E) (a : ℝ) (x : E) : ℝ :=
  ‖x - ⟪e, x⟫ • e‖ ^ a * (1 + ⟪e, x⟫ ^ 2)

theorem pogorelovSolution_apply (e : E) (a : ℝ) (x : E) :
    pogorelovSolution e a x = ‖x - ⟪e, x⟫ • e‖ ^ a * (1 + ⟪e, x⟫ ^ 2) :=
  (rfl)

/-- Pogorelov's function is nonnegative. -/
theorem pogorelovSolution_nonneg (e : E) (a : ℝ) (x : E) : 0 ≤ pogorelovSolution e a x := by
  rw [pogorelovSolution_apply]
  positivity

/-- Pogorelov's function vanishes on the axis `ℝ e`. -/
@[simp]
theorem pogorelovSolution_smul_self (he : ‖e‖ = 1) (ha : a ≠ 0) (t : ℝ) :
    pogorelovSolution e a (t • e) = 0 := by
  rw [pogorelovSolution_apply, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one he, mul_one,
    sub_self, norm_zero, Real.zero_rpow ha, zero_mul]

/-- Pogorelov's function is compatible with linear isometries, such as the inclusion of a
subspace. -/
@[simp]
theorem _root_.LinearIsometry.pogorelovSolution_map {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : F →ₗᵢ[ℝ] E) (e : F) (a : ℝ) (x : F) :
    pogorelovSolution (f e) a (f x) = pogorelovSolution e a x := by
  rw [pogorelovSolution_apply, pogorelovSolution_apply, f.inner_map_map, ← f.map_smul, ← f.map_sub,
    f.norm_map]

/-! ### Convexity -/

/-- For `1 < a`, Pogorelov's function is convex on the slab `x₁ ^ 2 ≤ (a - 1) / (a + 1)`. For
`a = 2 - 2 / n` this is the slab `x₁ ^ 2 ≤ (n - 2) / (3 n - 2)`. -/
theorem convexOn_pogorelovSolution (e : E) (ha : 1 < a) :
    ConvexOn ℝ {x | ⟪e, x⟫ ^ 2 ≤ (a - 1) / (a + 1)} (pogorelovSolution e a) := by
  -- `u = f ^ a * g ^ (1 - a)`, where `f = ‖x'‖` is convex and `g = (1 + x₁ ^ 2) ^ (-(a - 1)⁻¹)` is
  -- concave on the slab.
  have ha' : 0 < a - 1 := sub_pos.2 ha
  have hset : {x : E | ⟪e, x⟫ ^ 2 ≤ (a - 1) / (a + 1)} =
      innerₗ E e ⁻¹' {t : ℝ | (2 * (a - 1)⁻¹ + 1) * t ^ 2 ≤ 1} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, innerₗ_apply_apply]
    rw [le_div_iff₀ (by linarith), ← div_le_one ha',
      show ⟪e, x⟫ ^ 2 * (a + 1) / (a - 1) = (2 * (a - 1)⁻¹ + 1) * ⟪e, x⟫ ^ 2 by field_simp; ring]
  have hg := (concaveOn_one_add_sq_rpow_neg (inv_nonneg.2 ha'.le)).comp_linearMap (innerₗ E e)
  have hf : ConvexOn ℝ univ fun x : E => ‖x - ⟪e, x⟫ • e‖ := by
    have h := (convexOn_univ_norm (E := E)).comp_linearMap (LinearMap.id - (innerₗ E e).smulRight e)
    rw [preimage_univ] at h
    exact h.congr fun x _ => by simp
  rw [hset]
  refine ((hf.subset (subset_univ _) hg.1).rpow_mul_rpow_one_sub (fun _ _ => norm_nonneg _) hg
    (fun x _ => by simp only [Function.comp_apply]; positivity) ha.le).congr fun x _ => ?_
  simp only [Function.comp_apply, innerₗ_apply_apply, pogorelovSolution_apply]
  rw [← Real.rpow_mul (by positivity), show -(a - 1)⁻¹ * (1 - a) = 1 by field_simp; ring,
    Real.rpow_one]

/-- Pogorelov's function is not strictly convex on any neighbourhood of a point of the axis `ℝ e`,
on which it vanishes. -/
theorem not_strictConvexOn_pogorelovSolution (he : ‖e‖ = 1) (ha : a ≠ 0) {t : ℝ} {S : Set E}
    (hS : S ∈ 𝓝 (t • e)) : ¬ StrictConvexOn ℝ S (pogorelovSolution e a) := by
  intro h
  have hline : Tendsto (fun s : ℝ => s • e) (𝓝[≠] t) (𝓝 (t • e)) :=
    ((continuous_id.smul continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hst⟩ := ((hline.eventually hS).and self_mem_nhdsWithin).exists
  have hne : s • e ≠ t • e := fun h =>
    hst (smul_left_injective ℝ (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)) h)
  have hlt := h.2 hs (mem_of_mem_nhds hS) hne (half_pos one_pos) (half_pos one_pos) (add_halves 1)
  rw [pogorelovSolution_smul_self he ha, pogorelovSolution_smul_self he ha, smul_zero,
    add_zero] at hlt
  exact hlt.not_ge (pogorelovSolution_nonneg e a _)

/-! ### Regularity -/

/-- For `1 < a`, Pogorelov's function is continuously differentiable. -/
theorem contDiff_pogorelovSolution (e : E) (ha : 1 < a) :
    ContDiff ℝ 1 (pogorelovSolution e a) := by
  have h : ContDiff ℝ 1 fun x : E => ⟪e, x⟫ := contDiff_const.inner ℝ contDiff_id
  exact ((contDiff_id.sub (h.smul contDiff_const)).norm_rpow ha).mul (contDiff_const.add (h.pow 2))

private theorem hasFDerivAt_sub_inner_smul (e x : E) :
    HasFDerivAt (fun x => x - ⟪e, x⟫ • e)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e) x :=
  (hasFDerivAt_id x).sub ((innerSL ℝ e).hasFDerivAt.smul_const e)

private theorem hasFDerivAt_one_add_inner_sq (e x : E) :
    HasFDerivAt (fun x => 1 + ⟪e, x⟫ ^ 2) ((2 * ⟪e, x⟫) • innerSL ℝ e) x := by
  simpa using ((innerSL ℝ e).hasFDerivAt (x := x)).pow 2 |>.const_add 1

section Gradient

variable [CompleteSpace E]

/-- The gradient of Pogorelov's function is
`a (1 + x₁ ^ 2) ‖x'‖ ^ (a - 2) x' + 2 x₁ ‖x'‖ ^ a e` at every point off the axis `ℝ e`, and for
`1 < a` at every point. -/
theorem hasGradientAt_pogorelovSolution (he : ‖e‖ = 1) {x : E}
    (h : x - ⟪e, x⟫ • e ≠ 0 ∨ 1 < a) :
    HasGradientAt (pogorelovSolution e a)
      ((a * (1 + ⟪e, x⟫ ^ 2) * ‖x - ⟪e, x⟫ • e‖ ^ (a - 2)) • (x - ⟪e, x⟫ • e) +
        (2 * ⟪e, x⟫ * ‖x - ⟪e, x⟫ • e‖ ^ a) • e) x := by
  have h1 := (h.elim (hasFDerivAt_norm_rpow_of_ne a) (hasFDerivAt_norm_rpow _)).comp x
    (hasFDerivAt_sub_inner_smul e x)
  refine (h1.mul (hasFDerivAt_one_add_inner_sq e x)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  have hw : ⟪x - ⟪e, x⟫ • e, e⟫ = 0 := by
    rw [real_inner_comm, inner_sub_inner_smul_self_eq_zero he]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_sub_right (𝕜 := ℝ) (x - ⟪e, x⟫ • e),
    real_inner_smul_right, hw, toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- For `1 < a`, the gradient of Pogorelov's function vanishes on the axis `ℝ e`. -/
theorem hasGradientAt_pogorelovSolution_smul_self (he : ‖e‖ = 1) (ha : 1 < a) (t : ℝ) :
    HasGradientAt (pogorelovSolution e a) 0 (t • e) := by
  have h := hasGradientAt_pogorelovSolution he (x := t • e) (.inr ha)
  simpa [real_inner_smul_right, he, Real.zero_rpow (zero_lt_one.trans ha).ne'] using h

/-- **The gradient of Pogorelov's function is locally Hölder.** For `1 < a ≤ 2`, the gradient of
Pogorelov's function is `(a - 1)`-Hölder on compact sets. -/
theorem exists_holderOnWith_gradient_pogorelovSolution (he : ‖e‖ = 1) (ha : 1 < a) (ha2 : a ≤ 2)
    {K : Set E} (hK : IsCompact K) :
    ∃ C, HolderOnWith C (a - 1).toNNReal (∇ (pogorelovSolution e a)) K := by
  obtain ⟨α, rfl⟩ : ∃ α : ℝ≥0, a = 1 + α :=
    ⟨(a - 1).toNNReal, by rw [Real.coe_toNNReal _ (sub_pos.2 ha).le, add_sub_cancel]⟩
  rw [add_sub_cancel_left, Real.toNNReal_coe]
  have hα0 : 0 < α := by simpa using ha
  have hα1 : α ≤ 1 := by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith
  -- `∇ u` is the composition of the `α`-Hölder map `x ↦ (x, ‖x'‖ ^ (α - 1) x')` and of a `C¹` map.
  let F : E → E := fun x => ‖x - ⟪e, x⟫ • e‖ ^ ((α : ℝ) - 1) • (x - ⟪e, x⟫ • e)
  let Ψ : E × E → E := fun p => ((1 + α) * (1 + ⟪e, p.1⟫ ^ 2)) • p.2 +
    (2 * ⟪e, p.1⟫ * ‖p.1 - ⟪e, p.1⟫ • e‖ ^ (1 + (α : ℝ))) • e
  have hΨ : ContDiff ℝ 1 Ψ := by
    have h : ContDiff ℝ 1 fun p : E × E => ⟪e, p.1⟫ := contDiff_const.inner ℝ contDiff_fst
    exact ((contDiff_const.mul (contDiff_const.add (h.pow 2))).smul contDiff_snd).add
      (((contDiff_const.mul h).mul
        ((contDiff_fst.sub (h.smul contDiff_const)).norm_rpow ha)).smul contDiff_const)
  have hF : HolderWith (2 ^ (1 - α : ℝ)) α F := by
    refine (holderWith_norm_rpow_smul_self hα1).comp_lipschitzWith_one ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have := norm_sub_inner_smul_le (x - y) he.le
    rwa [real_inner_comm, inner_sub_right, sub_smul, sub_sub_sub_comm] at this
  obtain ⟨C, hC⟩ := LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
    |>.exists_holderOnWith_of_isCompact (α := α) hα1 hK (subset_univ K)
  have hpair := hC.prodMk (hF.holderOnWith K)
  obtain ⟨L, hL⟩ := hΨ.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.image_of_continuousOn (hpair.continuousOn hα0))
  have h := hL.holderOnWith.comp hpair (mapsTo_image _ _)
  rw [one_mul] at h
  refine ⟨_, h.congr fun x _ => ?_⟩
  simp only [(hasGradientAt_pogorelovSolution he (.inr ha)).gradient, Function.comp_apply, id_eq,
    Ψ, F, smul_smul, show 1 + (α : ℝ) - 2 = α - 1 by ring]

/-- **The Hölder exponent of the gradient is optimal.** For `1 < a`, in dimension at least two, the
gradient of Pogorelov's function is not `β`-Hölder on any neighbourhood of a point of the axis for
an exponent `β > a - 1`. -/
theorem not_holderOnWith_gradient_pogorelovSolution (he : ‖e‖ = 1) (hE : 1 < Module.rank ℝ E)
    (ha : 1 < a) {β : ℝ≥0} (hβ : a - 1 < β) {t : ℝ} {S : Set E} (hS : S ∈ 𝓝 (t • e)) (C : ℝ≥0) :
    ¬ HolderOnWith C β (∇ (pogorelovSolution e a)) S := by
  intro h
  obtain ⟨v, hv, hev⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (𝕜 := ℝ) hE e
  -- On the ray `s ↦ t e + s v`, the component of the gradient along `v` is
  -- `a (1 + t ^ 2) s ^ (a - 1)`.
  have hray : Tendsto (fun s : ℝ => t • e + s • v) (𝓝[>] 0) (𝓝 (t • e)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨T, hT, hTs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hray.eventually hS)
  refine hβ.not_ge (le_of_forall_mem_Ioc_rpow_le_mul_rpow (C := C) hT fun s hs => ?_)
  have hs0 : 0 < s := hs.1
  have hd : ‖∇ (pogorelovSolution e a) (t • e + s • v)‖ ≤ C * s ^ (β : ℝ) := by
    simpa [(hasGradientAt_pogorelovSolution_smul_self he ha t).gradient, dist_eq_norm, norm_smul,
      hv, abs_of_pos hs0] using h.dist_le (hTs hs) (mem_of_mem_nhds hS)
  have hinner : ⟪e, t • e + s • v⟫ = t := by
    simp [inner_add_right, real_inner_smul_right, hev, he]
  have hgrad : ⟪v, ∇ (pogorelovSolution e a) (t • e + s • v)⟫ =
      a * (1 + t ^ 2) * s ^ (a - 1) := by
    have hve : ⟪v, e⟫ = 0 := by rw [real_inner_comm, hev]
    have hpow : s ^ (a - 1) = s ^ (a - 2) * s := by
      rw [← Real.rpow_add_one hs0.ne', sub_add]
      norm_num
    simp only [(hasGradientAt_pogorelovSolution he (.inr ha)).gradient, hinner, hpow, hv, hve,
      add_sub_cancel_left, norm_smul, mul_one, Real.norm_of_nonneg hs0.le, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  calc s ^ (a - 1) ≤ a * (1 + t ^ 2) * s ^ (a - 1) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le ha.le (by nlinarith))
    _ = ⟪v, ∇ (pogorelovSolution e a) (t • e + s • v)⟫ := hgrad.symm
    _ ≤ ‖v‖ * ‖∇ (pogorelovSolution e a) (t • e + s • v)‖ := real_inner_le_norm v _
    _ ≤ C * s ^ (β : ℝ) := by rwa [hv, one_mul]

end Gradient

/-- **Pogorelov's function is not `C²`.** For `1 < a < 2`, in dimension at least two, Pogorelov's
function is not `C²` at any point of the axis `ℝ e`. -/
theorem not_contDiffAt_pogorelovSolution (he : ‖e‖ = 1) (hE : 1 < Module.rank ℝ E) (ha : 1 < a)
    (ha2 : a < 2) (t : ℝ) : ¬ ContDiffAt ℝ 2 (pogorelovSolution e a) (t • e) := fun h => by
  -- Restrict to a plane through the axis, which is complete, so that the gradient is defined.
  obtain ⟨v, hv, hev⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (𝕜 := ℝ) hE e
  let P := Submodule.span ℝ (range ![e, v])
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hP : finrank ℝ P = 2 := by
    have hne : ∀ i, ![e, v] i ≠ 0 := Fin.forall_fin_two.2
      ⟨norm_ne_zero_iff.1 (he.trans_ne one_ne_zero), norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)⟩
    refine (finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne
      fun i j hij => ?_)).trans (Fintype.card_fin 2)
    fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  let e' : P := ⟨e, Submodule.subset_span ⟨0, rfl⟩⟩
  have he' : ‖e'‖ = 1 := (Submodule.norm_coe e').symm.trans he
  have h' : ContDiffAt ℝ 2 (pogorelovSolution e' a) (t • e') :=
    (ContDiffAt.comp (t • e') (g := pogorelovSolution e a) h
      P.subtypeₗᵢ.contDiff.contDiffAt).congr_of_eventuallyEq
        (.of_forall fun x => (P.subtypeₗᵢ.pogorelovSolution_map e' a x).symm)
  obtain ⟨C, S, hS, hC⟩ :=
    (h'.gradient_right (m := 1) (by rw [one_add_one_eq_two])).exists_lipschitzOnWith
  exact not_holderOnWith_gradient_pogorelovSolution he'
    (Module.one_lt_rank_of_one_lt_finrank (by omega)) ha (β := 1)
    (by rw [NNReal.coe_one]; linarith) hS C hC.holderOnWith

/-! ### The Monge–Ampère equation -/

/-- For every exponent `a`, the gradient of Pogorelov's function is differentiable at every point
`x` off the axis `ℝ e`. With `c = a (1 + x₁ ^ 2) ‖x'‖ ^ (a - 2)`, its derivative, the Hessian, is
`c • id` plus an endomorphism with values in the plane of `e` and `x'`. -/
theorem hasFDerivAt_gradient_pogorelovSolution [CompleteSpace E] (he : ‖e‖ = 1) {x : E}
    (hx : x - ⟪e, x⟫ • e ≠ 0) :
    HasFDerivAt (∇ (pogorelovSolution e a))
      ((a * (1 + ⟪e, x⟫ ^ 2) * ‖x - ⟪e, x⟫ • e‖ ^ (a - 2)) • ContinuousLinearMap.id ℝ E +
        (((2 * ‖x - ⟪e, x⟫ • e‖ ^ a -
            a * (1 + ⟪e, x⟫ ^ 2) * ‖x - ⟪e, x⟫ • e‖ ^ (a - 2)) • innerSL ℝ e +
          (2 * a * ⟪e, x⟫ * ‖x - ⟪e, x⟫ • e‖ ^ (a - 2)) •
            innerSL ℝ (x - ⟪e, x⟫ • e)).smulRight e +
        ((2 * a * ⟪e, x⟫ * ‖x - ⟪e, x⟫ • e‖ ^ (a - 2)) • innerSL ℝ e +
          (a * (a - 2) * (1 + ⟪e, x⟫ ^ 2) * ‖x - ⟪e, x⟫ • e‖ ^ (a - 4)) •
            innerSL ℝ (x - ⟪e, x⟫ • e)).smulRight (x - ⟪e, x⟫ • e))) x := by
  have hw (v : E) : ⟪x - ⟪e, x⟫ • e, v - ⟪e, v⟫ • e⟫ = ⟪x - ⟪e, x⟫ • e, v⟫ := by
    rw [inner_sub_right (𝕜 := ℝ) (x - ⟪e, x⟫ • e), real_inner_smul_right, real_inner_comm e,
      inner_sub_inner_smul_self_eq_zero he, mul_zero, sub_zero]
  have hG : ∇ (pogorelovSolution e a) =ᶠ[𝓝 x] fun x => (a * (1 + ⟪e, x⟫ ^ 2)) •
      (‖x - ⟪e, x⟫ • e‖ ^ (a - 2) • (x - ⟪e, x⟫ • e)) +
        ((2 * ⟪e, x⟫) * ‖x - ⟪e, x⟫ • e‖ ^ a) • e := by
    filter_upwards [(hasFDerivAt_sub_inner_smul e x).continuousAt.eventually_ne hx] with y hy
    rw [(hasGradientAt_pogorelovSolution he (.inl hy)).gradient, smul_smul]
  have h1 := (hasFDerivAt_norm_rpow_smul_self_of_ne (a - 2) hx).comp x
    (hasFDerivAt_sub_inner_smul e x)
  have h2 := (hasFDerivAt_norm_rpow_of_ne a hx).comp x (hasFDerivAt_sub_inner_smul e x)
  have h3 := (hasFDerivAt_one_add_inner_sq e x).const_mul a
  have h4 : HasFDerivAt (fun x => 2 * ⟪e, x⟫) ((2 : ℝ) • innerSL ℝ e) x := by
    simpa using ((innerSL ℝ e).hasFDerivAt (x := x)).const_mul 2
  refine (((h3.smul h1).add ((h4.mul h2).smul_const e)).congr_of_eventuallyEq hG).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, hw]
  rw [show a - 2 - 2 = a - 4 by ring]
  generalize x - ⟪e, x⟫ • e = w
  module

/-- **The Hessian determinant of Pogorelov's function.** Off the axis `ℝ e`, in dimension `n`, the
Hessian of `‖x'‖ ^ a * (1 + x₁ ^ 2)` has determinant
`2 a ^ (n - 1) (1 + x₁ ^ 2) ^ (n - 2) ((a - 1) - (a + 1) x₁ ^ 2) ‖x'‖ ^ (n (a - 2) + 2)`. The
power of `‖x'‖` disappears for `a = 2 - 2 / n`. -/
theorem det_fderiv_gradient_pogorelovSolution [FiniteDimensional ℝ E] (he : ‖e‖ = 1) {x : E}
    (hx : x - ⟪e, x⟫ • e ≠ 0) :
    (fderiv ℝ (∇ (pogorelovSolution e a)) x).det =
      2 * a ^ (finrank ℝ E - 1) * (1 + ⟪e, x⟫ ^ 2) ^ (finrank ℝ E - 2) *
        ((a - 1) - (a + 1) * ⟪e, x⟫ ^ 2) *
          ‖x - ⟪e, x⟫ • e‖ ^ (finrank ℝ E * (a - 2) + 2) := by
  have hwe : ⟪x - ⟪e, x⟫ • e, e⟫ = 0 := by
    rw [real_inner_comm, inner_sub_inner_smul_self_eq_zero he]
  have hr : 0 < ‖x - ⟪e, x⟫ • e‖ := norm_pos_iff.2 hx
  rw [(hasFDerivAt_gradient_pogorelovSolution he hx).fderiv]
  generalize x - ⟪e, x⟫ • e = w at hwe hr ⊢
  generalize ⟪e, x⟫ = t
  have hew : ⟪e, w⟫ = 0 := by rw [real_inner_comm, hwe]
  have hE : 2 ≤ finrank ℝ E := by
    have h : LinearIndependent ℝ ![e, w] := linearIndependent_of_ne_zero_of_inner_eq_zero
      (Fin.forall_fin_two.2 ⟨norm_ne_zero_iff.1 (he.trans_ne one_ne_zero), norm_pos_iff.1 hr⟩)
      fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
    simpa using h.fintype_card_le_finrank
  set c := a * (1 + t ^ 2) * ‖w‖ ^ (a - 2) with hc
  -- The Hessian is `c • 1` plus two rank-one endomorphisms, so its determinant is `c ^ (n - 2)`
  -- times the determinant of a matrix of size two.
  let φ : Fin 2 → E →ₗ[ℝ] ℝ :=
    ![((2 * ‖w‖ ^ a - c) • innerSL ℝ e +
        (2 * a * t * ‖w‖ ^ (a - 2)) • innerSL ℝ w : E →L[ℝ] ℝ).toLinearMap,
      ((2 * a * t * ‖w‖ ^ (a - 2)) • innerSL ℝ e +
        (a * (a - 2) * (1 + t ^ 2) * ‖w‖ ^ (a - 4)) • innerSL ℝ w : E →L[ℝ] ℝ).toLinearMap]
  have hM : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.of (fun i j => φ i (![e, w] j)) =
      !![2 * ‖w‖ ^ a, 2 * a * t * ‖w‖ ^ (a - 2) * ‖w‖ ^ 2;
        2 * a * t * ‖w‖ ^ (a - 2),
        c + a * (a - 2) * (1 + t ^ 2) * (‖w‖ ^ (a - 4) * ‖w‖ ^ 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ, hew, hwe, he, mul_assoc]
  have h := LinearMap.det_smul_one_add_sum_smulRight (by simpa) c φ ![e, w]
  rw [hM, Matrix.det_fin_two_of, Fin.sum_univ_two, Fintype.card_fin] at h
  refine Eq.trans (congrArg LinearMap.det ?_) (h.trans ?_)
  · ext v
    simp [φ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hE
    have h1 : ‖w‖ ^ a = ‖w‖ ^ (a - 2) * ‖w‖ ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hr, sub_add_cancel]
    have h2 : ‖w‖ ^ (a - 4) * ‖w‖ ^ 2 = ‖w‖ ^ (a - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hr]; ring_nf
    have h3 : ‖w‖ ^ (((m + 2 : ℕ) : ℝ) * (a - 2) + 2) = (‖w‖ ^ (a - 2)) ^ (m + 2) * ‖w‖ ^ 2 := by
      rw [Real.rpow_add hr, Real.rpow_two, mul_comm (_ : ℝ) (a - 2), Real.rpow_mul_natCast hr.le]
    rw [hm, h1, h2, h3, hc, Nat.add_sub_cancel, Nat.add_succ_sub_one, mul_pow, mul_pow]
    ring

/-- **The slab of convexity is optimal.** In dimension at least two and for `0 < a`, Pogorelov's
function is not convex on any neighbourhood of a point with `x₁ ^ 2 > (a - 1) / (a + 1)`. In
particular, for `n = 2` and `a = 2 - 2 / n = 1` it is not convex on any nonempty open set. -/
theorem not_convexOn_pogorelovSolution (he : ‖e‖ = 1) (hE : 1 < Module.rank ℝ E) (ha : 0 < a)
    {x : E} (hx : (a - 1) / (a + 1) < ⟪e, x⟫ ^ 2) {S : Set E} (hS : S ∈ 𝓝 x) :
    ¬ ConvexOn ℝ S (pogorelovSolution e a) := by
  intro h
  -- There is a point `y` off the axis with the same properties as `x`.
  obtain ⟨y, hy, hyS, hyx⟩ : ∃ y, y - ⟪e, y⟫ • e ≠ 0 ∧ S ∈ 𝓝 y ∧ ⟪e, y⟫ = ⟪e, x⟫ := by
    rcases ne_or_eq (x - ⟪e, x⟫ • e) 0 with h0 | h0
    · exact ⟨x, h0, hS, rfl⟩
    obtain ⟨v, hv, hev⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (𝕜 := ℝ) hE e
    have hline : Tendsto (fun s : ℝ => x + s • v) (𝓝[≠] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ :=
      ((hline.eventually (eventually_mem_nhds_iff.2 hS)).and self_mem_nhdsWithin).exists
    have hes : ⟪e, x + s • v⟫ = ⟪e, x⟫ := by
      rw [inner_add_right, real_inner_smul_right, hev, mul_zero, add_zero]
    refine ⟨x + s • v, ?_, hs, hes⟩
    rw [hes, add_sub_right_comm, h0, zero_add]
    exact smul_ne_zero hs0 (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero))
  -- In the plane of `e` and `y`, the Hessian at `y` has negative determinant.
  let P := Submodule.span ℝ {e, y}
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (toFinite _)
  let e' : P := ⟨e, Submodule.mem_span_of_mem (by simp)⟩
  let y' : P := ⟨y, Submodule.mem_span_of_mem (by simp)⟩
  have he' : ‖e'‖ = 1 := (Submodule.norm_coe e').symm.trans he
  have hinner : ⟪e', y'⟫ = ⟪e, y⟫ := Submodule.coe_inner P e' y'
  have hy' : y' - ⟪e', y'⟫ • e' ≠ 0 := by
    rwa [ne_eq, ← Submodule.coe_eq_zero, Submodule.coe_sub, Submodule.coe_smul, hinner]
  have h' : ConvexOn ℝ (P.subtype ⁻¹' S) (pogorelovSolution e' a) :=
    (h.comp_linearMap P.subtype).congr fun x _ => P.subtypeₗᵢ.pogorelovSolution_map e' a x
  have hd : ∀ᶠ z in 𝓝 y', DifferentiableAt ℝ (pogorelovSolution e' a) z := by
    filter_upwards [(hasFDerivAt_sub_inner_smul e' y').continuousAt.eventually_ne hy'] with z hz
    exact (hasGradientAt_pogorelovSolution he' (.inl hz)).differentiableAt
  have hpos := (h'.isPositive_of_hasFDerivAt_gradient (continuousAt_subtypeVal hyS) hd
    (hasFDerivAt_gradient_pogorelovSolution he' hy').differentiableAt.hasFDerivAt).det_nonneg
  have hneg : (a - 1) - (a + 1) * ⟪e', y'⟫ ^ 2 < 0 := by
    rw [hinner, hyx]
    exact sub_neg.2 ((div_lt_iff₀' (by linarith)).1 hx)
  refine hpos.not_gt ((det_fderiv_gradient_pogorelovSolution he' hy').trans_lt ?_)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
    (Real.rpow_pos_of_pos (norm_pos_iff.2 hy') _)

/-- On the slab `x₁ ^ 2 ≤ r`, where `r ≤ (a - 1) / (a + 1)`, the right-hand side of Pogorelov's
equation, see `mongeAmpereMeasure_ite_pogorelovSolution_of_eq_two_sub`, is bounded between two
constants. The lower one is positive as soon as `r < (a - 1) / (a + 1)`. -/
theorem two_mul_pow_mul_one_add_inner_sq_pow_mul_mem_Icc (ha : 1 < a) {r : ℝ}
    (hr : r ≤ (a - 1) / (a + 1)) {x : E} (hx : ⟪e, x⟫ ^ 2 ≤ r) :
    2 * a ^ (finrank ℝ E - 1) * (1 + ⟪e, x⟫ ^ 2) ^ (finrank ℝ E - 2) *
        ((a - 1) - (a + 1) * ⟪e, x⟫ ^ 2) ∈
      Icc (2 * a ^ (finrank ℝ E - 1) * ((a - 1) - (a + 1) * r))
        (2 * a ^ (finrank ℝ E - 1) * 2 ^ (finrank ℝ E - 2) * (a - 1)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hr' : 0 ≤ (a - 1) - (a + 1) * r := by linarith [(le_div_iff₀ ha1).1 hr]
  have hx1 : ⟪e, x⟫ ^ 2 ≤ 1 := hx.trans (hr.trans ((div_le_one ha1).2 (by linarith)))
  have hx0 : 0 ≤ (a + 1) * ⟪e, x⟫ ^ 2 := by positivity
  have hxr : (a + 1) * ⟪e, x⟫ ^ 2 ≤ (a + 1) * r := by gcongr
  constructor
  · refine mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_)) ?_ hr'
      (by positivity) <;> linarith [sq_nonneg ⟪e, x⟫]
  · gcongr 2 * a ^ (finrank ℝ E - 1) * ?_ ^ (finrank ℝ E - 2) * ?_ <;> linarith

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **The Monge–Ampère measure of Pogorelov's function.** Let `1 < a`, let `n` be the dimension, and
let `Ω` be an open set on which `u = ‖x'‖ ^ a * (1 + x₁ ^ 2)` is convex. Then `u` is an Aleksandrov
solution on `Ω` of
`det D²u = 2 a ^ (n - 1) (1 + x₁ ^ 2) ^ (n - 2) ((a - 1) - (a + 1) x₁ ^ 2) ‖x'‖ ^ (n (a - 2) + 2)`.
There is no singular part on the axis `ℝ e`, although `u` need not be twice differentiable there:
the gradient of `u` vanishes on the axis. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_pogorelovSolution
    (he : ‖e‖ = 1) (ha : 1 < a) {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω (pogorelovSolution e a)) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (pogorelovSolution e a x : EReal) else ⊤) =
      (μ.restrict Ω).withDensity fun x => ENNReal.ofReal
        (2 * a ^ (finrank ℝ E - 1) * (1 + ⟪e, x⟫ ^ 2) ^ (finrank ℝ E - 2) *
          ((a - 1) - (a + 1) * ⟪e, x⟫ ^ 2) *
            ‖x - ⟪e, x⟫ • e‖ ^ (finrank ℝ E * (a - 2) + 2)) := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have : Nontrivial E := nontrivial_of_ne e 0 he0
  have hdiff : Differentiable ℝ (pogorelovSolution e a) :=
    (contDiff_pogorelovSolution e ha).differentiable one_ne_zero
  -- The gradient vanishes on the axis, so the subgradient image of the axis is `{0}`.
  have huN : mongeAmpereMeasure μ
      (fun x => if x ∈ Ω then (pogorelovSolution e a x : EReal) else ⊤) (ℝ ∙ e : Set E) = 0 := by
    rw [mongeAmpereMeasure_ite_apply μ hΩ hu Measure.AbsolutelyContinuous.rfl
      (ℝ ∙ e).isClosed_of_finiteDimensional.measurableSet]
    refine measure_mono_null (iUnion₂_subset fun x hx y hy => ?_) (measure_singleton (0 : E))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx.1
    have := eq_gradient_of_forall_le (u := -pogorelovSolution e a) (p := -y) (hΩ.mem_nhds hx.2)
      (hdiff _).neg fun x' hx' => by
        rw [Pi.neg_apply, Pi.neg_apply, inner_neg_left, real_inner_comm]
        linarith [hy x' hx']
    rwa [gradient_neg, (hasGradientAt_pogorelovSolution_smul_self he ha t).gradient, neg_zero,
      neg_eq_zero] at this
  by_cases htop : (ℝ ∙ e) = ⊤
  · -- In dimension one, `x' = 0` for every `x` and both sides vanish.
    have hn : finrank ℝ E = 1 := by
      rw [← finrank_top ℝ E, ← htop, finrank_span_singleton he0]
    have hx (x : E) : x - ⟪e, x⟫ • e = 0 := by
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : x ∈ ℝ ∙ e)
      rw [real_inner_smul_right, inner_self_eq_one_of_norm_eq_one he, mul_one, sub_self]
    rw [htop, Submodule.top_coe, Measure.measure_univ_eq_zero] at huN
    simp [huN, hx, hn, Real.zero_rpow (zero_lt_one.trans ha).ne']
  -- Otherwise the axis is a proper subspace, so it is null.
  have hN : μ (ℝ ∙ e : Set E) = 0 := Measure.addHaar_submodule μ _ htop
  have hoff {x : E} (hx : x ∉ (ℝ ∙ e : Set E)) : x - ⟪e, x⟫ • e ≠ 0 := fun h =>
    hx (Submodule.mem_span_singleton.2 ⟨⟪e, x⟫, (sub_eq_zero.1 h).symm⟩)
  rw [μ.mongeAmpereMeasure_ite_eq_withDensity_det_of_null hΩ hu hN huN
    (fun x _ => Eventually.of_forall hdiff)
    fun x hx => (hasFDerivAt_gradient_pogorelovSolution he (hoff hx.2)).differentiableAt]
  refine withDensity_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
  rw [det_fderiv_gradient_pogorelovSolution he (hoff hx)]

/-- **Pogorelov's singular solution.** In dimension `n ≥ 3`, let `a = 2 - 2 / n` and let `Ω` be an
open set on which `u = ‖x'‖ ^ a * (1 + x₁ ^ 2)` is convex, for instance the slab
`x₁ ^ 2 < (n - 2) / (3 n - 2)`. Then `u` is an Aleksandrov solution on `Ω` of
`det D²u = 2 a ^ (n - 1) (1 + x₁ ^ 2) ^ (n - 2) ((a - 1) - (a + 1) x₁ ^ 2)`, with a right-hand side
which is a polynomial in `x₁`. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_pogorelovSolution_of_eq_two_sub
    (he : ‖e‖ = 1) (hE : 3 ≤ finrank ℝ E) (ha : a = 2 - 2 / finrank ℝ E) {Ω : Set E}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω (pogorelovSolution e a)) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (pogorelovSolution e a x : EReal) else ⊤) =
      (μ.restrict Ω).withDensity fun x => ENNReal.ofReal
        (2 * a ^ (finrank ℝ E - 1) * (1 + ⟪e, x⟫ ^ 2) ^ (finrank ℝ E - 2) *
          ((a - 1) - (a + 1) * ⟪e, x⟫ ^ 2)) := by
  have hn : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have ha1 : 1 < a := by
    rw [ha, lt_sub_comm, div_lt_iff₀ (by linarith)]
    linarith
  have h0 : (finrank ℝ E : ℝ) * (a - 2) + 2 = 0 := by
    rw [ha]
    field_simp
    ring
  simpa only [h0, Real.rpow_zero, mul_one] using
    μ.mongeAmpereMeasure_ite_pogorelovSolution he ha1 hΩ hu

open scoped Classical in
/-- **Strict convexity cannot be omitted from the interior regularity theory of the Monge–Ampère
equation in dimension at least three** (Pogorelov). Let `n = dim E ≥ 3`. There are a ball `B`, a
convex function `u` on `B` and a smooth function `f`, bounded on `B` between two positive constants,
such that `u` is an Aleksandrov solution of `det D²u = f` on `B` and is not of class `C²` on `B`.
This `u` is of class `C^{1, 1 - 2 / n}` on compact sets, and it is not strictly convex on `B`. -/
theorem
  _root_.MeasureTheory.Measure.exists_mongeAmpereMeasure_ball_eq_withDensity_and_not_contDiffOn_two
    (hE : 3 ≤ finrank ℝ E) :
    ∃ (u f : E → ℝ) (r lam Lam : ℝ), 0 < r ∧ ConvexOn ℝ (Metric.ball 0 r) u ∧
      ContDiff ℝ ∞ f ∧ 0 < lam ∧ (∀ x ∈ Metric.ball 0 r, f x ∈ Icc lam Lam) ∧
      mongeAmpereMeasure μ (fun x => if x ∈ Metric.ball 0 r then (u x : EReal) else ⊤) =
        (μ.restrict (Metric.ball 0 r)).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ContDiff ℝ 1 u ∧
      (∀ K, IsCompact K → ∃ C, HolderOnWith C (1 - 2 / finrank ℝ E) (∇ u) K) ∧
      ¬ ContDiffOn ℝ 2 u (Metric.ball 0 r) ∧ ¬ StrictConvexOn ℝ (Metric.ball 0 r) u := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hn : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  -- The exponent `a = 2 - 2 / n` lies in `(1, 2)`.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 - 2 / finrank ℝ E := ⟨_, rfl⟩
  have ha1 : 1 < a := by
    rw [ha, lt_sub_comm, div_lt_iff₀ (by linarith)]
    linarith
  have ha2 : a < 2 := by
    rw [ha]
    exact sub_lt_self 2 (by positivity)
  have hα : (a - 1).toNNReal = 1 - 2 / finrank ℝ E := by
    rw [ha, NNReal.sub_def]
    congr 1
    push_cast
    ring
  -- A ball of radius less than `√((a - 1) / (a + 1))` is contained in the slab of convexity.
  obtain ⟨r, hr0, hr⟩ := exists_between
    (Real.sqrt_pos.2 (div_pos (sub_pos.2 ha1) (by linarith : 0 < a + 1)))
  rw [Real.lt_sqrt hr0.le] at hr
  have hball (x : E) (hx : x ∈ Metric.ball 0 r) : ⟪e, x⟫ ^ 2 ≤ r ^ 2 := by
    have h := abs_real_inner_le_norm e x
    rw [he, one_mul] at h
    exact sq_le_sq.2 ((h.trans (mem_ball_zero_iff.1 hx).le).trans (le_abs_self r))
  have h0 : Metric.ball 0 r ∈ 𝓝 ((0 : ℝ) • e) := by simpa using Metric.ball_mem_nhds (0 : E) hr0
  have hu : ConvexOn ℝ (Metric.ball 0 r) (pogorelovSolution e a) :=
    (convexOn_pogorelovSolution e ha1).subset (fun x hx => (hball x hx).trans hr.le)
      (convex_ball 0 r)
  refine ⟨pogorelovSolution e a, _, r, _, _, hr0, hu, ?_, ?_,
    fun x hx => two_mul_pow_mul_one_add_inner_sq_pow_mul_mem_Icc ha1 hr.le (hball x hx),
    μ.mongeAmpereMeasure_ite_pogorelovSolution_of_eq_two_sub he hE ha Metric.isOpen_ball hu,
    contDiff_pogorelovSolution e ha1, fun K hK => ?_, fun h => ?_,
    not_strictConvexOn_pogorelovSolution he (zero_lt_one.trans ha1).ne' h0⟩
  · have h : ContDiff ℝ ∞ fun x : E => ⟪e, x⟫ := contDiff_const.inner ℝ contDiff_id
    fun_prop
  · have : 0 < (a - 1) - (a + 1) * r ^ 2 := by linarith [(lt_div_iff₀ (by linarith)).1 hr]
    positivity
  · exact hα ▸ exists_holderOnWith_gradient_pogorelovSolution he ha1 ha2.le hK
  · exact not_contDiffAt_pogorelovSolution he (Module.one_lt_rank_of_one_lt_finrank (by omega))
      ha1 ha2 0 (h.contDiffAt h0)

end Measure

end TauCeti
