/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.ODE.CenterEquation.Transverse
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Inequalities.Hardy.Integral
import TauCeti.Analysis.InnerProductSpace.Projection.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Amplitude
import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Projection
import TauCeti.Analysis.ODE.GreenIntegral.Weighted
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# The tail estimate at a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` with a degenerate end at
`+∞`, velocity `v = u_s`, tail weight `σ = TauCeti.tailWeight v c a` (equal to `‖v‖⁻¹` on
`[a + 1, ∞)`) and longitudinal projections `Π_L(s)` onto the lines `ℝ ∙ v s`. The weighted spaces
`W_u` and `L_u` of the end (`TauCeti.DegenerateEndWeight.weightedSobolev`,
`TauCeti.DegenerateEndWeight.weightedLp`) have the norms

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (Π_L ξ)'‖_{L^q}`,
`‖η‖_{L_u} = ‖σ^{1/2} η‖_{L^q} + ‖σ Π_L η‖_{L^q}`,

and the linearized operator `ξ ↦ ξ' + B ξ` is bounded from `W_u` to `L_u`
(`TauCeti.DegenerateEndWeight.linearizedCLM`). This file proves the reverse estimate far out on
the degenerate end: there are `b` and `C` with `‖ξ‖_{W_u} ≤ C ‖ξ' + B ξ‖_{L_u}` for every
compactly supported `C¹` section `ξ` vanishing on `(-∞, b]`
(`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_add_eLpNorm_deriv_proj_le`).
This is the estimate at the degenerate end in the semi-Fredholm property of `W_u → L_u`.

The hypotheses are the fold estimates `‖v‖ ≍ s⁻²` and `v' = O(s⁻³)`, and that the velocity
approaches the line of a vector `e`, the kernel direction of the limit operator: the component of
`v` orthogonal to `e` is `O(s⁻³)`. The linearization `B(s)` is symmetric and solved by the
velocity, `v' + B v = 0`, and converges to `B₀`; on the orthogonal complement of `e`, `-B₀` agrees
with an operator `A` on `E` whose exponential has an exponential dichotomy. For a symmetric `B₀`
with kernel `ℝ ∙ e` and a spectral gap, `A` is `-B₀` minus the projection onto `ℝ ∙ e`.

The proof splits `ξ = α v + x` with `x` orthogonal to `e`, the amplitude being
`α = ⟪e, ξ⟫ / ⟪e, v⟫`. Since `v' + B v = 0`, the image is `η = ξ' + B ξ = α' v + x' + B x`.

* **Transverse part.** `x' - A x - r = η - α' v` with `r = -(B - B₀) x` small on the tail, so the
  transverse estimate
  (`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy`)
  bounds the `W^{1,q}` terms of `σ^{1/2} x` by `‖σ^{1/2} η‖_{L^q} + ε ‖α'‖_{L^q}`, where
  `σ^{1/2} ‖v‖ = ‖v‖^{1/2} ≤ ε` on the tail.
* **Longitudinal part.** Pairing with `v` gives `α' ‖v‖² = ⟪v, η⟫ - ⟪Q v, x'⟫ + ⟪v', x⟫` for the
  projection `Q` onto the complement of `e`, so `‖α'‖_{L^q}` is bounded by `‖σ Π_L η‖_{L^q}` and a
  multiple `K` of the `W^{1,q}` terms of `σ^{1/2} x`, since `σ^{3/2} ‖Q v‖` and `σ^{3/2} ‖v'‖`
  are bounded.
* **Absorption.** For `ε K C ≤ 1/2` the two bounds close up to a bound on `‖α'‖_{L^q}`, and since
  `α(b) = 0`, Hardy's inequality bounds `‖σ^{1/2} α v‖_{L^q}` by `‖α'‖_{L^q}`
  (`TauCeti.eLpNorm_sqrt_tailWeight_smul_smul_le`, `TauCeti.hardy_eLpNorm_Ioi_inv_smul_le`).
* **The derivative terms.** `(σ^{1/2} ξ)' = (σ^{1/2})' ξ + σ^{1/2} (η - B ξ)` and
  `σ (Π_L ξ)' = σ Π_L' ξ + σ Π_L (η - B ξ)`, where `σ ‖Π_L'‖` and `σ ‖Π_L B‖` are at most
  `K σ^{1/2}`, so both are bounded by the `L_u` norm of `η` and `‖σ^{1/2} ξ‖_{L^q}`.

As in `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace`, sections are maps from the line into a
fixed space `E`, so `W^{1,q}` measures the derivative in `s` only.

## Main results

* `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_add_eLpNorm_deriv_proj_le`:
  the `W_u` norm of a section far out on a degenerate end is bounded by the `L_u` norm of its
  image under the linearized operator.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 327.
-/

public section

noncomputable section

open Filter MeasureTheory Set Asymptotics Topology NormedSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Auxiliary bounds -/

/-- A function vanishing on `(-∞, b]` vanishes near every `t < b`, so its derivative vanishes
there. -/
private theorem eventuallyEq_zero_and_deriv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {b t : ℝ} (hf : ∀ s ≤ b, f s = 0) (ht : t < b) :
    f =ᶠ[𝓝 t] (fun _ ↦ 0) ∧ deriv f t = 0 := by
  have h : f =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs using hf s hs.le
  exact ⟨h, by rw [h.deriv_eq, deriv_const]⟩

/-- **The longitudinal component of the linearized equation.** Let `T` be symmetric with
`T v = -v'`, and let `η = a v + x' + T x` with `x'` orthogonal to `e`. Then the amplitude `a` is
bounded by `‖v‖⁻¹ ‖Π η‖ + ‖v‖⁻² (‖Q v‖ ‖x'‖ + ‖v'‖ ‖x‖)`, for the projection `Π` onto `ℝ ∙ v` and
the projection `Q` onto the orthogonal complement of `e`. -/
private theorem abs_le_of_eq_smul_add_add {e v v' η x x' : E} {T : E →L[ℝ] E} {a : ℝ}
    (hv : v ≠ 0) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (hTv : T v = -v') (hx' : x' ∈ (ℝ ∙ e)ᗮ)
    (hη : η = a • v + x' + T x) :
    |a| ≤ ‖v‖⁻¹ * ‖(ℝ ∙ v).starProjection η‖ +
      ‖v‖⁻¹ ^ 2 * (‖(ℝ ∙ e)ᗮ.starProjection v‖ * ‖x'‖ + ‖v'‖ * ‖x‖) := by
  -- the inner product of the equation with `v`
  have hinner : ⟪v, η⟫ = a * ‖v‖ ^ 2 + ⟪(ℝ ∙ e)ᗮ.starProjection v, x'⟫ - ⟪v', x⟫ := by
    rw [hη, inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx',
      ← ContinuousLinearMap.coe_coe T, ← hT v x, ContinuousLinearMap.coe_coe, hTv, inner_neg_left]
    ring
  have hproj : ‖v‖⁻¹ * ‖(ℝ ∙ v).starProjection η‖ = ‖v‖⁻¹ ^ 2 * |⟪v, η⟫| := by
    rw [Submodule.norm_starProjection_singleton_apply, Real.norm_eq_abs]
    ring
  have ha : a = ‖v‖⁻¹ ^ 2 * (⟪v, η⟫ - ⟪(ℝ ∙ e)ᗮ.starProjection v, x'⟫ + ⟪v', x⟫) := by
    rw [hinner]
    field_simp
    ring
  rw [hproj, ← mul_add, ha, abs_mul, abs_of_pos (by positivity)]
  gcongr
  have h₁ := abs_real_inner_le_norm ((ℝ ∙ e)ᗮ.starProjection v) x'
  have h₂ := abs_real_inner_le_norm v' x
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [neg_abs_le ⟪v, η⟫, le_abs_self ⟪v, η⟫]

/-- The amplitude of a section along `v` with respect to the orthogonal complement of `e`: if `ξ`
vanishes on `(-∞, b]` and `⟪e, v⟫ ≠ 0` on `(b₀, ∞)` with `b₀ < b`, then `ξ = α v + x` with `α` a
`C¹` function vanishing wherever `ξ` does and `x` orthogonal to `e`. -/
private theorem exists_amplitude {e : E} {v ξ : ℝ → E} {b₀ b : ℝ} (hbb : b₀ < b)
    (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ) (hξb : ∀ t ≤ b, ξ t = 0)
    (he : ∀ t > b₀, ⟪e, v t⟫ ≠ 0) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ (∀ t, ξ t = 0 → α t = 0) ∧
      ∀ t, ξ t - α t • v t ∈ (ℝ ∙ e)ᗮ := by
  refine ⟨fun t ↦ ⟪e, ξ t⟫ / ⟪e, v t⟫, contDiff_iff_contDiffAt.2 fun t ↦ ?_,
    fun t ht ↦ by simp [ht], fun t ↦ ?_⟩
  · rcases lt_or_ge b₀ t with ht | ht
    · exact (contDiffAt_const.inner ℝ hξ.contDiffAt).div (contDiffAt_const.inner ℝ hv.contDiffAt)
        (he t ht)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_zero_and_deriv_eq_zero (fun s hs ↦ by simp [hξb s hs])
          (ht.trans_lt hbb)).1
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
    rcases lt_or_ge b₀ t with ht | ht
    · rw [div_mul_cancel₀ _ (he t ht), sub_self]
    · simp [hξb t (ht.trans hbb.le)]

omit [InnerProductSpace ℝ E] in
/-- On the tail, where `σ = ‖v‖⁻¹`, a bound `σ^{3/2} ‖y‖ ≤ K` gives `σ² ‖y‖ ≤ K σ^{1/2}`. -/
private theorem inv_sq_mul_le_of_mul_inv_mul_sqrt_le {F : Type*} [NormedAddCommGroup F] {w : E}
    {y : F} {K : ℝ} (hy : ‖y‖ * ‖w‖⁻¹ * √‖w‖⁻¹ ≤ K) : ‖w‖⁻¹ ^ 2 * ‖y‖ ≤ K * √‖w‖⁻¹ :=
  calc ‖w‖⁻¹ ^ 2 * ‖y‖ = ‖y‖ * ‖w‖⁻¹ * √‖w‖⁻¹ * √‖w‖⁻¹ := by
        rw [mul_assoc _ (√_), Real.mul_self_sqrt (by positivity)]
        ring
    _ ≤ K * √‖w‖⁻¹ := by gcongr

/-! ### The weighted estimate on a tail -/

/-- **The longitudinal part of a section vanishing on `(-∞, b]`.** If on `(b, ∞)`, `a + 1 ≤ b`,
`0 < b`, the decay bound `t ‖v‖^{1/2} ≤ K₅` holds and `α` is `C¹` with `α = 0` on `(-∞, b]`, then
`‖σ^{1/2} α v‖_{L^q} ≤ K₅ (q / (q - 1)) ‖α'‖_{L^q}`, by Hardy's inequality. -/
private theorem eLpNorm_sqrt_tailWeight_smul_smul_le_deriv {v : ℝ → E} {α : ℝ → ℝ}
    {c a b K₅ : ℝ} {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) (hab : a + 1 ≤ b) (hb : 0 < b)
    (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0) (hα : ContDiff ℝ 1 α)
    (hαb : ∀ t ≤ b, α t = 0) (hK₅ : ∀ t > b, t * √‖v t‖ ≤ K₅) :
    eLpNorm (fun t ↦ √(tailWeight v c a t) • (α t • v t)) q volume ≤
      ENNReal.ofReal K₅ * ENNReal.ofReal (q.toReal / (q.toReal - 1)) *
        eLpNorm (deriv α) q volume := by
  rw [← eLpNorm_restrict_eq_of_support_subset (s := Ioi b)
    (f := fun t ↦ √(tailWeight v c a t) • (α t • v t))
    (((contDiff_tailWeight hv hne).continuous.sqrt.smul
      (hα.continuous.smul hv.continuous)).aestronglyMeasurable)
    fun t ht ↦ lt_of_not_ge fun h ↦ ht (by simp [hαb t h])]
  have hhardy := hardy_eLpNorm_Ioi_inv_smul_le hq hq' hb.le (F := α)
    fun y _ ↦ hα.contDiffOn.absolutelyContinuousOnInterval
  rw [hαb b le_rfl, eNorm_zero, zero_mul, zero_add] at hhardy
  calc _ ≤ ENNReal.ofReal K₅ * eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) :=
        eLpNorm_sqrt_tailWeight_smul_smul_le hab hb hv.continuous.continuousOn
          (fun s hs ↦ hne s (by linarith [hs.out])) hK₅ hα.continuous.aestronglyMeasurable
    _ ≤ ENNReal.ofReal K₅ * (ENNReal.ofReal (q.toReal / (q.toReal - 1)) *
          eLpNorm (deriv α) q volume) := by
        gcongr
        refine le_trans (b := ENNReal.ofReal (q.toReal / (q.toReal - 1)) *
          eLpNorm (deriv α) q (volume.restrict (Ioi b))) ?_ ?_
        · simpa only [smul_eq_mul] using hhardy
        · gcongr
          exact Measure.restrict_le_self
    _ = _ := (mul_assoc _ _ _).symm

/-- The absorption step of the tail estimate: if `S ≤ H D + W₁`, `W₁ + W₂ ≤ c (N₁ + m D)` and
`D ≤ N₂ + k (W₁ + W₂)` with `k c m ≤ 1/2` and `D` finite, then
`S ≤ ((H + c m) 2 (1 + k c) + c) (N₁ + N₂)`. -/
private theorem le_mul_add_of_absorb {S D W₁ W₂ N₁ N₂ H k c m : ℝ≥0∞} (hD : D ≠ ∞)
    (hS : S ≤ H * D + W₁) (hW : W₁ + W₂ ≤ c * (N₁ + m * D)) (hII : D ≤ N₂ + k * (W₁ + W₂))
    (h : k * c * m ≤ 2⁻¹) :
    S ≤ ((H + c * m) * 2 * (1 + k * c) + c) * (N₁ + N₂) := by
  -- half of `D` is absorbed into the left-hand side, which is finite
  have hAle : D ≤ 2 * (N₂ + k * c * N₁) := by
    refine (ENNReal.le_mul_two_of_le_add_div_two hD ?_).trans_eq (mul_comm _ _)
    calc D ≤ N₂ + k * (c * (N₁ + m * D)) := hII.trans (by gcongr)
      _ = (N₂ + k * c * N₁) + (k * c * m) * D := by ring
      _ ≤ (N₂ + k * c * N₁) + 2⁻¹ * D := by gcongr
      _ = (N₂ + k * c * N₁) + D / 2 := by rw [ENNReal.div_eq_inv_mul]
  calc S ≤ H * D + (W₁ + W₂) := hS.trans (by gcongr; exact le_self_add)
    _ ≤ H * D + c * (N₁ + m * D) := by gcongr
    _ = (H + c * m) * D + c * N₁ := by ring
    _ ≤ (H + c * m) * (2 * (N₂ + k * c * N₁)) + c * N₁ := by gcongr
    _ ≤ (H + c * m) * (2 * (N₂ + k * c * N₁)) + c * N₁ +
          ((H + c * m) * 2 * N₁ + (H + c * m) * 2 * (k * c) * N₂ + c * N₂) := le_self_add
    _ = _ := by ring

/-- With `ε = (2 (k max C 0 + 1))⁻¹`, the absorption condition `k C ε ≤ 1/2` holds. -/
private theorem ofReal_mul_ofReal_mul_ofReal_inv_le {k C : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal k * ENNReal.ofReal C * ENNReal.ofReal (2 * (k * max C 0 + 1))⁻¹ ≤ 2⁻¹ :=
  calc _ ≤ ENNReal.ofReal k * ENNReal.ofReal (max C 0) *
        ENNReal.ofReal (2 * (k * max C 0 + 1))⁻¹ := by gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (k * max C 0 * (2 * (k * max C 0 + 1))⁻¹) := by
        rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal 2⁻¹ := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hk (le_max_right C 0)]
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The three terms of the `W_u` norm: if `S ≤ D (N₁ + N₂)`, `T ≤ N₁ + k₂ S` and
`U ≤ N₂ + k₃ S`, then `S + T + U ≤ ((1 + k₂ + k₃) D + 1) (N₁ + N₂)`. -/
private theorem add_add_le_mul_add_mul {S T U N₁ N₂ k₂ k₃ D : ℝ≥0∞} (hS : S ≤ D * (N₁ + N₂))
    (hT : T ≤ N₁ + k₂ * S) (hU : U ≤ N₂ + k₃ * S) :
    S + T + U ≤ ((1 + k₂ + k₃) * D + 1) * (N₁ + N₂) :=
  calc S + T + U ≤ S + (N₁ + k₂ * S) + (N₂ + k₃ * S) := by gcongr
    _ = (1 + k₂ + k₃) * S + (N₁ + N₂) := by ring
    _ ≤ (1 + k₂ + k₃) * (D * (N₁ + N₂)) + (N₁ + N₂) := by gcongr
    _ = _ := by ring


/-- **The amplitude–transverse decomposition on a tail.** If `ξ` vanishes on `(-∞, b]`, and on
`(b₀, ∞)`, `b₀ < b`, `⟪e, v⟫ ≠ 0` and `v' + B v = 0`, then `ξ = α v + x` with a `C¹` amplitude `α`
and a `C¹` section `x` orthogonal to `e`, both vanishing where `ξ` does, and
`ξ' + B ξ = α' v + x' + B x`. -/
private theorem exists_amplitude_transverse {e : E} {v ξ : ℝ → E} {B : ℝ → E →L[ℝ] E}
    {b₀ b : ℝ} (hbb : b₀ < b) (hv : ContDiff ℝ 1 v) (hξ : ContDiff ℝ 1 ξ)
    (hξb : ∀ t ≤ b, ξ t = 0) (htail : ∀ t > b₀, ⟪e, v t⟫ ≠ 0 ∧ B t (v t) = -deriv v t) :
    ∃ (α : ℝ → ℝ) (x : ℝ → E), ContDiff ℝ 1 α ∧ ContDiff ℝ 1 x ∧
      (∀ t, ξ t = 0 → α t = 0 ∧ x t = 0) ∧ (∀ t ≤ b₀, deriv α t = 0) ∧
      (∀ t, ξ t = α t • v t + x t) ∧ (∀ t, x t ∈ (ℝ ∙ e)ᗮ) ∧ (∀ t, deriv x t ∈ (ℝ ∙ e)ᗮ) ∧
      ∀ t, deriv ξ t + B t (ξ t) = deriv α t • v t + deriv x t + B t (x t) := by
  obtain ⟨α, hα, hα0, hαX⟩ := exists_amplitude hbb hv hξ hξb fun t ht ↦ (htail t ht).1
  -- the section and its amplitude vanish on `(-∞, b]`, so their derivatives vanish on `(-∞, b₀]`
  have hξ0 : ∀ t ≤ b₀, ξ t = 0 ∧ deriv ξ t = 0 ∧ α t = 0 ∧ deriv α t = 0 := fun t ht ↦
    ⟨hξb t (ht.trans hbb.le), (eventuallyEq_zero_and_deriv_eq_zero hξb (ht.trans_lt hbb)).2,
      hα0 t (hξb t (ht.trans hbb.le)), (eventuallyEq_zero_and_deriv_eq_zero
        (fun s hs ↦ hα0 s (hξb s hs)) (ht.trans_lt hbb)).2⟩
  set x' : ℝ → E := fun t ↦ deriv ξ t - (α t • deriv v t + deriv α t • v t) with hx'_def
  have hdE : ∀ t, HasDerivAt (fun t ↦ ξ t - α t • v t) (x' t) t := fun t ↦
    (hξ.differentiable one_ne_zero t).hasDerivAt.sub
      ((hα.differentiable one_ne_zero t).hasDerivAt.smul
        (hv.differentiable one_ne_zero t).hasDerivAt)
  -- `x` takes values in the closed subspace `(ℝ ∙ e)ᗮ`, so its derivative does too
  have hdX : ∀ t, x' t ∈ (ℝ ∙ e)ᗮ := fun t ↦ by
    have h1 := (ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.comp_hasDerivAt t
      ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt t (hdE t))
    simp only [Submodule.subtypeL_apply, Function.comp_def,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.2 (hαX _)] at h1
    rw [← h1.unique (hdE t)]
    exact Submodule.starProjection_apply_mem _ _
  refine ⟨α, fun t ↦ ξ t - α t • v t, hα, hξ.sub (hα.smul hv),
    fun t h ↦ ⟨hα0 t h, by simp [h, hα0 t h]⟩, fun t ht ↦ (hξ0 t ht).2.2.2,
    fun t ↦ (add_sub_cancel _ _).symm, hαX, fun t ↦ by rw [(hdE t).deriv]; exact hdX t, fun t ↦ ?_⟩
  rw [(hdE t).deriv]
  rcases lt_or_ge b₀ t with ht | ht
  · rw [map_sub, map_smul, (htail t ht).2]
    simp only [hx'_def]
    module
  · obtain ⟨h1, h2, h3, h4⟩ := hξ0 t ht
    simp [hx'_def, h1, h2, h3, h4]

/-- **The transverse estimate for the decomposition.** With `ξ = α v + x` as in
`exists_amplitude_transverse` and `T` the transverse estimate for an operator `A` equal to `-B₀`
on the complement of `e`, the `W^{1,q}` terms of `σ^{1/2} x` are bounded by
`‖σ^{1/2} (ξ' + B ξ)‖_{L^q}` and `ε ‖α'‖_{L^q}`, where `σ^{1/2} ‖v‖ ≤ ε` on the tail. -/
private theorem eLpNorm_transverse_le {e : E} {v ξ x : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {B₀ A : E →L[ℝ] E} {α : ℝ → ℝ} {c a b₀ δ C₁ ε : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hab : a + 1 ≤ b₀) (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c)
    (hB : Continuous B) (hA : ∀ y ∈ (ℝ ∙ e)ᗮ, A y = -B₀ y)
    (hT : ∀ x r : ℝ → E, ContDiff ℝ 1 x → HasCompactSupport x → AEStronglyMeasurable r →
      (∀ t, ‖r t‖ ≤ δ * ‖x t‖) →
      eLpNorm (fun t ↦ √(tailWeight v c a t) • x t) q volume +
          eLpNorm (deriv fun t ↦ √(tailWeight v c a t) • x t) q volume ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv x t - A (x t) - r t)) q volume)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hα : ContDiff ℝ 1 α)
    (hx : ContDiff ℝ 1 x) (hxX : ∀ t, x t ∈ (ℝ ∙ e)ᗮ) (hx0 : ∀ t, ξ t = 0 → x t = 0)
    (hξ0 : ∀ t ≤ b₀, ξ t = 0 ∧ deriv ξ t = 0 ∧ deriv α t = 0)
    (hsplit : ∀ t, deriv ξ t + B t (ξ t) = deriv α t • v t + deriv x t + B t (x t))
    (hε : 0 ≤ ε) (htail : ∀ t > b₀, ‖B t - B₀‖ ≤ δ ∧ √‖v t‖ ≤ ε) :
    eLpNorm (fun t ↦ √(tailWeight v c a t) • x t) q volume +
        eLpNorm (deriv fun t ↦ √(tailWeight v c a t) • x t) q volume ≤
      ENNReal.ofReal C₁ *
        (eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv ξ t + B t (ξ t))) q volume +
          ENNReal.ofReal ε * eLpNorm (deriv α) q volume) := by
  set ρ : ℝ → ℝ := fun t ↦ √(tailWeight v c a t)
  set η : ℝ → E := fun t ↦ deriv ξ t + B t (ξ t) with hη_def
  have hρd : ContDiff ℝ 1 ρ := (contDiff_tailWeight hv hne).sqrt fun s ↦
    (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s).ne'
  have hηc : Continuous η := (hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous)
  have hα'c : Continuous (deriv α) := hα.continuous_deriv le_rfl
  -- with the perturbation `r = -(B - B₀) x`, `x' - A x - r = x' + B x = η - α' v`
  have hr : ∀ t, ‖-(B t - B₀) (x t)‖ ≤ δ * ‖x t‖ := fun t ↦ by
    rcases lt_or_ge b₀ t with ht | ht
    · rw [norm_neg]
      exact (B t - B₀).le_of_opNorm_le (htail t ht).1 _
    · simp [hx0 t (hξ0 t ht).1]
  have hW := hT x (fun t ↦ -(B t - B₀) (x t)) hx (hξc.mono fun t ht h ↦ ht (hx0 t h))
    ((hB.sub continuous_const).clm_apply hx.continuous).neg.aestronglyMeasurable hr
  have htr : ∀ t, deriv x t - A (x t) - -(B t - B₀) (x t) = η t - deriv α t • v t := fun t ↦ by
    rw [hA _ (hxX t), sub_apply]
    simp only [hη_def]
    rw [hsplit t]
    abel
  simp only [htr] at hW
  refine hW.trans (mul_le_mul_right ?_ _)
  -- the source `η - α' v` costs `‖σ^{1/2} η‖ + ε ‖α'‖`, since `σ^{1/2} ‖v‖ = ‖v‖^{1/2}`
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le (A := 1) (B := ε.toNNReal)
    (g := fun t ↦ ρ t • η t) hq
    (hρd.continuous.smul (hηc.sub (hα'c.smul hv.continuous))).aestronglyMeasurable
    (hρd.continuous.smul hηc).aestronglyMeasurable hα'c.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)).trans_eq
    (by rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε])
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ hε]
  rcases lt_or_ge b₀ t with ht | ht
  · have hvt : 0 < ‖v t‖ := norm_pos_iff.2 (hne t (by linarith))
    have hρv : ρ t * ‖v t‖ = √‖v t‖ := by
      simp only [ρ, tailWeight_of_add_one_le (hab.trans ht.le), Real.sqrt_inv]
      field_simp
      rw [Real.sq_sqrt hvt.le]
    rw [smul_sub]
    calc _ ≤ ‖ρ t • η t‖ + ‖ρ t • deriv α t • v t‖ := norm_sub_le _ _
      _ = ‖ρ t • η t‖ + ‖deriv α t‖ * (ρ t * ‖v t‖) := by
          rw [smul_comm, norm_smul (deriv α t), norm_smul (ρ t) (v t),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ‖ρ t • η t‖ + ‖deriv α t‖ * ε := by
          rw [hρv]
          gcongr
          exact (htail t ht).2
      _ = _ := by ring
  · obtain ⟨h1, h2, h4⟩ := hξ0 t ht
    simp [hη_def, h1, h2, h4]

/-- **The longitudinal estimate for the decomposition.** With `ξ = α v + x` as in
`exists_amplitude_transverse`, if `B` is symmetric with `v' + B v = 0` and `‖Q v‖`, `‖v'‖` are at
most `K ‖v‖^{3/2}` on the tail, then `‖α'‖_{L^q}` is bounded by the longitudinal `L_u` term
`‖σ Π_L (ξ' + B ξ)‖_{L^q}` and `K (1 + K₁)` times the `W^{1,q}` terms of `σ^{1/2} x`. -/
private theorem eLpNorm_deriv_amplitude_le [CompleteSpace E] {e : E} {v ξ : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {α : ℝ → ℝ} {x : ℝ → E} {c a b₀ K₁ K : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hab : a + 1 ≤ b₀) (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c)
    (hB : Continuous B) (hξ : ContDiff ℝ 1 ξ) (hα : ContDiff ℝ 1 α) (hx : ContDiff ℝ 1 x)
    (hK₁ : 0 ≤ K₁)
    (hρ' : ∀ t, |deriv (fun t ↦ √(tailWeight v c a t)) t| ≤ K₁ * √(tailWeight v c a t))
    (hK : 0 ≤ K) (hα'0 : ∀ t ≤ b₀, deriv α t = 0) (hdxX : ∀ t, deriv x t ∈ (ℝ ∙ e)ᗮ)
    (hsplit : ∀ t, deriv ξ t + B t (ξ t) = deriv α t • v t + deriv x t + B t (x t))
    (htail : ∀ t > b₀, (B t : E →ₗ[ℝ] E).IsSymmetric ∧ B t (v t) = -deriv v t ∧
      ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧
      ‖deriv v t‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K) :
    eLpNorm (deriv α) q volume ≤
      eLpNorm (fun t ↦ tailWeight v c a t • (ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))) q
          volume +
        ENNReal.ofReal (K * (1 + K₁)) *
          (eLpNorm (fun t ↦ √(tailWeight v c a t) • x t) q volume +
            eLpNorm (deriv fun t ↦ √(tailWeight v c a t) • x t) q volume) := by
  set σ : ℝ → ℝ := tailWeight v c a
  set ρ : ℝ → ℝ := fun t ↦ √(σ t)
  have hσpos : ∀ t, 0 < σ t := tailWeight_pos hc fun s hs ↦ hne s hs.le
  have hρd : ContDiff ℝ 1 ρ := (contDiff_tailWeight hv hne).sqrt fun s ↦ (hσpos s).ne'
  have hρx := (hρd.continuous.smul hx.continuous).aestronglyMeasurable (μ := volume)
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le (A := 1) (B := (K * (1 + K₁)).toNNReal)
    (g := fun t ↦ σ t • (ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t)))
    (h := fun t ↦ ‖ρ t • x t‖ + ‖deriv (fun t ↦ ρ t • x t) t‖) hq
    (hα.continuous_deriv le_rfl).aestronglyMeasurable
    ((contDiff_tailWeight hv hne).continuous.aestronglyMeasurable.smul
      (hv.continuous.aestronglyMeasurable.starProjection_span_singleton (𝕜 := ℝ)
        ((hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous)).aestronglyMeasurable))
    (hρx.norm.add (aestronglyMeasurable_deriv _ _).norm) (ae_of_all _ fun t ↦ ?_)).trans ?_
  swap
  · rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    gcongr
    refine (eLpNorm_add_le (f := fun t ↦ ‖ρ t • x t‖)
      (g := fun t ↦ ‖deriv (fun t ↦ ρ t • x t) t‖) hq).trans_eq ?_
    rw [eLpNorm_norm (fun t ↦ ρ t • x t) hρx, eLpNorm_norm _ (aestronglyMeasurable_deriv _ _)]
  have hρ0 : 0 ≤ ρ t := Real.sqrt_nonneg _
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (by positivity),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg (ρ t • x t)) (norm_nonneg _))]
  rcases lt_or_ge b₀ t with ht | ht
  · obtain ⟨hsym, hBv, hP, hv'⟩ := htail t ht
    have hvt : v t ≠ 0 := hne t (by linarith)
    have hσt : σ t = ‖v t‖⁻¹ := tailWeight_of_add_one_le (hab.trans ht.le)
    have hlong := abs_le_of_eq_smul_add_add hvt hsym hBv (hdxX t) (hsplit t)
    have h1 := inv_sq_mul_le_of_mul_inv_mul_sqrt_le hP
    have h2 := inv_sq_mul_le_of_mul_inv_mul_sqrt_le hv'
    have hρt : ρ t = √‖v t‖⁻¹ := by simp only [ρ, hσt]
    rw [← hρt] at h1 h2
    -- `σ^{1/2} x' = (σ^{1/2} x)' - (σ^{1/2})' x`
    have hρx' : ρ t * ‖deriv x t‖ ≤ ‖deriv (fun t ↦ ρ t • x t) t‖ + K₁ * (ρ t * ‖x t‖) := by
      have h := norm_sub_le (ρ t • deriv x t + deriv ρ t • x t) (deriv ρ t • x t)
      rw [add_sub_cancel_right, norm_smul, norm_smul (deriv ρ t), Real.norm_of_nonneg hρ0,
        Real.norm_eq_abs, ← deriv_fun_smul (hρd.differentiable one_ne_zero t)
          (hx.differentiable one_ne_zero t)] at h
      refine h.trans (add_le_add le_rfl ?_)
      rw [← mul_assoc]
      gcongr
      exact hρ' t
    rw [norm_smul (σ t), Real.norm_of_nonneg (hσpos t).le, norm_smul (ρ t),
      Real.norm_of_nonneg hρ0, Real.norm_eq_abs, hσt]
    -- `‖v‖⁻² ‖Q v‖ ‖x'‖ + ‖v‖⁻² ‖v'‖ ‖x‖ ≤ K σ^{1/2} (‖x'‖ + ‖x‖)`, then the product rule
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (deriv x t)),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg (x t)), mul_le_mul_of_nonneg_left hρx' hK,
      mul_nonneg (mul_nonneg hK hK₁) (norm_nonneg (deriv (fun t ↦ ρ t • x t) t))]
  · rw [hα'0 t ht, norm_zero]
    positivity

/-- **The core of the tail estimate**, with explicit constants. On `(b₀, ∞)` let `σ = ‖v‖⁻¹`, let
the velocity solve `v' + B v = 0` with `B` symmetric and close to `B₀`, let `v` point nearly along
`e` and let `T` be the transverse estimate for an operator `A` equal to `-B₀` on the complement
of `e`. Then for a
section `ξ` vanishing on `(-∞, b]`, `‖σ^{1/2} ξ‖_{L^q}` is bounded by the two terms of the `L_u`
norm of `η = ξ' + B ξ`. -/
private theorem eLpNorm_sqrt_tailWeight_smul_le_of_transverse [CompleteSpace E] {e : E}
    {v ξ : ℝ → E} {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E}
    {A : E →L[ℝ] E} {c a b₀ b δ C₁ K₁ K K₅ ε : ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q ≠ ∞) (hab : a + 1 ≤ b₀) (hbb : b₀ < b) (hb : 0 < b) (hv : ContDiff ℝ 1 v)
    (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c) (hB : Continuous B) (hA : ∀ y ∈ (ℝ ∙ e)ᗮ, A y = -B₀ y)
    (hT : ∀ x r : ℝ → E, ContDiff ℝ 1 x → HasCompactSupport x → AEStronglyMeasurable r →
      (∀ t, ‖r t‖ ≤ δ * ‖x t‖) →
      eLpNorm (fun t ↦ √(tailWeight v c a t) • x t) q volume +
          eLpNorm (deriv fun t ↦ √(tailWeight v c a t) • x t) q volume ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv x t - A (x t) - r t)) q volume)
    (hK₁ : 0 ≤ K₁)
    (hρ' : ∀ t, |deriv (fun t ↦ √(tailWeight v c a t)) t| ≤ K₁ * √(tailWeight v c a t))
    (hK : 0 ≤ K) (hε0 : 0 ≤ ε)
    (htail : ∀ t > b₀, ⟪e, v t⟫ ≠ 0 ∧ (B t : E →ₗ[ℝ] E).IsSymmetric ∧
      B t (v t) = -deriv v t ∧ ‖B t - B₀‖ ≤ δ ∧
      ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧
      ‖deriv v t‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧ t * √‖v t‖ ≤ K₅ ∧ √‖v t‖ ≤ ε)
    (hε : ENNReal.ofReal (K * (1 + K₁)) * ENNReal.ofReal C₁ * ENNReal.ofReal ε ≤ 2⁻¹)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξb : ∀ t ≤ b, ξ t = 0) :
    eLpNorm (fun t ↦ √(tailWeight v c a t) • ξ t) q volume ≤
      ((ENNReal.ofReal K₅ * ENNReal.ofReal (q.toReal / (q.toReal - 1)) +
          ENNReal.ofReal C₁ * ENNReal.ofReal ε) * 2 *
          (1 + ENNReal.ofReal (K * (1 + K₁)) * ENNReal.ofReal C₁) + ENNReal.ofReal C₁) *
        (eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv ξ t + B t (ξ t))) q volume +
          eLpNorm (fun t ↦ tailWeight v c a t • (ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t)))
            q volume) := by
  set ρ : ℝ → ℝ := fun t ↦ √(tailWeight v c a t)
  have hρd : ContDiff ℝ 1 ρ := (contDiff_tailWeight hv hne).sqrt fun s ↦
    (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s).ne'
  obtain ⟨α, x, hα, hx, h0, hα'0, hξx, hxX, hdxX, hsplit⟩ :=
    exists_amplitude_transverse (B := B) hbb hv hξ hξb fun t ht ↦ by
      obtain ⟨he, -, hBv, -⟩ := htail t ht
      exact ⟨he, hBv⟩
  have hW := eLpNorm_transverse_le hq.le hab hv hne hc hB hA hT hξ hξc hα hx hxX
    (fun t h ↦ (h0 t h).2) (fun t ht ↦ ⟨hξb t (ht.trans hbb.le),
      (eventuallyEq_zero_and_deriv_eq_zero hξb (ht.trans_lt hbb)).2, hα'0 t ht⟩) hsplit hε0
    fun t ht ↦ by
      obtain ⟨-, -, -, hδ, -, -, -, hε⟩ := htail t ht
      exact ⟨hδ, hε⟩
  have hII := eLpNorm_deriv_amplitude_le hq.le hab hv hne hc hB hξ hα hx hK₁ hρ' hK hα'0 hdxX
    hsplit fun t ht ↦ by
      obtain ⟨-, hsym, hBv, -, hP, hv', -, -⟩ := htail t ht
      exact ⟨hsym, hBv, hP, hv'⟩
  -- the longitudinal part `α v` costs `‖α'‖`, by Hardy's inequality, since `α (b) = 0`
  have hαc : HasCompactSupport α := hξc.mono fun t ht h ↦ ht (h0 t h).1
  have hAmp := eLpNorm_sqrt_tailWeight_smul_smul_le_deriv (c := c) hq hq' (hab.trans hbb.le) hb hv
    hne hα (fun t ht ↦ (h0 t (hξb t ht)).1) fun s hs ↦ by
      obtain ⟨-, -, -, -, -, -, hK₅, -⟩ := htail s (hbb.trans hs)
      exact hK₅
  -- `σ^{1/2} ξ` splits into `σ^{1/2} α v` and `σ^{1/2} x`
  have hS : eLpNorm (fun t ↦ ρ t • ξ t) q volume ≤
      eLpNorm (fun t ↦ ρ t • (α t • v t)) q volume + eLpNorm (fun t ↦ ρ t • x t) q volume := by
    refine (eLpNorm_le_mul_add_mul_of_ae_norm_le (A := 1) (B := 1) hq.le
      (hρd.continuous.smul hξ.continuous).aestronglyMeasurable
      (hρd.continuous.smul (hα.continuous.smul hv.continuous)).aestronglyMeasurable
      (hρd.continuous.smul hx.continuous).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)).trans_eq
      (by rw [ENNReal.coe_one, one_mul, one_mul]; rfl)
    simp only [Pi.smul_apply', NNReal.coe_one, one_mul]
    rw [hξx t, smul_add]
    exact norm_add_le _ _
  -- absorb the amplitude derivative
  exact le_mul_add_of_absorb
    ((hα.continuous_deriv le_rfl).memLp_of_hasCompactSupport hαc.deriv).eLpNorm_lt_top.ne
    (hS.trans (add_le_add_left hAmp _)) hW hII hε

/-- For a symmetric `T` with `T v = -v'`, the two correction terms `Π' w` and `Π (T w)` of the
derivative of the projection onto `ℝ ∙ v` are each bounded by `(‖v'‖ / ‖v‖) ‖w‖`. -/
private theorem norm_starProjectionSpanSingletonFDeriv_add_norm_starProjection_le {v v' : E}
    (w : E) {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (hTv : T v = -v') :
    ‖starProjectionSpanSingletonFDeriv v v' w‖ + ‖(ℝ ∙ v).starProjection (T w)‖ ≤
      2 * (‖v'‖ / ‖v‖) * ‖w‖ := by
  have h1 : ‖starProjectionSpanSingletonFDeriv v v' w‖ ≤ ‖v'‖ / ‖v‖ * ‖w‖ :=
    ((starProjectionSpanSingletonFDeriv v v').le_opNorm _).trans (by
      gcongr
      exact norm_starProjectionSpanSingletonFDeriv_apply_le _ _)
  have h2 : ‖(ℝ ∙ v).starProjection (T w)‖ ≤ ‖v'‖ / ‖v‖ * ‖w‖ := by
    refine (((ℝ ∙ v).starProjection ∘L T).le_opNorm w).trans (le_of_eq ?_)
    rw [hT.norm_starProjection_singleton_comp, hTv, norm_neg]
  linarith

/-- **The longitudinal derivative term of `W_u`.** Let `ξ` vanish on `(-∞, b]`, and on `(b₀, ∞)`,
`b₀ < b`, let `σ = ‖v‖⁻¹`, the velocity solve `v' + B v = 0` with `B` symmetric and
`‖v'‖ ≤ K ‖v‖^{3/2}`. Then, for the projections `Π_L` onto `ℝ ∙ v`,
`‖σ (Π_L ξ)'‖_{L^q} ≤ ‖σ Π_L (ξ' + B ξ)‖_{L^q} + 2 K ‖σ^{1/2} ξ‖_{L^q}`. -/
private theorem eLpNorm_tailWeight_smul_deriv_starProjection_le [CompleteSpace E]
    {v ξ : ℝ → E} {B : ℝ → E →L[ℝ] E} {c a b₀ b K : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hab : a + 1 ≤ b₀) (hbb : b₀ < b) (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0)
    (hB : Continuous B) (hξ : ContDiff ℝ 1 ξ) (hξb : ∀ t ≤ b, ξ t = 0) (hK : 0 ≤ K)
    (htail : ∀ t > b₀, (B t : E →ₗ[ℝ] E).IsSymmetric ∧ B t (v t) = -deriv v t ∧
      ‖deriv v t‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K) :
    eLpNorm (fun t ↦ tailWeight v c a t • deriv (fun t ↦ (ℝ ∙ v t).starProjection (ξ t)) t) q
        volume ≤
      eLpNorm (fun t ↦ tailWeight v c a t • (ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))) q
          volume +
        ENNReal.ofReal (2 * K) * eLpNorm (fun t ↦ √(tailWeight v c a t) • ξ t) q volume := by
  have hσ : Continuous (tailWeight v c a) := (contDiff_tailWeight hv hne).continuous
  refine (eLpNorm_le_mul_add_mul_of_ae_norm_le (A := 1) (B := (2 * K).toNNReal) hq
    (hσ.aestronglyMeasurable.smul (aestronglyMeasurable_deriv _ _))
    (hσ.aestronglyMeasurable.smul
      (hv.continuous.aestronglyMeasurable.starProjection_span_singleton (𝕜 := ℝ)
        ((hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous)).aestronglyMeasurable))
    (hσ.sqrt.smul hξ.continuous).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)).trans_eq
    (by rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity), Pi.smul_def', Pi.smul_def', Pi.add_def])
  simp only [Pi.smul_apply', Pi.add_apply]
  rw [NNReal.coe_one, one_mul, Real.coe_toNNReal _ (by positivity)]
  rcases lt_or_ge b₀ t with ht | ht
  · obtain ⟨hsym, hBv, hv'⟩ := htail t ht
    have hvt : v t ≠ 0 := hne t (by linarith)
    have hσt : tailWeight v c a t = ‖v t‖⁻¹ := tailWeight_of_add_one_le (hab.trans ht.le)
    have h1 := inv_sq_mul_le_of_mul_inv_mul_sqrt_le hv'
    have hd := ((hv.differentiable one_ne_zero t).hasDerivAt.starProjection_span_singleton_apply
      hvt (hξ.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [hd, show deriv ξ t = (deriv ξ t + B t (ξ t)) - B t (ξ t) by abel, map_sub, hσt]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg (v t))),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    -- both correction terms are bounded by `‖v‖⁻¹ ‖v'‖ ‖ξ‖`, and `‖v‖⁻² ‖v'‖ ≤ K σ^{1/2}`
    have hcorr := norm_starProjectionSpanSingletonFDeriv_add_norm_starProjection_le (ξ t) hsym hBv
    calc ‖v t‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (v t) (deriv v t) (ξ t) +
          ((ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t)) -
            (ℝ ∙ v t).starProjection (B t (ξ t)))‖
        ≤ ‖v t‖⁻¹ * (‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
            2 * (‖deriv v t‖ / ‖v t‖) * ‖ξ t‖) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          linarith [norm_sub_le ((ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t)))
            ((ℝ ∙ v t).starProjection (B t (ξ t)))]
      _ = ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
            2 * (‖v t‖⁻¹ ^ 2 * ‖deriv v t‖) * ‖ξ t‖ := by ring
      _ ≤ ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
            2 * (K * √‖v t‖⁻¹) * ‖ξ t‖ := by gcongr
      _ = _ := by rw [sub_add_cancel]; ring
  · rw [(eventuallyEq_zero_and_deriv_eq_zero (f := fun t ↦ (ℝ ∙ v t).starProjection (ξ t))
      (fun s hs ↦ by simp [hξb s hs]) (ht.trans_lt hbb)).2, smul_zero, norm_zero]
    positivity


/-- The pointwise fold bounds on a tail: for large `t`, `a + 1 ≤ t` (so the tail weight is
`‖v‖⁻¹`), `⟪e, v⟫ ≠ 0`, the linearized equation holds with `B` symmetric and `δ`-close to its
limit, the component of `v` orthogonal to `e` and `v'` are `O(‖v‖^{3/2})`, `t ‖v‖^{1/2}` is
bounded and `‖v‖^{1/2} ≤ ε`. -/
private theorem exists_tail_bounds {e : E} {v : ℝ → E} {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E}
    {a : ℝ} (hne : ∀ s ≥ a, v s ≠ 0)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hdecay : v =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hdir : (fun s ↦ (ℝ ∙ e)ᗮ.starProjection (v s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hBsymm : ∀ᶠ s in atTop, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ᶠ s in atTop, B s (v s) = -deriv v s) (hBlim : Tendsto B atTop (𝓝 B₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K K₅, 0 ≤ K ∧ ∀ ε > 0, ∃ b₀, a + 1 ≤ b₀ ∧ ∀ t > b₀, ⟪e, v t⟫ ≠ 0 ∧
      (B t : E →ₗ[ℝ] E).IsSymmetric ∧ B t (v t) = -deriv v t ∧ ‖B t - B₀‖ ≤ δ ∧
      ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧
      ‖deriv v t‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧ t * √‖v t‖ ≤ K₅ ∧ √‖v t‖ ≤ ε := by
  obtain ⟨K₂, hP⟩ := (isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one hfold hdir).bound
  obtain ⟨K₃, hv'⟩ := (isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one hfold hfold').bound
  obtain ⟨C₅, hC₅, hdec⟩ := hdecay.exists_nonneg
  set K := max (max K₂ K₃) 0
  have hv0 : Tendsto (fun s ↦ ‖v s‖) atTop (𝓝 0) := by
    simpa using (hdecay.trans_tendsto
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))).norm
  have hsqrt : Tendsto (fun s ↦ √‖v s‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.tendsto 0 |>.comp hv0
  have hsqrt0 : Tendsto (fun s ↦ K * √‖v s‖) atTop (𝓝 0) := by
    simpa using hsqrt.const_mul K
  refine ⟨K, √C₅, le_max_right _ _, fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ t in atTop, a + 1 ≤ t ∧ (⟪e, v t⟫ ≠ 0 ∧
      (B t : E →ₗ[ℝ] E).IsSymmetric ∧ B t (v t) = -deriv v t ∧ ‖B t - B₀‖ ≤ δ ∧
      ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧
      ‖deriv v t‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K ∧ t * √‖v t‖ ≤ √C₅ ∧ √‖v t‖ ≤ ε) := by
    filter_upwards [eventually_ge_atTop (a + 1), eventually_gt_atTop 0, hP, hv', hdec.bound,
      hBsymm, hBv, (tendsto_iff_norm_sub_tendsto_zero.1 hBlim).eventually (Iic_mem_nhds hδ),
      hsqrt.eventually (Iic_mem_nhds hε),
      hsqrt0.eventually (Iio_mem_nhds one_pos)] with t hat ht hPt hv't hdt hsym hBvt hBt hKt hKs
    have hn : 0 < ‖v t‖ := norm_pos_iff.2 (hne t (by linarith))
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)] at hPt hv't
    have hPt' : ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖v t‖⁻¹ * √‖v t‖⁻¹ ≤ K :=
      hPt.trans ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨hat, fun h ↦ ?_, hsym, hBvt, hBt, hPt',
      hv't.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_, hKt⟩
    · -- if `v ⊥ e` then `‖v‖^{-1/2} ≤ K`, against `K ‖v‖^{1/2} < 1`
      rw [Submodule.starProjection_eq_self_iff.2
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h), mul_inv_cancel₀ hn.ne',
        one_mul] at hPt'
      have h1 : √‖v t‖⁻¹ * √‖v t‖ = 1 := by
        rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ hn.ne', Real.sqrt_one]
      have : K * √‖v t‖ < 1 := hKs
      nlinarith [Real.sqrt_nonneg ‖v t‖]
    · rw [Real.norm_of_nonneg (by positivity)] at hdt
      calc t * √‖v t‖ ≤ t * √(C₅ * (t ^ 2)⁻¹) := by gcongr
        _ = √C₅ := by
          rw [Real.sqrt_mul hC₅, Real.sqrt_inv, Real.sqrt_sq ht.le]
          field_simp
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hev
  exact ⟨b₀, (hb₀ b₀ le_rfl).1, fun t ht ↦ (hb₀ t ht.le).2⟩

/-- **The tail estimate at a degenerate end.** Let `u` be a trajectory with a degenerate end at
`+∞` in a Hilbert space `E`, with velocity `v = u_s`, tail weight `σ = TauCeti.tailWeight v c a`
and longitudinal projections `Π_L(s)` onto `ℝ ∙ v s`. Assume the fold estimates
`‖v‖ ≍ s⁻²`, `v' = O(s⁻³)`, and that `v` approaches the line of a vector `e`: its component
orthogonal to `e` is `O(s⁻³)`. Let the linearization `B(s)` be continuous and, for large `s`,
symmetric and solved by the velocity, `v' + B v = 0`, and let `B(s) → B₀`. Let `A` be an operator
on `E` equal to `-B₀` on the orthogonal complement of `e` such that `exp (t A)` has an exponential
dichotomy with constant `K`, rate `α > 0` and a projection `P` commuting with `A` (for a symmetric
`B₀` with kernel `ℝ ∙ e` and a spectral gap, `-B₀` minus the projection onto `ℝ ∙ e`).

Then for some `b` and `C`, every compactly supported `C¹` section `ξ` vanishing on `(-∞, b]`
satisfies

`‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (Π_L ξ)'‖_{L^q}
  ≤ C (‖σ^{1/2} (ξ' + B ξ)‖_{L^q} + ‖σ Π_L (ξ' + B ξ)‖_{L^q})`

for `1 < q < ∞`: on the tail the `W_u` norm of `ξ` is controlled by the `L_u` norm of its image
under the linearized operator. -/
theorem exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_add_eLpNorm_deriv_proj_le
    [CompleteSpace E] {e : E} {v : ℝ → E} {c a : ℝ} {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E}
    {A P : E →L[ℝ] E} {K α : ℝ≥0} {q : ℝ≥0∞} (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0)
    (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hdecay : v =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hdir : (fun s ↦ (ℝ ∙ e)ᗮ.starProjection (v s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hB : Continuous B) (hBsymm : ∀ᶠ s in atTop, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ᶠ s in atTop, B s (v s) = -deriv v s) (hBlim : Tendsto B atTop (𝓝 B₀))
    (hA : ∀ y ∈ (ℝ ∙ e)ᗮ, A y = -B₀ y)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A) (P x)‖ ≤ K * Real.exp (-α * t) * ‖x‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A) (x - P x)‖ ≤ K * Real.exp (α * t) * ‖x‖)
    (hα : 0 < α) (hAP : Commute A P) (hq : 1 < q) (hq' : q ≠ ∞) :
    ∃ b C : ℝ, ∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ s ≤ b, ξ s = 0) →
      eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • ξ s) q volume +
          eLpNorm (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s)
            q volume ≤
        ENNReal.ofReal C *
          (eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume +
            eLpNorm (fun s ↦ tailWeight v c a s • (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s)))
              q volume) := by
  obtain ⟨C₁, δ, hδ, hT⟩ :=
    exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy
      hv hne hc hfold hfold' hs hu hα hAP hq.le
  obtain ⟨K₁, hK₁⟩ := exists_forall_abs_deriv_sqrt_tailWeight_le hv hne hc hfold hfold'
  have hρ' (t : ℝ) : |deriv (fun t ↦ √(tailWeight v c a t)) t| ≤
      max K₁ 0 * √(tailWeight v c a t) :=
    (hK₁ t).trans (by gcongr; exact le_max_left _ _)
  obtain ⟨K', K₅, hK', htail⟩ := exists_tail_bounds hne hfold hdecay hfold' hdir hBsymm hBv hBlim hδ
  -- the smallness `ε` of the transverse source that the absorption needs
  set ε : ℝ := (2 * (K' * (1 + max K₁ 0) * max C₁ 0 + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hεX := ofReal_mul_ofReal_mul_ofReal_inv_le (C := C₁)
    (by positivity : 0 ≤ K' * (1 + max K₁ 0))
  obtain ⟨b₀, hab, hb₀⟩ := htail ε hε
  set b := max b₀ 0 + 1
  have hbb : b₀ < b := by linarith [le_max_left b₀ 0]
  have hb : 0 < b := by linarith [le_max_right b₀ 0]
  set M := ‖B₀‖ + δ
  set D := (ENNReal.ofReal K₅ * ENNReal.ofReal (q.toReal / (q.toReal - 1)) +
    ENNReal.ofReal C₁ * ENNReal.ofReal ε) * 2 *
      (1 + ENNReal.ofReal (K' * (1 + max K₁ 0)) * ENNReal.ofReal C₁) + ENNReal.ofReal C₁
  refine ⟨b, ((1 + ENNReal.ofReal (max K₁ 0 + M) + ENNReal.ofReal (2 * K')) * D + 1).toReal,
    fun ξ hξ hξc hξb ↦ ?_⟩
  rw [ENNReal.ofReal_toReal (by finiteness)]
  have hS := eLpNorm_sqrt_tailWeight_smul_le_of_transverse hq hq' hab hbb hb hv hne hc hB hA hT
    (le_max_right K₁ 0) hρ' hK' hε.le hb₀ hεX hξ hξc hξb
  -- the product rule for `(σ^{1/2} ξ)'`, with `ξ' + B ξ = ξ' - 0 ξ - (-B ξ)` and `‖B‖ ≤ M`
  have hM : 0 ≤ M := by positivity
  have hD := eLpNorm_deriv_smul_le (A := 0) (K' := (max K₁ 0).toNNReal) (δ := M.toNNReal)
    (r := fun t ↦ -B t (ξ t))
    ((contDiff_tailWeight hv hne).sqrt (fun s ↦ (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s).ne')
      |>.differentiable one_ne_zero) (fun _ ↦ Real.sqrt_nonneg _)
    (by simpa only [Real.coe_toNNReal _ (le_max_right K₁ 0)] using hρ')
    (hξ.differentiable one_ne_zero) (hB.clm_apply hξ.continuous).neg.aestronglyMeasurable
    (fun t ↦ by
      rw [norm_neg, Real.coe_toNNReal _ hM]
      rcases lt_or_ge b₀ t with ht | ht
      · obtain ⟨-, -, -, hδt, -, -, -, -⟩ := hb₀ t ht
        exact (B t).le_of_opNorm_le (by linarith [norm_le_norm_add_norm_sub' (B t) B₀]) _
      · simp [hξb t (ht.trans hbb.le)]) hq.le
  simp only [zero_apply, sub_zero, sub_neg_eq_add, norm_zero, add_zero,
    Real.coe_toNNReal _ (le_max_right K₁ 0), Real.coe_toNNReal _ hM] at hD
  have hL := eLpNorm_tailWeight_smul_deriv_starProjection_le (c := c) hq.le hab hbb hv hne hB hξ hξb
    hK' fun t ht ↦ by
      obtain ⟨-, hsym, hBv, -, -, hv', -, -⟩ := hb₀ t ht
      exact ⟨hsym, hBv, hv'⟩
  exact add_add_le_mul_add_mul hS hD hL

end TauCeti
