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
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Inequalities.Hardy.Integral
import TauCeti.Analysis.InnerProductSpace.Projection.Deriv
import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Amplitude
import TauCeti.Analysis.ODE.CenterEquation.Longitudinal.Projection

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
(`TauCeti.exists_forall_eLpNorm_tailWeight_le_of_dichotomy`). This is the estimate at the
degenerate end in the semi-Fredholm property of `W_u → L_u`.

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

* `TauCeti.exists_forall_eLpNorm_tailWeight_le_of_dichotomy`: the `W_u` norm of a section far out
  on a degenerate end is bounded by the `L_u` norm of its image under the linearized operator.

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

/-- A pointwise bound `‖f‖ ≤ ‖g‖ + c ‖h‖` gives the same bound on `Lᵖ` norms. -/
private theorem eLpNorm_le_add_mul {F G H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup H] {μ : Measure ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    {f : ℝ → F} {g : ℝ → G} {h : ℝ → H} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (hfgh : ∀ t, ‖f t‖ ≤ ‖g t‖ + c * ‖h t‖) :
    eLpNorm f p μ ≤ eLpNorm g p μ + ENNReal.ofReal c * eLpNorm h p μ := by
  calc eLpNorm f p μ ≤ eLpNorm (fun t ↦ ‖g t‖ + c • ‖h t‖) p μ := eLpNorm_mono_real hf hfgh
    _ ≤ eLpNorm (fun t ↦ ‖g t‖) p μ + eLpNorm (c • fun t ↦ ‖h t‖) p μ := eLpNorm_add_le hp
    _ = _ := by rw [eLpNorm_norm g hg, eLpNorm_const_smul, Real.eNorm_of_nonneg hc,
      eLpNorm_norm h hh]

/-- A pointwise bound `‖f‖ ≤ ‖g‖ + c (‖h₁‖ + ‖h₂‖)` gives the same bound on `Lᵖ` norms. -/
private theorem eLpNorm_le_add_mul_add {F G H₁ H₂ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] {μ : Measure ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) {f : ℝ → F} {g : ℝ → G} {h₁ : ℝ → H₁}
    {h₂ : ℝ → H₂} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh₁ : AEStronglyMeasurable h₁ μ) (hh₂ : AEStronglyMeasurable h₂ μ)
    (h : ∀ t, ‖f t‖ ≤ ‖g t‖ + c * (‖h₁ t‖ + ‖h₂ t‖)) :
    eLpNorm f p μ ≤ eLpNorm g p μ + ENNReal.ofReal c * (eLpNorm h₁ p μ + eLpNorm h₂ p μ) := by
  refine (eLpNorm_le_add_mul (h := fun t ↦ ‖h₁ t‖ + ‖h₂ t‖) hp hc hf hg
    (hh₁.norm.add hh₂.norm) fun t ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact h t
  · gcongr
    rw [← eLpNorm_norm h₁ hh₁, ← eLpNorm_norm h₂ hh₂]
    exact eLpNorm_add_le hp

/-- Absorption: if `A ≤ N + k W`, `W ≤ c (M + m A)` with `k c m ≤ 1/2` and `A` is finite, then
`A ≤ 2 (N + k c M)`. -/
private theorem le_two_mul_of_le_add_mul {A N M W k c m : ℝ≥0∞} (hA : A ≠ ∞)
    (h₁ : A ≤ N + k * W) (h₂ : W ≤ c * (M + m * A)) (h : k * c * m ≤ 2⁻¹) :
    A ≤ 2 * (N + k * c * M) := by
  have key : A ≤ (N + k * c * M) + A / 2 :=
    calc A ≤ N + k * (c * (M + m * A)) := h₁.trans (by gcongr)
      _ = (N + k * c * M) + (k * c * m) * A := by ring
      _ ≤ (N + k * c * M) + 2⁻¹ * A := by gcongr
      _ = (N + k * c * M) + A / 2 := by rw [ENNReal.div_eq_inv_mul]
  have h2 : A / 2 ≤ N + k * c * M := by
    refine ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hA two_ne_zero) ?_
    rwa [ENNReal.add_halves]
  calc A = 2 * (A / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (N + k * c * M) := by gcongr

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
    simp only [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
      abs_pow, abs_norm, Real.norm_eq_abs]
    field_simp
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
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (ht.trans_lt hbb)] with s hs
      simp [hξb s hs.le]
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
    rcases lt_or_ge b₀ t with ht | ht
    · rw [div_mul_cancel₀ _ (he t ht), sub_self]
    · simp [hξb t (ht.trans hbb.le)]

/-- The projection of a measurable section onto the lines spanned by a continuous curve is
measurable. -/
private theorem aestronglyMeasurable_starProjection_span_singleton {μ : Measure ℝ} {v w : ℝ → E}
    (hv : Continuous v) (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun t ↦ (ℝ ∙ v t).starProjection (w t)) μ := by
  simp_rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id]
  exact (((hv.aestronglyMeasurable (μ := μ)).inner hw).aemeasurable.div
    (hv.norm.pow 2).aemeasurable).aestronglyMeasurable.smul hv.aestronglyMeasurable

omit [InnerProductSpace ℝ E] in
/-- On the tail, where `σ = ‖v‖⁻¹`, a bound `σ^{3/2} ‖y‖ ≤ K` gives `σ² ‖y‖ ≤ K σ^{1/2}`. -/
private theorem inv_sq_mul_le_of_mul_inv_mul_sqrt_le {F : Type*} [NormedAddCommGroup F] {w : E}
    {y : F} {K : ℝ} (hy : ‖y‖ * ‖w‖⁻¹ * √‖w‖⁻¹ ≤ K) : ‖w‖⁻¹ ^ 2 * ‖y‖ ≤ K * √‖w‖⁻¹ :=
  calc ‖w‖⁻¹ ^ 2 * ‖y‖ = ‖y‖ * ‖w‖⁻¹ * √‖w‖⁻¹ * √‖w‖⁻¹ := by
        rw [mul_assoc _ (√_), Real.mul_self_sqrt (by positivity)]
        ring
    _ ≤ K * √‖w‖⁻¹ := by gcongr

/-! ### The weighted estimate on a tail -/

/-- If `|ρ'| ≤ K₁ ρ` and `ρ ≥ 0` at `t`, then `ρ ‖x'‖ ≤ ‖(ρ x)'‖ + K₁ ρ ‖x‖` there. -/
private theorem mul_norm_deriv_le {ρ : ℝ → ℝ} {x : ℝ → E} {t K₁ : ℝ}
    (hρ : DifferentiableAt ℝ ρ t) (hx : DifferentiableAt ℝ x t) (hρ0 : 0 ≤ ρ t)
    (hρ' : |deriv ρ t| ≤ K₁ * ρ t) :
    ρ t * ‖deriv x t‖ ≤ ‖deriv (fun t ↦ ρ t • x t) t‖ + K₁ * (ρ t * ‖x t‖) := by
  calc ρ t * ‖deriv x t‖ = ‖ρ t • deriv x t‖ := by rw [norm_smul, Real.norm_of_nonneg hρ0]
    _ ≤ ‖deriv (fun t ↦ ρ t • x t) t‖ + ‖deriv ρ t • x t‖ := by
        have hd : HasDerivAt (fun t ↦ ρ t • x t) (ρ t • deriv x t + deriv ρ t • x t) t :=
          hρ.hasDerivAt.smul hx.hasDerivAt
        rw [hd.deriv]
        exact norm_le_add_norm_add _ _
    _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
        gcongr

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
  have hAle := le_two_mul_of_le_add_mul hD hII hW h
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
  -- the section and its amplitude vanish near every point of `(-∞, b₀]`
  have hloc : ∀ t ≤ b₀, ∀ᶠ s in 𝓝 t, ξ s = 0 ∧ α s = 0 := fun t ht ↦ by
    filter_upwards [Iio_mem_nhds (ht.trans_lt hbb)] with s hs
    exact ⟨hξb s hs.le, hα0 s (hξb s hs.le)⟩
  have hξ0 : ∀ t ≤ b₀, ξ t = 0 ∧ deriv ξ t = 0 ∧ α t = 0 ∧ deriv α t = 0 := fun t ht ↦
    ⟨(hloc t ht).self_of_nhds.1,
      by rw [(show ξ =ᶠ[𝓝 t] fun _ ↦ 0 from (hloc t ht).mono fun _ h ↦ h.1).deriv_eq, deriv_const],
      (hloc t ht).self_of_nhds.2,
      by rw [(show α =ᶠ[𝓝 t] fun _ ↦ 0 from (hloc t ht).mono fun _ h ↦ h.2).deriv_eq, deriv_const]⟩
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
  refine eLpNorm_le_add_mul hq hε
    (hρd.continuous.smul (hηc.sub (hα'c.smul hv.continuous))).aestronglyMeasurable
    (hρd.continuous.smul hηc).aestronglyMeasurable hα'c.aestronglyMeasurable fun t ↦ ?_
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
  refine eLpNorm_le_add_mul_add hq (by positivity)
    (hα.continuous_deriv le_rfl).aestronglyMeasurable
    ((contDiff_tailWeight hv hne).continuous.aestronglyMeasurable.smul
      (aestronglyMeasurable_starProjection_span_singleton hv.continuous
        ((hξ.continuous_deriv le_rfl).add (hB.clm_apply hξ.continuous)).aestronglyMeasurable))
    (hρd.continuous.smul hx.continuous).aestronglyMeasurable
    (aestronglyMeasurable_deriv _ _) fun t ↦ ?_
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
    have hρx' := mul_norm_deriv_le (hρd.differentiable one_ne_zero t)
      (hx.differentiable one_ne_zero t) (Real.sqrt_nonneg _) (hρ' t)
    rw [norm_smul (σ t), Real.norm_of_nonneg (hσpos t).le, norm_smul (ρ t),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, hσt]
    have hρ0 : 0 ≤ ρ t := Real.sqrt_nonneg _
    calc |deriv α t| ≤ ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
          (‖v t‖⁻¹ ^ 2 * ‖(ℝ ∙ e)ᗮ.starProjection (v t)‖ * ‖deriv x t‖ +
            ‖v t‖⁻¹ ^ 2 * ‖deriv v t‖ * ‖x t‖) := hlong.trans (le_of_eq (by ring))
      _ ≤ ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
          (K * ρ t * ‖deriv x t‖ + K * ρ t * ‖x t‖) := by gcongr
      _ ≤ ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
          (K * (‖deriv (fun t ↦ ρ t • x t) t‖ + K₁ * (ρ t * ‖x t‖)) + K * (ρ t * ‖x t‖)) := by
          rw [mul_assoc K (ρ t) (‖deriv x t‖), mul_assoc K (ρ t) (‖x t‖)]
          gcongr
      _ ≤ ‖v t‖⁻¹ * ‖(ℝ ∙ v t).starProjection (deriv ξ t + B t (ξ t))‖ +
          K * (1 + K₁) * (ρ t * ‖x t‖ + ‖deriv (fun t ↦ ρ t • x t) t‖) := by
          have hdn := norm_nonneg (deriv (fun t ↦ ρ t • x t) t)
          have hxn : 0 ≤ ρ t * ‖x t‖ := mul_nonneg hρ0 (norm_nonneg _)
          nlinarith [mul_nonneg hK hK₁, mul_nonneg (mul_nonneg hK hK₁) hdn, hxn]
      _ = _ := by rw [hρt]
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
    exists_amplitude_transverse (B := B) hbb hv hξ hξb fun t ht ↦
      ⟨(htail t ht).1, (htail t ht).2.2.1⟩
  have hξ0 : ∀ t ≤ b₀, ξ t = 0 := fun t ht ↦ hξb t (ht.trans hbb.le)
  have hW := eLpNorm_transverse_le hq.le hab hv hne hc hB hA hT hξ hξc hα hx hxX
    (fun t h ↦ (h0 t h).2) (fun t ht ↦ ⟨hξ0 t ht, by
      rw [(show ξ =ᶠ[𝓝 t] fun _ ↦ 0 from eventually_of_mem (Iio_mem_nhds (ht.trans_lt hbb))
        fun s hs ↦ hξb s (le_of_lt hs)).deriv_eq, deriv_const], hα'0 t ht⟩) hsplit hε0
    fun t ht ↦ ⟨(htail t ht).2.2.2.1, (htail t ht).2.2.2.2.2.2.2⟩
  have hII := eLpNorm_deriv_amplitude_le hq.le hab hv hne hc hB hξ hα hx hK₁ hρ' hK hα'0 hdxX
    hsplit
    fun t ht ↦ ⟨(htail t ht).2.1, (htail t ht).2.2.1, (htail t ht).2.2.2.2.1,
      (htail t ht).2.2.2.2.2.1⟩
  -- the longitudinal part `α v` costs `‖α'‖`, by Hardy's inequality, since `α (b) = 0`
  have hαc : HasCompactSupport α := hξc.mono fun t ht h ↦ ht (h0 t h).1
  have hAmp := eLpNorm_sqrt_tailWeight_smul_smul_le_deriv (c := c) hq hq' (hab.trans hbb.le) hb hv
    hne hα (fun t ht ↦ (h0 t (hξb t ht)).1) fun s hs ↦ (htail s (hbb.trans hs)).2.2.2.2.2.2.1
  -- `σ^{1/2} ξ` splits into `σ^{1/2} α v` and `σ^{1/2} x`
  have hS : eLpNorm (fun t ↦ ρ t • ξ t) q volume ≤
      eLpNorm (fun t ↦ ρ t • (α t • v t)) q volume +
        ENNReal.ofReal 1 * eLpNorm (fun t ↦ ρ t • x t) q volume := by
    refine eLpNorm_le_add_mul hq.le zero_le_one
      (hρd.continuous.smul hξ.continuous).aestronglyMeasurable
      (hρd.continuous.smul (hα.continuous.smul hv.continuous)).aestronglyMeasurable
      (hρd.continuous.smul hx.continuous).aestronglyMeasurable fun t ↦ ?_
    rw [hξx t, smul_add, one_mul]
    exact norm_add_le _ _
  rw [ENNReal.ofReal_one, one_mul] at hS
  -- absorb the amplitude derivative
  exact le_mul_add_of_absorb
    ((hα.continuous_deriv le_rfl).memLp_of_hasCompactSupport hαc.deriv).eLpNorm_lt_top.ne
    (hS.trans (add_le_add_left hAmp _)) hW hII hε

/-- **The derivative term of `W_u`.** If `|(σ^{1/2})'| ≤ K₁ σ^{1/2}` and `‖B ξ‖ ≤ M ‖ξ‖`, then
`‖(σ^{1/2} ξ)'‖_{L^q} ≤ ‖σ^{1/2} (ξ' + B ξ)‖_{L^q} + (K₁ + M) ‖σ^{1/2} ξ‖_{L^q}`. -/
private theorem eLpNorm_deriv_sqrt_tailWeight_smul_le [CompleteSpace E] {v ξ : ℝ → E}
    {B : ℝ → E →L[ℝ] E} {c a K₁ M : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hv : ContDiff ℝ 1 v)
    (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c) (hB : Continuous B) (hξ : ContDiff ℝ 1 ξ)
    (hK₁ : 0 ≤ K₁) (hM : 0 ≤ M)
    (hρ' : ∀ t, |deriv (fun t ↦ √(tailWeight v c a t)) t| ≤ K₁ * √(tailWeight v c a t))
    (hBξ : ∀ t, ‖B t (ξ t)‖ ≤ M * ‖ξ t‖) :
    eLpNorm (deriv fun t ↦ √(tailWeight v c a t) • ξ t) q volume ≤
      eLpNorm (fun t ↦ √(tailWeight v c a t) • (deriv ξ t + B t (ξ t))) q volume +
        ENNReal.ofReal (K₁ + M) * eLpNorm (fun t ↦ √(tailWeight v c a t) • ξ t) q volume := by
  have hρd : ContDiff ℝ 1 fun t ↦ √(tailWeight v c a t) :=
    (contDiff_tailWeight hv hne).sqrt fun s ↦
      (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s).ne'
  refine eLpNorm_le_add_mul hq (by positivity) (aestronglyMeasurable_deriv _ _)
    (hρd.continuous.smul ((hξ.continuous_deriv le_rfl).add
      (hB.clm_apply hξ.continuous))).aestronglyMeasurable
    (hρd.continuous.smul hξ.continuous).aestronglyMeasurable fun t ↦ ?_
  have hρ0 : 0 ≤ √(tailWeight v c a t) := Real.sqrt_nonneg _
  have hd : HasDerivAt (fun t ↦ √(tailWeight v c a t) • ξ t)
      (√(tailWeight v c a t) • deriv ξ t + deriv (fun t ↦ √(tailWeight v c a t)) t • ξ t) t :=
    (hρd.differentiable one_ne_zero t).hasDerivAt.smul (hξ.differentiable one_ne_zero t).hasDerivAt
  rw [hd.deriv,
    show deriv ξ t = (deriv ξ t + B t (ξ t)) - B t (ξ t) by abel, smul_sub, norm_smul (√_) (ξ t),
    Real.norm_of_nonneg hρ0]
  calc ‖√(tailWeight v c a t) • (deriv ξ t + B t (ξ t)) - √(tailWeight v c a t) • B t (ξ t) +
        deriv (fun t ↦ √(tailWeight v c a t)) t • ξ t‖
      ≤ ‖√(tailWeight v c a t) • (deriv ξ t + B t (ξ t))‖ +
          √(tailWeight v c a t) * ‖B t (ξ t)‖ +
          |deriv (fun t ↦ √(tailWeight v c a t)) t| * ‖ξ t‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_))
          (le_of_eq ?_))
        · rw [norm_smul (√_) (B t (ξ t)), Real.norm_of_nonneg hρ0]
        · rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖√(tailWeight v c a t) • (deriv ξ t + B t (ξ t))‖ +
          √(tailWeight v c a t) * (M * ‖ξ t‖) + K₁ * √(tailWeight v c a t) * ‖ξ t‖ := by
        gcongr
        · exact hBξ t
        · exact hρ' t
    _ = _ := by rw [sub_add_cancel]; ring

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
  refine eLpNorm_le_add_mul hq (by positivity)
    (hσ.aestronglyMeasurable.smul (aestronglyMeasurable_deriv _ _))
    (hσ.aestronglyMeasurable.smul (aestronglyMeasurable_starProjection_span_singleton
      hv.continuous ((hξ.continuous_deriv le_rfl).add
        (hB.clm_apply hξ.continuous)).aestronglyMeasurable))
    (hσ.sqrt.smul hξ.continuous).aestronglyMeasurable fun t ↦ ?_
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
  · have hloc : (fun t ↦ (ℝ ∙ v t).starProjection (ξ t)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (ht.trans_lt hbb)] with s hs
      simp [hξb s hs.le]
    rw [hloc.deriv_eq, deriv_const, smul_zero, norm_zero]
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
theorem exists_forall_eLpNorm_tailWeight_le_of_dichotomy [CompleteSpace E] {e : E} {v : ℝ → E}
    {c a : ℝ} {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} {A P : E →L[ℝ] E}
    {K α : ℝ≥0} {q : ℝ≥0∞} (hv : ContDiff ℝ 1 v) (hne : ∀ s ≥ a, v s ≠ 0) (hc : 0 < c)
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
  have hD := eLpNorm_deriv_sqrt_tailWeight_smul_le (M := M) hq.le hv hne hc hB hξ
    (le_max_right K₁ 0) (by positivity) hρ' fun t ↦ by
      rcases lt_or_ge b₀ t with ht | ht
      · refine (B t).le_of_opNorm_le ?_ _
        linarith [norm_le_norm_add_norm_sub' (B t) B₀, (hb₀ t ht).2.2.2.1]
      · simp [hξb t (ht.trans hbb.le)]
  have hL := eLpNorm_tailWeight_smul_deriv_starProjection_le (c := c) hq.le hab hbb hv hne hB hξ hξb
    hK' fun t ht ↦ ⟨(hb₀ t ht).2.1, (hb₀ t ht).2.2.1, (hb₀ t ht).2.2.2.2.2.1⟩
  generalize eLpNorm (fun s ↦ √(tailWeight v c a s) • ξ s) q volume = S at hS hD hL
  generalize eLpNorm (fun s ↦ √(tailWeight v c a s) • (deriv ξ s + B s (ξ s))) q volume = N₁
    at hS hD ⊢
  generalize eLpNorm (fun s ↦ tailWeight v c a s • (ℝ ∙ v s).starProjection
    (deriv ξ s + B s (ξ s))) q volume = N₂ at hS hL ⊢
  generalize ENNReal.ofReal (max K₁ 0 + M) = k₂ at hD ⊢
  generalize ENNReal.ofReal (2 * K') = k₃ at hL ⊢
  calc _ ≤ S + (N₁ + k₂ * S) + (N₂ + k₃ * S) := add_le_add (add_le_add le_rfl hD) hL
    _ = (1 + k₂ + k₃) * S + (N₁ + N₂) := by ring
    _ ≤ (1 + k₂ + k₃) * (D * (N₁ + N₂)) + (N₁ + N₂) := by gcongr
    _ = _ := by ring

end TauCeti
