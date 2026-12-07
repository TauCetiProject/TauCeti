/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Tail weights

A *tail weight* with gradient bound `L` (`TauCeti.IsTailWeight`) is a smooth function
`ψ : E → [0, 1]` whose derivative has operator norm at most `L`. Weighted integrals `∫ ψ ‖g‖²`
measure the part of a field far from the origin, and localized energy estimates on the whole space
control them.

This file provides multiplication by `ψ` as a bounded symmetric operator on `L²`
(`TauCeti.IsTailWeight.smulL`, the multiplication operator `MeasureTheory.Lp.multiplicationOperator`
of the `L^∞` class of `ψ`), the weighted energy `⟪g, ψ g⟫ = ∫ ψ ‖g‖²` and its Cauchy–Schwarz
inequality, `L^∞` bounds for `ψ` and its gradient, tail weights at every scale `R`, vanishing on
`B(0, R)` and equal to `1` outside `closedBall 0 (2R)`, with gradient bound a multiple of `1 / R`
(`TauCeti.exists_forall_isTailWeight`), and the
vanishing of weighted tails of a fixed integrable function
(`TauCeti.tendsto_integral_mul_of_isTailWeight`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A **tail weight** with gradient bound `L`: a smooth function `ψ : E → [0, 1]` whose derivative
has operator norm at most `L` everywhere. Localized energy estimates measure the part of a field
far from the origin through `∫ ψ ‖v‖²`. The predicate itself does not require `ψ` to vanish near
the origin (`ψ ≡ 1` is a tail weight); the tail weights of `TauCeti.exists_forall_isTailWeight`
vanish on a large ball and equal `1` far out. -/
structure IsTailWeight (ψ : E → ℝ) (L : ℝ) : Prop where
  /-- A tail weight is smooth. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- A tail weight is nonnegative. -/
  nonneg (x : E) : 0 ≤ ψ x
  /-- A tail weight is at most `1`. -/
  le_one (x : E) : ψ x ≤ 1
  /-- The derivative of a tail weight is bounded by `L`. -/
  norm_fderiv_le (x : E) : ‖fderiv ℝ ψ x‖ ≤ L

namespace IsTailWeight

variable {ψ : E → ℝ} {L : ℝ} (hψ : IsTailWeight ψ L) (μ : Measure E)
include hψ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient bound of a tail weight is nonnegative. -/
theorem bound_nonneg : 0 ≤ L :=
  (norm_nonneg _).trans (hψ.norm_fderiv_le 0)

/-- A tail weight is essentially bounded. -/
theorem memLp_top : MemLp ψ ∞ μ :=
  memLp_top_of_bound hψ.contDiff.continuous.aestronglyMeasurable 1
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ.nonneg x)]; exact hψ.le_one x)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by a tail weight `ψ`, as a bounded operator on `L²(μ; F)`: the multiplication
operator of the `L^∞` class of `ψ`. -/
def smulL : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  Lp.multiplicationOperator ((hψ.memLp_top μ).toLp ψ)

variable {F}

/-- `TauCeti.IsTailWeight.smulL` multiplies pointwise by `ψ`. -/
theorem coeFn_smulL (g : Lp F 2 μ) : hψ.smulL μ F g =ᵐ[μ] fun x ↦ ψ x • g x := by
  filter_upwards [Lp.multiplicationOperator_ae ((hψ.memLp_top μ).toLp ψ) g,
    (hψ.memLp_top μ).coeFn_toLp] with x h₁ h₂
  rw [smulL, h₁, h₂]

section Inner

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Multiplication by a tail weight is symmetric on `L²`. -/
theorem inner_smulL_left (f g : Lp G 2 μ) :
    ⟪hψ.smulL μ G f, g⟫_ℝ = ⟪f, hψ.smulL μ G g⟫_ℝ := by
  rw [smulL, Lp.inner_multiplicationOperator_left, star_trivial]

/-- The weighted energy `⟪f, ψ f⟫` is `∫ ψ ‖f‖²`. -/
theorem inner_smulL_self (f : Lp G 2 μ) :
    ⟪f, hψ.smulL μ G f⟫_ℝ = ∫ x, ψ x * ‖f x‖ ^ 2 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_smulL μ f] with x h
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The weighted energy is nonnegative. -/
theorem inner_smulL_self_nonneg (f : Lp G 2 μ) : 0 ≤ ⟪f, hψ.smulL μ G f⟫_ℝ := by
  rw [hψ.inner_smulL_self]
  exact integral_nonneg fun x ↦ mul_nonneg (hψ.nonneg x) (sq_nonneg _)

/-- The weighted energy is at most the squared norm. -/
theorem inner_smulL_self_le (f : Lp G 2 μ) : ⟪f, hψ.smulL μ G f⟫_ℝ ≤ ‖f‖ ^ 2 := by
  rw [hψ.inner_smulL_self, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hψ.nonneg x) (sq_nonneg _))
    ((Lp.memLp f).integrable_norm_pow two_ne_zero) (.of_forall fun x ↦ ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (hψ.le_one x)

/-- **The Cauchy–Schwarz inequality for the weighted pairing:**
`⟪f, ψ g⟫ ≤ √⟪f, ψ f⟫ √⟪g, ψ g⟫`. -/
theorem inner_smulL_le (f g : Lp G 2 μ) :
    ⟪f, hψ.smulL μ G g⟫_ℝ ≤
      √⟪f, hψ.smulL μ G f⟫_ℝ * √⟪g, hψ.smulL μ G g⟫_ℝ := by
  set W := hψ.smulL μ G
  have hc : ⟪g, W f⟫_ℝ = ⟪f, W g⟫_ℝ := by rw [← hψ.inner_smulL_left, real_inner_comm]
  -- The Cauchy–Schwarz inequality for the nonnegative form `(f, g) ↦ ⟪f, W g⟫`.
  have hsq := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
    ((innerₛₗ ℝ).compl₂ W.toLinearMap) (hψ.inner_smulL_self_nonneg μ) f g
  simp only [LinearMap.compl₂_apply, innerₛₗ_apply_apply, ContinuousLinearMap.coe_coe, hc] at hsq
  calc ⟪f, W g⟫_ℝ ≤ |⟪f, W g⟫_ℝ| := le_abs_self _
    _ = √(⟪f, W g⟫_ℝ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(⟪f, W f⟫_ℝ * ⟪g, W g⟫_ℝ) := Real.sqrt_le_sqrt (by rwa [sq])
    _ = √⟪f, W f⟫_ℝ * √⟪g, W g⟫_ℝ := Real.sqrt_mul (hψ.inner_smulL_self_nonneg μ f) _

end Inner

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The derivative of a tail weight is essentially bounded. -/
theorem memLp_top_fderiv : MemLp (fderiv ℝ ψ) ∞ μ :=
  memLp_top_of_bound (hψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable L
    (.of_forall hψ.norm_fderiv_le)

/-- The gradient `∇ψ` of a tail weight is essentially bounded. -/
theorem memLp_top_gradient : MemLp (gradient ψ) ∞ μ :=
  memLp_top_of_bound (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hψ.contDiff.continuous_fderiv (by simp))).aestronglyMeasurable) L
    (.of_forall fun x ↦ by rw [gradient, LinearIsometryEquiv.norm_map]; exact hψ.norm_fderiv_le x)

/-- The `L^∞` norm of `∇ψ` is at most `L`. -/
theorem toReal_eLpNorm_gradient_le : (eLpNorm (gradient ψ) ∞ μ).toReal ≤ L := by
  have hL : 0 ≤ L := hψ.bound_nonneg
  refine ENNReal.toReal_le_of_le_ofReal hL ?_
  rw [eLpNorm_exponent_top (hψ.memLp_top_gradient μ).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact hψ.norm_fderiv_le x)

end FiniteDimensional

end IsTailWeight

/-! ### Tail weights at every scale -/

section Scale

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Tail weights at every scale.** There are a constant `C` and, for every `R > 0`, a tail weight
`ψ R` with gradient bound `C / R` that vanishes on the ball of radius `R` and equals `1` outside
the closed ball of radius `2R`. -/
theorem exists_forall_isTailWeight [FiniteDimensional ℝ E] :
    ∃ C : ℝ, ∃ ψ : ℝ → E → ℝ, ∀ R, 0 < R → IsTailWeight (ψ R) (C / R) ∧
      (∀ x, ‖x‖ < R → ψ R x = 0) ∧ ∀ x, 2 * R < ‖x‖ → ψ R x = 1 := by
  -- Take `ψ R = 1 - χ R` for the cutoffs `χ R` of
  -- `exists_forall_contDiff_cutoff_ball_norm_laplacian_le`.
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose! χ hχ using hC
  refine ⟨C, fun R x ↦ 1 - χ R x, fun R hR ↦ ?_⟩
  obtain ⟨hχc, -, hχ1, hχ0, hχD, -, hχI⟩ := hχ R hR
  refine ⟨⟨contDiff_const.sub hχc, fun x ↦ sub_nonneg.2 (hχI x).2,
    fun x ↦ sub_le_self _ (hχI x).1, fun x ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [fderiv_const_sub, norm_neg]
    exact hχD x
  · simp only [(hχ1 x hx).eq_of_nhds, sub_self]
  · simp only [(hχ0 x hx).eq_of_nhds, sub_zero]

/-- **The weighted tails of an integrable function vanish:** if tail weights `ψ i` eventually
vanish at every point, then `∫ ψ i g → 0`. -/
theorem tendsto_integral_mul_of_isTailWeight {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ψ : ι → E → ℝ} {L : ι → ℝ} (hψ : ∀ᶠ i in l, IsTailWeight (ψ i) (L i))
    (h0 : ∀ x, ∀ᶠ i in l, ψ i x = 0) {μ : Measure E} {g : E → ℝ} (hg : Integrable g μ) :
    Tendsto (fun i ↦ ∫ x, ψ i x * g x ∂μ) l (𝓝 0) := by
  have hlim (x : E) : Tendsto (fun i ↦ ψ i x * g x) l (𝓝 0) :=
    tendsto_const_nhds.congr' <| (h0 x).mono fun i hi ↦ by simp only [hi, zero_mul]
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F := fun i x ↦ ψ i x * g x) (fun x ↦ ‖g x‖)
    (hψ.mono fun i hi ↦ hi.contDiff.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (hψ.mono fun i hi ↦ .of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hi.nonneg x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hi.le_one x))
    hg.norm (.of_forall hlim)

/-- The `L²` mass of `g` on a measurable set where the tail weight `ψ` equals `1` is at most its
mass weighted by `ψ`. -/
theorem IsTailWeight.setIntegral_norm_sq_le_integral_mul {ψ : E → ℝ} {L : ℝ}
    (hψ : IsTailWeight ψ L) {μ : Measure E} {G : Type*} [NormedAddCommGroup G] (g : Lp G 2 μ)
    {s : Set E} (hs : MeasurableSet s) (h1 : ∀ x ∈ s, ψ x = 1) :
    ∫ x in s, ‖g x‖ ^ 2 ∂μ ≤ ∫ x, ψ x * ‖g x‖ ^ 2 ∂μ := by
  have hint : Integrable (fun x ↦ ψ x * ‖g x‖ ^ 2) μ := by
    refine ((Lp.memLp g).integrable_norm_pow two_ne_zero).mono'
      (hψ.contDiff.continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)) (.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hψ.nonneg x), norm_pow, norm_norm]
    exact mul_le_of_le_one_left (sq_nonneg _) (hψ.le_one x)
  rw [← integral_indicator hs]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    hint (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, h1 x hx, one_mul, le_refl]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (hψ.nonneg x) (sq_nonneg _)

end Scale

end TauCeti
