/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Morozov's discrepancy principle

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces, data `y` and a noise level `δ`,
a *minimum norm solution with discrepancy `δ`* is an element `x` with `‖K x - y‖ ≤ δ` whose norm
is least among all such elements. If some element has discrepancy at most `δ`, there is exactly
one minimum norm solution, and it is `0` exactly when `‖y‖ ≤ δ`. When `K` has dense range and
`0 < δ < ‖y‖`, it is the Tikhonov solution `R_α y` for a parameter `α > 0` chosen so that the
residual `‖K R_α y - y‖` is exactly `δ` (*Morozov's discrepancy principle*), and that parameter
satisfies `α (‖y‖ - δ) ≤ ‖K‖² δ`.

For an exact solution `x†` and data `yᵟ` with `‖yᵟ - K x†‖ ≤ δ`, the element `x†` itself has
discrepancy at most `δ`, so the minimum norm solution `x` has `‖x‖ ≤ ‖x†‖`. This gives the
error estimate `‖x - x†‖² ≤ 2 ‖x - x†‖ ‖x† - K* w‖ + 4 δ ‖w‖` for every `w`; for `x† = K* z` the
error is at most `2 √(‖z‖ δ)`, and for `x†` orthogonal to the kernel of `K`, which is the closure
of the range of `K*`, the error tends to `0` with `δ`, uniformly over the data.

## Main definitions

* `TauCeti.IsMinNormDiscrepancySolution K y δ x`: `x` is a minimum norm solution with
  discrepancy `δ`.

## Main statements

* `TauCeti.existsUnique_isMinNormDiscrepancySolution`: existence and uniqueness, and the
  solution is `0` exactly when `‖y‖ ≤ δ`.
* `TauCeti.IsMinNormDiscrepancySolution.eq`: uniqueness.
* `TauCeti.isMinNormDiscrepancySolution_tikhonov`: a Tikhonov solution with residual `δ` is the
  minimum norm solution with discrepancy `δ`.
* `TauCeti.exists_morozov_parameter`: Morozov's discrepancy principle.
* `TauCeti.IsMinNormDiscrepancySolution.norm_sub_sq_le`: the error estimate.
* `TauCeti.norm_sub_le_of_isMinNormDiscrepancySolution`: the rate `2 √(‖z‖ δ)` for `x† = K* z`.
* `TauCeti.tendsto_isMinNormDiscrepancySolution`: convergence to `x†`, uniformly over the data.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Definition 16.17, p. 334,
  Theorem 16.18, p. 335, (16.20), p. 336, Theorems 16.19, p. 336, and 16.20, p. 337.

The existence of the discrepancy parameter and the minimality of the Tikhonov solution with
residual `δ` are adapted, from real to `RCLike` scalars, from B. Braams, `lean-NASC`
(https://github.com/bjbraams/lean-NASC), `NASC/Regularization/LinearInverseProblems.lean`
(`exists_tikhonov_discrepancy_eq`, `exists_morozov_parameter`).
-/

public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace TauCeti

section Normed

variable {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [SeminormedAddCommGroup Y] [Module 𝕜 Y] (K : X →L[𝕜] Y)

/-- A **minimum norm solution with discrepancy `δ`**: `‖K x - y‖ ≤ δ`, and `x` has the least norm
among all such elements. -/
def IsMinNormDiscrepancySolution (y : Y) (δ : ℝ) (x : X) : Prop :=
  ‖K x - y‖ ≤ δ ∧ ∀ z, ‖K z - y‖ ≤ δ → ‖x‖ ≤ ‖z‖

/-- The defining formula of `TauCeti.IsMinNormDiscrepancySolution`. -/
theorem isMinNormDiscrepancySolution_def (y : Y) (δ : ℝ) (x : X) :
    IsMinNormDiscrepancySolution K y δ x ↔ ‖K x - y‖ ≤ δ ∧ ∀ z, ‖K z - y‖ ≤ δ → ‖x‖ ≤ ‖z‖ :=
  Iff.rfl

/-- The minimum norm solution with discrepancy `δ` is `0` exactly when `‖y‖ ≤ δ`. -/
@[simp]
theorem isMinNormDiscrepancySolution_zero_iff {y : Y} {δ : ℝ} :
    IsMinNormDiscrepancySolution K y δ 0 ↔ ‖y‖ ≤ δ := by
  simp [isMinNormDiscrepancySolution_def]

end Normed

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]

/-- **Uniqueness of the minimum norm solution with discrepancy `δ`.** The admissible set is
convex, so the midpoint of two minimum norm solutions is admissible, and the parallelogram law
forces them to be equal. -/
theorem IsMinNormDiscrepancySolution.eq {K : X →L[𝕜] Y} {y : Y} {δ : ℝ} {x₁ x₂ : X}
    (h₁ : IsMinNormDiscrepancySolution K y δ x₁) (h₂ : IsMinNormDiscrepancySolution K y δ x₂) :
    x₁ = x₂ := by
  have hn : ‖x₁‖ = ‖x₂‖ := (h₁.2 x₂ h₂.1).antisymm (h₂.2 x₁ h₁.1)
  have hmid : ‖K ((2 : 𝕜)⁻¹ • (x₁ + x₂)) - y‖ ≤ δ := by
    have he : K ((2 : 𝕜)⁻¹ • (x₁ + x₂)) - y = (2 : 𝕜)⁻¹ • ((K x₁ - y) + (K x₂ - y)) := by
      simp only [map_smul, map_add]
      module
    rw [he, norm_smul, norm_inv, RCLike.norm_two]
    linarith [norm_add_le (K x₁ - y) (K x₂ - y), h₁.1, h₂.1]
  have hle := h₁.2 _ hmid
  rw [norm_smul, norm_inv, RCLike.norm_two] at hle
  have hpar := parallelogram_law_with_norm 𝕜 x₁ x₂
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg x₁, norm_nonneg (x₁ + x₂)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x₁ - x₂)]))

variable [CompleteSpace X] (K : X →L[𝕜] Y)

/-- **Existence and uniqueness of the minimum norm solution with discrepancy `δ`**: if some
element has discrepancy at most `δ`, there is exactly one minimum norm solution, and it is `0`
exactly when `‖y‖ ≤ δ`. It is the element of least norm of the nonempty closed convex set
`{x | ‖K x - y‖ ≤ δ}`. -/
theorem existsUnique_isMinNormDiscrepancySolution {y : Y} {δ : ℝ}
    (hne : ∃ x, ‖K x - y‖ ≤ δ) :
    (∃! x, IsMinNormDiscrepancySolution K y δ x) ∧
      (IsMinNormDiscrepancySolution K y δ 0 ↔ ‖y‖ ≤ δ) := by
  refine ⟨?_, isMinNormDiscrepancySolution_zero_iff K⟩
  let : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal 𝕜 X
  set S : Set X := {x | ‖K x - y‖ ≤ δ}
  have hS : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hconv : Convex ℝ S := by
    intro x₁ h₁ x₂ h₂ a b ha hb hab
    -- The real scalar action on `X` is the restriction of the `𝕜`-action.
    have he : K (a • x₁ + b • x₂) - y = (a : 𝕜) • (K x₁ - y) + (b : 𝕜) • (K x₂ - y) := by
      change K ((a : 𝕜) • x₁ + (b : 𝕜) • x₂) - y = _
      obtain rfl : b = 1 - a := by linarith
      simp only [map_add, map_smul, RCLike.ofReal_sub, RCLike.ofReal_one]
      module
    simp only [S, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha,
      abs_of_nonneg hb]
    have hδ : δ = a * δ + b * δ := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨x₀, hx₀⟩ hS.isComplete hconv 0
  have hsol : IsMinNormDiscrepancySolution K y δ x := by
    refine ⟨hx, fun z hz ↦ ?_⟩
    have := ciInf_le ⟨0, Set.forall_mem_range.2 fun w : S ↦ norm_nonneg (0 - (w : X))⟩
      (⟨z, hz⟩ : S)
    simp only [zero_sub, norm_neg] at this hmin
    exact hmin ▸ this
  exact ⟨x, hsol, fun x' hx' ↦ hx'.eq hsol⟩

variable [CompleteSpace Y]

/-- For `α ≥ 0`, the Tikhonov solution whose residual `‖K R_α y - y‖` equals `δ` is the minimum
norm solution with discrepancy `δ`: the Tikhonov functional `‖K v - y‖² + α ‖v‖²` is least at
`R_α y`. For `α = 0` and invertible `K* K`, the only element with discrepancy `δ` is `R_0 y`. -/
theorem isMinNormDiscrepancySolution_tikhonov {α : ℝ} (hα : 0 ≤ α) {y : Y} {δ : ℝ}
    (hres : ‖K (tikhonov K α y) - y‖ = δ) :
    IsMinNormDiscrepancySolution K y δ (tikhonov K α y) := by
  refine ⟨hres.le, fun z hz ↦ ?_⟩
  by_cases hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · simp [tikhonov_def, Ring.inverse_non_unit _ hA]
  have hx := smul_tikhonov_add_adjoint_apply K hA y
  have h := K.norm_sub_sq_add_mul_norm_sq_eq hx z
  rw [hres] at h
  have hz2 : ‖K z - y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rcases hα.eq_or_lt with rfl | hα
  · -- For `α = 0`, `K z = K R_0 y`, so `z` solves the normal equation and is `R_0 y`.
    have hK : ‖K (z - tikhonov K 0 y)‖ ^ 2 ≤ 0 := by nlinarith
    rw [sq_nonpos_iff, norm_eq_zero, map_sub, sub_eq_zero] at hK
    rw [eq_tikhonov_of_smul_add_adjoint_apply_eq K hA (by rw [hK, ← hx]; simp :
      ((0 : ℝ) : 𝕜) • z + adjoint K (K z) = adjoint K y)]
  have hsq : α * ‖tikhonov K α y‖ ^ 2 ≤ α * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖K (z - tikhonov K α y)‖, sq_nonneg ‖z - tikhonov K α y‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (le_of_mul_le_mul_left hsq hα)

/-- **Morozov's discrepancy principle**: for dense range and `‖y‖ > δ > 0`, the minimum norm
solution with discrepancy `δ` is the Tikhonov solution for a parameter `α > 0` with residual
exactly `δ`, and `α (‖y‖ - δ) ≤ ‖K‖² δ`. The residual `α ↦ ‖K R_α y - y‖` is continuous; it is
below `δ` for small `α` by dense range and above `δ` for large `α`. -/
theorem exists_morozov_parameter (hK : DenseRange K) {y : Y} {δ : ℝ} (hδ : 0 < δ)
    (hy : δ < ‖y‖) {x : X} (hx : IsMinNormDiscrepancySolution K y δ x) :
    ∃ α > 0, x = tikhonov K α y ∧ ‖K x - y‖ = δ ∧ α * (‖y‖ - δ) ≤ ‖K‖ ^ 2 * δ := by
  set d : ℝ → ℝ := fun α ↦ ‖K (tikhonov K α y) - y‖
  have hd : ContinuousOn d (Set.Ioi 0) :=
    ((K.continuous.comp_continuousOn (continuousOn_tikhonov_apply K y)).sub
      continuousOn_const).norm
  -- A parameter `α₀` with residual at most `δ`, from a point `z` with `‖K z - y‖ < δ`.
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 (hK y) δ hδ
  rw [dist_comm, dist_eq_norm] at hz
  set α₀ := (δ ^ 2 - ‖K z - y‖ ^ 2) / (‖z‖ ^ 2 + 1)
  have hα₀ : 0 < α₀ := div_pos (by nlinarith [norm_nonneg (K z - y)]) (by positivity)
  have hdα₀ : d α₀ ≤ δ := by
    have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα₀
    have h := K.norm_sub_sq_add_mul_norm_sq_eq (smul_tikhonov_add_adjoint_apply K hA y) z
    have hprod : α₀ * (‖z‖ ^ 2 + 1) = δ ^ 2 - ‖K z - y‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖K (z - tikhonov K α₀ y)‖, sq_nonneg ‖z - tikhonov K α₀ y‖,
      sq_nonneg ‖tikhonov K α₀ y‖, mul_nonneg hα₀.le (sq_nonneg ‖tikhonov K α₀ y‖),
      mul_nonneg hα₀.le (sq_nonneg ‖z - tikhonov K α₀ y‖)]
  -- A parameter `β ≥ α₀` with residual at least `δ`.
  set β := max α₀ (‖K‖ ^ 2 * ‖y‖ / (‖y‖ - δ))
  have hβ : 0 < β := hα₀.trans_le (le_max_left _ _)
  have hdβ : δ ≤ d β := by
    refine le_trans ?_ (norm_sub_div_le_norm_tikhonov_sub K hβ y)
    have : ‖K‖ ^ 2 * ‖y‖ ≤ β * (‖y‖ - δ) := (div_le_iff₀ (by linarith)).1 (le_max_right _ _)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hβ]
    linarith
  obtain ⟨α, hαI, hdα⟩ := intermediate_value_Icc (le_max_left _ _)
    (hd.mono fun a ha ↦ hα₀.trans_le ha.1) ⟨hdα₀, hdβ⟩
  have hα : 0 < α := hα₀.trans_le hαI.1
  have hxα : x = tikhonov K α y := hx.eq (isMinNormDiscrepancySolution_tikhonov K hα.le hdα)
  subst hxα
  refine ⟨α, hα, rfl, hdα, ?_⟩
  -- The parameter bound, from `α R_α y = K* (y - K R_α y)` and `‖y‖ - δ ≤ ‖K‖ ‖R_α y‖`.
  have hA := K.isPositive_adjoint_comp_self.isUnit_smul_one_add hα
  have hnormal : (α : 𝕜) • tikhonov K α y = adjoint K (y - K (tikhonov K α y)) := by
    rw [map_sub, ← smul_tikhonov_add_adjoint_apply K hA y, add_sub_cancel_right]
  have hop := (adjoint K).le_opNorm (y - K (tikhonov K α y))
  rw [← hnormal, norm_smul, RCLike.norm_ofReal, abs_of_pos hα, LinearIsometryEquiv.norm_map,
    norm_sub_rev] at hop
  have hlow : ‖y‖ - δ ≤ ‖K‖ * ‖tikhonov K α y‖ := by
    have := norm_sub_norm_le y (K (tikhonov K α y))
    rw [norm_sub_rev] at this
    linarith [K.le_opNorm (tikhonov K α y), hdα]
  calc α * (‖y‖ - δ) ≤ ‖K‖ * (α * ‖tikhonov K α y‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hlow hα.le]
    _ ≤ ‖K‖ * (‖K‖ * δ) := mul_le_mul_of_nonneg_left (hdα ▸ hop) (norm_nonneg _)
    _ = ‖K‖ ^ 2 * δ := by ring


/-- **The error estimate of the discrepancy principle.** If `x†` has discrepancy at most `δ` for
the data `yᵟ`, the minimum norm solution `x` with discrepancy `δ` satisfies
`‖x - x†‖² ≤ 2 ‖x - x†‖ ‖x† - K* w‖ + 4 δ ‖w‖` for every `w`. It comes from `‖x‖ ≤ ‖x†‖`, which
gives `‖x - x†‖² ≤ 2 re ⟪x† - x, x†⟫`, and from `‖K x† - K x‖ ≤ 2 δ`. -/
theorem IsMinNormDiscrepancySolution.norm_sub_sq_le {K : X →L[𝕜] Y} {xd : X} {δ : ℝ} {yδ : Y}
    (hyδ : ‖yδ - K xd‖ ≤ δ) {x : X} (hx : IsMinNormDiscrepancySolution K yδ δ x) (w : Y) :
    ‖x - xd‖ ^ 2 ≤ 2 * ‖x - xd‖ * ‖xd - adjoint K w‖ + 4 * δ * ‖w‖ := by
  have hn : ‖x‖ ^ 2 ≤ ‖xd‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hx.2 xd (by rwa [norm_sub_rev])) 2
  have h1 : ‖x - xd‖ ^ 2 ≤ 2 * RCLike.re ⟪xd - x, xd⟫_𝕜 := by
    rw [@norm_sub_sq 𝕜, inner_sub_left, map_sub, inner_self_eq_norm_sq (𝕜 := 𝕜),
      ← inner_conj_symm, RCLike.conj_re]
    linarith
  -- Split `x† = (x† - K* w) + K* w` in the inner product.
  have h2 : RCLike.re ⟪xd - x, xd⟫_𝕜 =
      RCLike.re ⟪xd - x, xd - adjoint K w⟫_𝕜 + RCLike.re ⟪K xd - K x, w⟫_𝕜 := by
    rw [← map_sub, ← adjoint_inner_right, ← map_add, ← inner_add_right, sub_add_cancel]
  have h3 : RCLike.re ⟪xd - x, xd - adjoint K w⟫_𝕜 ≤ ‖x - xd‖ * ‖xd - adjoint K w‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev]))
  have hK : ‖K xd - K x‖ ≤ 2 * δ := by
    have := norm_sub_le_norm_sub_add_norm_sub (K xd) yδ (K x)
    linarith [hx.1, norm_sub_rev (K x) yδ, norm_sub_rev (K xd) yδ]
  have h4 : RCLike.re ⟪K xd - K x, w⟫_𝕜 ≤ 2 * δ * ‖w‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))
  linarith

/-- **Rate of the discrepancy principle**: under the source condition `x† = K* z` the error of the
minimum norm solution with discrepancy `δ` is at most `2 √(‖z‖ δ)`. -/
theorem norm_sub_le_of_isMinNormDiscrepancySolution {xd : X} {z : Y} (hz : xd = adjoint K z)
    {δ : ℝ} {yδ : Y} (hyδ : ‖yδ - K xd‖ ≤ δ) {x : X}
    (hx : IsMinNormDiscrepancySolution K yδ δ x) :
    ‖x - xd‖ ≤ 2 * Real.sqrt (‖z‖ * δ) := by
  have h := hx.norm_sub_sq_le hyδ z
  rw [← hz, sub_self, norm_zero, mul_zero, zero_add] at h
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hyδ
  have hs := Real.sq_sqrt (mul_nonneg (norm_nonneg z) hδ)
  nlinarith [Real.sqrt_nonneg (‖z‖ * δ), norm_nonneg (x - xd)]

/-- **Regularity of the discrepancy principle**: the minimum norm solutions with discrepancy `δ`
for data `yᵟ` with `‖yᵟ - K x†‖ ≤ δ` converge to `x†`, uniformly over the data, when `x†` is
orthogonal to the kernel. Such `x†` lies in the closure of the range of `K*`, so it is close to
some `K* w`, and the error estimate applies. -/
theorem tendsto_isMinNormDiscrepancySolution {xd : X}
    (hxd : xd ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ (yδ : Y) (x : X), ‖yδ - K xd‖ ≤ δ →
      IsMinNormDiscrepancySolution K yδ δ x → ‖x - xd‖ < ε := by
  intro ε hε
  rw [K.orthogonal_ker, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hxd
  set η := ε ^ 2 / (8 * (‖xd‖ + 1))
  have hη : η * (8 * (‖xd‖ + 1)) = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨_, hv, hw⟩ := hxd η (by positivity)
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe] at hw
  refine ⟨ε ^ 2 / (8 * (‖w‖ + 1)), by positivity, fun δ hδ hδ₀ yδ x hyδ hx ↦ ?_⟩
  have hδ₀' : δ * (8 * (‖w‖ + 1)) < ε ^ 2 := (lt_div_iff₀ (by positivity)).1 hδ₀
  have h := hx.norm_sub_sq_le hyδ w
  have hb : ‖x - xd‖ ≤ 2 * ‖xd‖ := (norm_sub_le _ _).trans
    (by linarith [hx.2 xd (by rwa [norm_sub_rev])])
  have h1 : 2 * ‖x - xd‖ * ‖xd - adjoint K w‖ ≤ 4 * ‖xd‖ * η := by
    nlinarith [mul_le_mul hb hw.le (norm_nonneg _) (by positivity)]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
  nlinarith [norm_nonneg xd, norm_nonneg w]

end TauCeti
