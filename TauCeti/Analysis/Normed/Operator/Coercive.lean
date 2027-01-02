/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# Positivity of coercive bilinear forms

A coercive form is nonnegative on the diagonal (`IsCoercive.apply_self_nonneg`), and
`IsCoercive.apply_self_pos` extracts the strict diagonal positivity argument shared by
`TauCeti.coerciveRiemannianMetric` and `IsCoercive.pos_of_forall_apply_eq_smul_inner`.
It requires neither symmetry nor finite dimension. In particular a coercive form has trivial
adjoint kernel (`IsCoercive.ker_flip_eq_bot`), so the compatibility condition of the Fredholm
alternative for a coercive form is vacuous.
Conversely, a symmetric form that is nonnegative on the diagonal and invertible as a map into the
dual is coercive (`ContinuousLinearMap.IsInvertible.isCoercive`).
Operator-norm convergence to a coercive form also gives eventual uniform multiplicative
comparison of square roots of diagonal values along any filter. The varying forms need
not be symmetric or coercive.

The pointwise Céa estimate `LinearMap.norm_sub_le_div_mul_norm_sub` bounds the error of a
Galerkin approximation for a coercive bilinear form on a seminormed space.
`LinearMap.norm_map_sub_le_div_mul_norm_map_sub` measures the error through a map `T`, as in
`‖T (u - w)‖ ≤ M / C * ‖T (u - v)‖`, for a form coercive and bounded in `‖T ·‖`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 7.22 and
  Corollary 7.24, for the metric comparison motivating the square-root bounds.
* J. Céa, *Approximation variationnelle des problèmes aux limites*, Ann. Inst. Fourier 14 (1964),
  345–444.
-/

public section

open Filter
open scoped Topology

namespace IsCoercive

/-- A coercive form is nonnegative on diagonal arguments. -/
theorem apply_self_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B) (v : E) : 0 ≤ B v v := by
  obtain ⟨c, hc, h⟩ := hB
  exact (mul_nonneg (mul_nonneg hc.le (norm_nonneg v)) (norm_nonneg v)).trans (h v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- A coercive form is strictly positive on nonzero diagonal arguments. -/
theorem apply_self_pos (hB : IsCoercive B) {v : E} (hv : v ≠ 0) : 0 < B v v := by
  obtain ⟨c, hc, h⟩ := hB
  exact (mul_pos (mul_pos hc (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hv)).trans_le (h v)

/-- **A coercive form has trivial adjoint kernel**: the only `w` with `B(v, w) = 0` for every `v`
is `w = 0`. Coercivity constrains only the diagonal values `B(w, w)`, which `B` shares with its
transpose `B.flip`. -/
theorem ker_flip_eq_bot (hB : IsCoercive B) : B.flip.ker = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun w hw => by_contra fun h => (hB.apply_self_pos h).ne' <| by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    simpa using DFunLike.congr_fun hw w

end IsCoercive

/-- **An invertible positive form is coercive.** A bounded symmetric bilinear form that is
nonnegative on the diagonal and is invertible as a map into the dual space is coercive. -/
theorem ContinuousLinearMap.IsInvertible.isCoercive {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {B : X →L[ℝ] X →L[ℝ] ℝ} (hB : B.IsInvertible)
    (hsymm : ∀ v w, B v w = B w v) (hnn : ∀ v, 0 ≤ B v v) : IsCoercive B := by
  -- By the Cauchy-Schwarz inequality for `B`, `‖B v‖ ^ 2 ≤ ‖B‖ * B v v`.
  have hle (v : X) : ‖B v‖ ≤ √(‖B‖ * B v v) := by
    refine (B v).opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (mul_nonneg (norm_nonneg B) (hnn v))]
    refine Real.abs_le_sqrt ?_
    have hCS := B.toBilinForm.apply_sq_le_of_symm (by simpa using hnn)
      (LinearMap.isSymm_def.2 (by simpa using hsymm)) v w
    simp only [toBilinForm_apply] at hCS
    calc B v w ^ 2 ≤ B v v * B w w := hCS
      _ ≤ B v v * (‖B‖ * ‖w‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B.le_opNorm₂ w w)) (hnn v)
      _ = ‖B‖ * B v v * ‖w‖ ^ 2 := by ring
  refine ⟨(‖B.inverse‖ ^ 2 * ‖B‖ + 1)⁻¹, by positivity, fun v ↦ ?_⟩
  have h : ‖v‖ ≤ ‖B.inverse‖ * √(‖B‖ * B v v) := by
    calc ‖v‖ = ‖B.inverse (B v)‖ := by rw [hB.inverse_apply_self]
      _ ≤ _ := B.inverse.le_opNorm_of_le (hle v)
  have h2 := pow_le_pow_left₀ (norm_nonneg v) h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg B) (hnn v))] at h2
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith [hnn v]

namespace IsCoercive

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Operator-norm convergence to a coercive form gives uniform multiplicative bounds on the
square roots of diagonal values. No symmetry or positivity assumption on the varying forms
is required. -/
theorem eventually_sqrt_apply_apply_bounds {ι : Type*} {l : Filter ι}
    {B : ι → X →L[ℝ] X →L[ℝ] ℝ} {B₀ : X →L[ℝ] X →L[ℝ] ℝ}
    (h₀ : IsCoercive B₀) (hB : Tendsto B l (𝓝 B₀)) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ s in l, ∀ v : X,
      Real.sqrt (B₀ v v) / r ≤ Real.sqrt (B s v v) ∧
      Real.sqrt (B s v v) ≤ r * Real.sqrt (B₀ v v) := by
  obtain ⟨C, hC, hcoercive⟩ := h₀
  -- Choose an operator-norm error controlled by the smaller square-root margin.
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hri : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hri1 : r⁻¹ < 1 := (inv_lt_one₀ hrpos).mpr hr
  have hd₂ : 0 < 1 - (r⁻¹) ^ 2 := by
    have hs := (sq_lt_sq₀ hri.le zero_le_one).mpr hri1
    nlinarith
  let d : ℝ := 1 - (r⁻¹) ^ 2
  have hd : 0 < d := hd₂
  have hnear : ∀ᶠ s in l, ‖B s - B₀‖ < d * C := by
    have hb := hB (Metric.ball_mem_nhds B₀ (mul_pos hd hC))
    filter_upwards [hb] with s hs
    simp only [Set.mem_preimage, Metric.mem_ball] at hs
    rwa [dist_eq_norm (B s) B₀] at hs
  filter_upwards [hnear] with s hs
  intro v
  -- Coercivity turns the absolute operator-norm error into relative diagonal error.
  have herror : |B s v v - B₀ v v| ≤ d * B₀ v v := calc
    _ = ‖(B s - B₀) v v‖ := by
      simp only [sub_apply, Real.norm_eq_abs]
    _ ≤ ‖B s - B₀‖ * ‖v‖ * ‖v‖ := (B s - B₀).le_opNorm₂ v v
    _ ≤ (d * C) * ‖v‖ * ‖v‖ := by gcongr
    _ = d * (C * ‖v‖ * ‖v‖) := by ring
    _ ≤ d * B₀ v v := mul_le_mul_of_nonneg_left (hcoercive v) hd.le
  exact Real.sqrt_bounds_of_abs_sub_le hr.le herror

end IsCoercive

namespace LinearMap

/-- **Céa's lemma, with the error measured through a map.** Let `B` be a bilinear form on `E` and
`T : E → F` a map into a seminormed group, with `B x y ≤ M ‖T x‖ ‖T y‖` and
`C ‖T x‖² ≤ B x x` for some `C > 0`. Let `w` be a Galerkin approximation of `u` in a subspace
`S`: `w ∈ S` and `B (u - w) y = 0` for every `y ∈ S`. Then
`‖T (u - w)‖ ≤ M / C * ‖T (u - v)‖` for every `v ∈ S`. For `T = id` this is
`LinearMap.norm_sub_le_div_mul_norm_sub`; for `T` a gradient it measures the error in a seminorm
in which `B` is coercive although it need not be coercive in the norm of `E`. -/
theorem norm_map_sub_le_div_mul_norm_map_sub {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E → F) {C M : ℝ} (hC : 0 < C)
    (hle : ∀ x, C * ‖T x‖ * ‖T x‖ ≤ B x x) (hM : ∀ x y, B x y ≤ M * ‖T x‖ * ‖T y‖)
    {S : Submodule ℝ E} {u w v : E} (hw : w ∈ S) (hv : v ∈ S)
    (horth : ∀ y ∈ S, B (u - w) y = 0) : ‖T (u - w)‖ ≤ M / C * ‖T (u - v)‖ := by
  -- Galerkin orthogonality: `B (u - w) (u - w) = B (u - w) (u - v)`, since `v - w ∈ S`.
  have hsplit : B (u - w) (u - w) = B (u - w) (u - v) := by
    conv_lhs => rw [← sub_add_sub_cancel u v w, map_add]
    rw [sub_add_sub_cancel, horth _ (S.sub_mem hv hw), add_zero]
  have key : C * ‖T (u - w)‖ * ‖T (u - w)‖ ≤ M * ‖T (u - w)‖ * ‖T (u - v)‖ :=
    (hle _).trans (hsplit ▸ hM _ _)
  -- Coercivity and the bound at `u - v` give `C ≤ M` unless `‖T (u - v)‖ = 0`.
  have hd : C * ‖T (u - v)‖ * ‖T (u - v)‖ ≤ M * ‖T (u - v)‖ * ‖T (u - v)‖ :=
    (hle _).trans (hM _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hC]
  rcases (norm_nonneg (T (u - w))).eq_or_lt with h | h
  · rw [← h, zero_mul]
    rcases (norm_nonneg (T (u - v))).eq_or_lt with h' | h'
    · rw [← h', mul_zero]
    · have hCM : C ≤ M := le_of_mul_le_mul_right (by simpa only [mul_assoc] using hd)
        (mul_pos h' h')
      exact mul_nonneg (hC.le.trans hCM) h'.le
  · nlinarith

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Céa's lemma.** Let `B` be a bilinear form with `B x y ≤ M ‖x‖ ‖y‖` and `C ‖x‖² ≤ B x x`
for some `C > 0`, and let `w` be a Galerkin approximation of `u` in a subspace `S`: `w ∈ S` and
`B (u - w) y = 0` for every `y ∈ S`. Then `w` is within the factor `M / C` of the best
approximation of `u` in `S`: `‖u - w‖ ≤ M / C * ‖u - v‖` for every `v ∈ S`. This is the case
`T = id` of `LinearMap.norm_map_sub_le_div_mul_norm_map_sub`. -/
theorem norm_sub_le_div_mul_norm_sub (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {C M : ℝ} (hC : 0 < C)
    (hle : ∀ x, C * ‖x‖ * ‖x‖ ≤ B x x) (hM : ∀ x y, B x y ≤ M * ‖x‖ * ‖y‖)
    {S : Submodule ℝ V} {u w v : V} (hw : w ∈ S) (hv : v ∈ S)
    (horth : ∀ y ∈ S, B (u - w) y = 0) : ‖u - w‖ ≤ M / C * ‖u - v‖ :=
  B.norm_map_sub_le_div_mul_norm_map_sub _root_.id hC hle hM hw hv horth

end LinearMap
