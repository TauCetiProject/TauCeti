/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The rate `O(α)` and saturation of Tikhonov regularization

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and `α > 0`, the exact-data error
of Tikhonov regularization is `R_α K x - x = -α (α + K* K)⁻¹ x`. Its norm is `O(α)` as `α → 0⁺`
exactly when `x` lies in the range of `K* K`; and it is `o(α)` only for `x = 0` (saturation): no
smoothness of `x` gives a better rate than `O(α)`.

The bound for `x = K* K z` comes from testing the equation of `R_α K x - x + α z` against
itself. The converse does not use weak compactness: the solutions `z_α = (α + K* K)⁻¹ x` satisfy
`‖z_β - z_α‖² ≤ ‖z_β‖² - ‖z_α‖²` for `0 < β < α`, so if they stay bounded as `α → 0⁺`, then along
`α = 1 / (n + 1)` they form a Cauchy sequence, whose limit `z` satisfies `K* K z = x`. Saturation
follows from `α ‖x‖ ≤ (α + ‖K‖²) ‖R_α K x - x‖`.

## Main statements

* `TauCeti.isBigO_tikhonov_sub_iff`: `‖R_α K x - x‖ = O(α)` as `α → 0⁺` if and only if
  `x ∈ R(K* K)`.
* `TauCeti.eq_zero_of_isLittleO_tikhonov_sub`: `‖R_α K x - x‖ = o(α)` forces `x = 0`.
* `TauCeti.norm_tikhonov_sub_le_of_adjoint_apply_eq`: `‖R_α K x - x‖ ≤ 2 α ‖z‖` for `x = K* K z`.
* `TauCeti.mul_norm_le_mul_norm_tikhonov_sub`: `α ‖x‖ ≤ (α + ‖K‖²) ‖R_α K x - x‖`.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Theorem 4.11, p. 81, and Proposition 5.3, p. 120.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 16.6, p. 326.
-/

public section

open ContinuousLinearMap Filter Topology Asymptotics
open scoped InnerProductSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace ContinuousLinearMap

variable (K : X →L[𝕜] Y)

/-- A solution of `α u + K* K u = v` satisfies `α ‖u‖ ≤ ‖v‖`, for every real `α`. -/
theorem mul_norm_le_of_smul_add_adjoint_apply_eq {α : ℝ} {u v : X}
    (h : (α : 𝕜) • u + adjoint K (K u) = v) : α * ‖u‖ ≤ ‖v‖ := by
  have key := K.re_inner_smul_add_adjoint_apply α u u
  rw [h, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at key
  have hle : RCLike.re ⟪v, u⟫_𝕜 ≤ ‖v‖ * ‖u‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg v
  · have h1 : α * ‖u‖ * ‖u‖ ≤ ‖v‖ * ‖u‖ := by nlinarith [sq_nonneg ‖K u‖]
    exact le_of_mul_le_mul_right h1 h0

end ContinuousLinearMap

namespace TauCeti

variable (K : X →L[𝕜] Y)

/-- The exact-data error `w = R_α K x - x` of Tikhonov regularization solves
`α w + K* K w = -α x`, for `α > 0`. -/
theorem smul_add_adjoint_apply_tikhonov_sub {α : ℝ} (hα : 0 < α) (x : X) :
    (α : 𝕜) • (tikhonov K α (K x) - x) + adjoint K (K (tikhonov K α (K x) - x)) =
      -((α : 𝕜) • x) := by
  have hn := (tikhonov_spec K hα (K x)).2.1
  rw [smul_sub, map_sub, map_sub, ← hn]
  abel

/-- For `α > 0`, `z_α = α⁻¹ (x - R_α K x)` solves `α z_α + K* K z_α = x`: it is
`(α + K* K)⁻¹ x`. -/
theorem smul_add_adjoint_apply_inv_smul_sub_tikhonov {α : ℝ} (hα : 0 < α) (x : X) :
    (α : 𝕜) • ((α : 𝕜)⁻¹ • (x - tikhonov K α (K x))) +
      adjoint K (K ((α : 𝕜)⁻¹ • (x - tikhonov K α (K x)))) = x := by
  have hα' : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hα.ne'
  have hT : adjoint K (K x) - adjoint K (K (tikhonov K α (K x))) =
      (α : 𝕜) • tikhonov K α (K x) := by
    rw [← (tikhonov_spec K hα (K x)).2.1, add_sub_cancel_right]
  rw [smul_inv_smul₀ hα', map_smul, map_smul, map_sub, map_sub, hT, inv_smul_smul₀ hα',
    sub_add_cancel]

/-- **The rate `O(α)` in the range of `K* K`.** For `x = K* K z` and `α > 0`,
`‖R_α K x - x‖ ≤ 2 α ‖z‖`. -/
theorem norm_tikhonov_sub_le_of_adjoint_apply_eq {α : ℝ} (hα : 0 < α) {x z : X}
    (hx : adjoint K (K z) = x) : ‖tikhonov K α (K x) - x‖ ≤ 2 * α * ‖z‖ := by
  have hw := smul_add_adjoint_apply_tikhonov_sub K hα x
  set w := tikhonov K α (K x) - x
  -- `u = w + α z` solves `α u + K* K u = α² z`.
  have hu : (α : 𝕜) • (w + (α : 𝕜) • z) + adjoint K (K (w + (α : 𝕜) • z)) =
      (α : 𝕜) • ((α : 𝕜) • z) := by
    rw [smul_add, map_add, map_add, map_smul, map_smul, add_add_add_comm, hw, hx]
    abel
  have hb := K.mul_norm_le_of_smul_add_adjoint_apply_eq hu
  rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα] at hb
  have hb' : ‖w + (α : 𝕜) • z‖ ≤ α * ‖z‖ := le_of_mul_le_mul_left hb hα
  have hz : ‖(α : 𝕜) • z‖ = α * ‖z‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
  calc ‖w‖ = ‖(w + (α : 𝕜) • z) - (α : 𝕜) • z‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖w + (α : 𝕜) • z‖ + ‖(α : 𝕜) • z‖ := norm_sub_le _ _
    _ ≤ 2 * α * ‖z‖ := by linarith

/-- The exact-data error bounds the datum: `α ‖x‖ ≤ (α + ‖K‖²) ‖R_α K x - x‖` for `α > 0`. -/
theorem mul_norm_le_mul_norm_tikhonov_sub {α : ℝ} (hα : 0 < α) (x : X) :
    α * ‖x‖ ≤ (α + ‖K‖ ^ 2) * ‖tikhonov K α (K x) - x‖ := by
  have hw := smul_add_adjoint_apply_tikhonov_sub K hα x
  set w := tikhonov K α (K x) - x
  have h1 : ‖adjoint K (K w)‖ ≤ ‖K‖ ^ 2 * ‖w‖ := by
    calc _ ≤ ‖adjoint K‖ * ‖K w‖ := le_opNorm _ _
      _ ≤ ‖adjoint K‖ * (‖K‖ * ‖w‖) := by gcongr; exact le_opNorm _ _
      _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring
  have h2 := norm_add_le ((α : 𝕜) • w) (adjoint K (K w))
  rw [hw, norm_neg, norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα] at h2
  rw [add_mul]
  linarith

/-- **Saturation of Tikhonov regularization**: an exact-data error `‖R_α K x - x‖ = o(α)` as
`α → 0⁺` forces `x = 0`. -/
theorem eq_zero_of_isLittleO_tikhonov_sub (x : X)
    (h : (fun α : ℝ ↦ ‖tikhonov K α (K x) - x‖) =o[𝓝[>] 0] fun α ↦ α) : x = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : ‖x‖ ≤ ε * (1 + ‖K‖ ^ 2) := by
    have h1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨α, ⟨hα0, hα1⟩, hle⟩ := (h1.and (h.def hε)).exists
    rw [norm_norm, Real.norm_of_nonneg hα0.le] at hle
    have hb : α * ‖x‖ ≤ α * (ε * (1 + ‖K‖ ^ 2)) :=
      calc α * ‖x‖ ≤ (α + ‖K‖ ^ 2) * ‖tikhonov K α (K x) - x‖ :=
            mul_norm_le_mul_norm_tikhonov_sub K hα0 x
        _ ≤ (α + ‖K‖ ^ 2) * (ε * α) := by gcongr
        _ ≤ α * (ε * (1 + ‖K‖ ^ 2)) := by
            nlinarith [mul_nonneg (mul_pos hα0 hε).le (sub_nonneg.2 hα1.le)]
    exact le_of_mul_le_mul_left hb hα0
  have hk : 0 < 1 + ‖K‖ ^ 2 := by positivity
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h := key (ε / (1 + ‖K‖ ^ 2)) (div_pos hε hk)
  rwa [div_mul_cancel₀ _ hk.ne', ← zero_add ε] at h

/-- The solutions of `β u + K* K u = x` and `α v + K* K v = x` for `0 < β < α` satisfy
`‖u - v‖² ≤ ‖u‖² - ‖v‖²`. -/
private theorem norm_sub_sq_le_of_smul_add_adjoint_apply_eq {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {u v x : X} (hu : (β : 𝕜) • u + adjoint K (K u) = x)
    (hv : (α : 𝕜) • v + adjoint K (K v) = x) : ‖u - v‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  have hTd : adjoint K (K (u - v)) = (α : 𝕜) • v - (β : 𝕜) • u := by
    rw [map_sub, map_sub, eq_sub_of_add_eq' hu, eq_sub_of_add_eq' hv]
    abel
  have hpos : 0 ≤ RCLike.re ⟪adjoint K (K (u - v)), u - v⟫_𝕜 := by
    rw [adjoint_inner_left]
    exact inner_self_nonneg
  rw [hTd] at hpos
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_ofReal, map_sub,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hpos
  rw [inner_re_symm (𝕜 := 𝕜) v u] at hpos
  have hD := norm_sub_sq (𝕜 := 𝕜) u v
  have hD0 := sq_nonneg ‖u - v‖
  set r := RCLike.re ⟪u, v⟫_𝕜
  have h2r : 2 * r ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
  have hUV : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2r (by linarith : (0 : ℝ) ≤ α + β)]
  nlinarith [mul_le_mul_of_nonneg_left hUV hβ.le]

/-- A sequence with `‖z n - z m‖² ≤ ‖z n‖² - ‖z m‖²` for `m < n` and bounded norms is Cauchy. -/
private theorem cauchySeq_of_norm_sub_sq_le {V : Type*} [NormedAddCommGroup V] {z : ℕ → V}
    (hmono : ∀ m n, m < n → ‖z n - z m‖ ^ 2 ≤ ‖z n‖ ^ 2 - ‖z m‖ ^ 2)
    (hbdd : BddAbove (Set.range fun n ↦ ‖z n‖ ^ 2)) : CauchySeq z := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨_, ⟨M, rfl⟩, hM⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (sub_lt_self (sSup (Set.range fun n ↦ ‖z n‖ ^ 2)) (by positivity : 0 < ε ^ 2))
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖z n‖ ^ 2 ≤ sSup (Set.range fun n ↦ ‖z n‖ ^ 2) := le_csSup hbdd ⟨n, rfl⟩
  have hsq : ‖z n - z M‖ ^ 2 < ε ^ 2 := by
    rcases hn.eq_or_lt with rfl | hlt
    · rw [sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · linarith [hmono M n hlt]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- If `‖R_α K x - x‖ = O(α)` as `α → 0⁺`, then `x = K* K z` for some `z`. -/
private theorem exists_adjoint_apply_eq_of_isBigO {x : X}
    (h : (fun α : ℝ ↦ ‖tikhonov K α (K x) - x‖) =O[𝓝[>] 0] fun α ↦ α) :
    ∃ z, adjoint K (K z) = x := by
  obtain ⟨C, hC⟩ := h.bound
  set a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha0 (n : ℕ) : 0 < a n := by positivity
  have hta : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ha0⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hta.eventually hC)
  set z : ℕ → X := fun n ↦ (a n : 𝕜)⁻¹ • (x - tikhonov K (a n) (K x))
  have hz (n : ℕ) : (a n : 𝕜) • z n + adjoint K (K (z n)) = x :=
    smul_add_adjoint_apply_inv_smul_sub_tikhonov K (ha0 n) x
  have hzb (n : ℕ) (hn : n₀ ≤ n) : ‖z n‖ ≤ C := by
    have h1 := hn₀ n hn
    rw [norm_norm, Real.norm_of_nonneg (ha0 n).le, norm_sub_rev] at h1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (ha0 n), inv_mul_le_iff₀ (ha0 n)]
    linarith
  have hmono (m n : ℕ) (hmn : m < n) : ‖z n - z m‖ ^ 2 ≤ ‖z n‖ ^ 2 - ‖z m‖ ^ 2 :=
    norm_sub_sq_le_of_smul_add_adjoint_apply_eq K (ha0 n)
      (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hmn))
      (hz n) (hz m)
  have hNmono : Monotone fun n ↦ ‖z n‖ ^ 2 :=
    monotone_nat_of_le_succ fun n ↦ by
      linarith [hmono n (n + 1) (Nat.lt_succ_self n), sq_nonneg ‖z (n + 1) - z n‖]
  have hbdd : BddAbove (Set.range fun n ↦ ‖z n‖ ^ 2) := ⟨C ^ 2, by
    rintro _ ⟨n, rfl⟩
    exact (hNmono (Nat.le_add_right n n₀)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hzb _ (Nat.le_add_left n₀ n)) 2)⟩
  obtain ⟨zl, hzl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_norm_sub_sq_le hmono hbdd)
  -- `K* K z n = x - a n z n → x`, since `a n → 0` and `z n` is eventually bounded.
  have hsmall : Tendsto (fun n ↦ (a n : 𝕜) • z n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop n₀).mono fun n hn ↦ ?_)
      (by simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (ha0 n)]
    exact mul_le_mul_of_nonneg_left (hzb n hn) (ha0 n).le
  have hT : (fun n ↦ adjoint K (K (z n))) = fun n ↦ x - (a n : 𝕜) • z n :=
    funext fun n ↦ eq_sub_of_add_eq' (hz n)
  refine ⟨zl, tendsto_nhds_unique ((adjoint K ∘L K).continuous.tendsto zl |>.comp hzl) ?_⟩
  have hlim := tendsto_const_nhds (x := x).sub hsmall
  rw [sub_zero, ← hT] at hlim
  exact hlim

/-- **The rate `O(α)` characterizes the range of `K* K`**: `‖R_α K x - x‖ = O(α)` as `α → 0⁺`
if and only if `x = K* K z` for some `z`. -/
theorem isBigO_tikhonov_sub_iff (x : X) :
    ((fun α : ℝ ↦ ‖tikhonov K α (K x) - x‖) =O[𝓝[>] 0] fun α ↦ α) ↔
      x ∈ LinearMap.range ((adjoint K ∘L K : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
  refine ⟨fun h ↦ exists_adjoint_apply_eq_of_isBigO K h, ?_⟩
  rintro ⟨z, rfl⟩
  refine IsBigO.of_bound (2 * ‖z‖) ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [norm_norm, Real.norm_of_nonneg hα.le, mul_right_comm]
  exact norm_tikhonov_sub_le_of_adjoint_apply_eq K hα rfl

end TauCeti
