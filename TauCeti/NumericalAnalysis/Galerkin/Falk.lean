/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Falk's estimate for variational inequalities

Let `A : V →L[ℝ] StrongDual ℝ V` be a bounded bilinear form on a real seminormed space, coercive
with constant `α`, and let `f` be a linear functional. In the classical setting `α > 0` and `f` is
bounded. If then `u` solves the variational inequality `f (v - u) ≤ A u (v - u)` for all `v ∈ K` and
`u_h` solves it on a second set `K_h` (possibly outside `K`), then for all `v ∈ K` and `v_h ∈ K_h`

  `(α / 2) ‖u - u_h‖² ≤ ‖A u - f‖ (‖u_h - v‖ + ‖u - v_h‖) + (‖A‖² / (2 α)) ‖u - v_h‖²`.

The ambient and pivot seminorms need not separate points.
The sets `K` and `K_h` are arbitrary: convexity is what makes the variational inequalities
solvable, but the estimate does not use it. All estimates below are instances of
`TauCeti.falk_error_le_of_abs_residual_le`, in which the residual `A u - f` is measured by an
arbitrary function `ρ` that bounds its absolute values, and `f` need not be bounded. The statements
for `A` also allow `α = 0`, where `‖A‖² / (2 α) = 0` and they hold trivially.

## Main results

* `TauCeti.falk_error_le_of_abs_residual_le`: Falk's estimate with the residual bounded by an
  arbitrary function `ρ`.
* `TauCeti.falk_obstacle_error_le`: Falk's estimate, with the residual measured in the dual norm.
* `TauCeti.falk_obstacle_error_le_of_pivot`: if `A u - f = ⟪g, J ·⟫` for a linear map `J : V → H`
  into a real inner product space, the residual terms are measured in `H`. Neither `f` nor `J` need
  be bounded.
* `LinearMap.falk_energy_error_le`: the same estimate for a form `⟪G ·, G ·⟫` in the seminorm
  `‖G ·‖`. No Poincaré-type inequality enters.

## References

* S. Bartels, *Numerical Methods for Nonlinear Partial Differential Equations*, Springer Series
  in Computational Mathematics 47, Springer, 2015, Theorem 5.7, p. 138, and Remark 5.4, p. 139.
* R. S. Falk, *Error estimates for the approximation of a class of variational inequalities*,
  Math. Comp. 28 (1974), 963–971.

The proof is adapted from `NASC.falk_obstacle_error_le` in
`NASC/VariationalEigenproblems/ErrorEstimates.lean` of lean-NASC
(https://github.com/bjbraams/lean-NASC).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Falk's estimate** with an arbitrary bound `ρ` on the residual: if `|A u w - f w| ≤ ρ w` for
all `w`, `A` is coercive with constant `α ≥ 0`, `f (v - u) ≤ A u (v - u)` and
`f (v_h - u_h) ≤ A u_h (v_h - u_h)`, where the linear functional `f` need not be bounded, then
`(α / 2) ‖u - u_h‖² ≤ ρ (u_h - v) + ρ (u - v_h) + (‖A‖² / (2 α)) ‖u - v_h‖²`. For `α = 0` the
last term is `0` (division by zero) and the estimate only says that the right side is
nonnegative. -/
theorem falk_error_le_of_abs_residual_le (A : V →L[ℝ] StrongDual ℝ V) (f : V →ₗ[ℝ] ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) {u uh v vh : V} {ρ : V → ℝ}
    (hρ : ∀ w, |A u w - f w| ≤ ρ w) (hsol : f (v - u) ≤ A u (v - u))
    (hdisc : f (vh - uh) ≤ A uh (vh - uh)) :
    α / 2 * ‖u - uh‖ ^ 2 ≤ ρ (uh - v) + ρ (u - vh) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rcases hα.eq_or_lt with rfl | hα
  · simp only [zero_div, zero_mul, mul_zero, div_zero, add_zero]
    linarith [(abs_nonneg _).trans (hρ (uh - v)), (abs_nonneg _).trans (hρ (u - vh))]
  set e := u - uh
  set d := u - vh
  let r : V →ₗ[ℝ] ℝ := A u - f
  have hr (w : V) : r w = A u w - f w := by
    rw [LinearMap.sub_apply, ContinuousLinearMap.coe_coe]
  replace hρ (w : V) : |r w| ≤ ρ w := (hr w).symm ▸ hρ w
  have hrv : 0 ≤ r (v - u) := by
    rw [hr, sub_nonneg]
    exact hsol
  have hre : r e ≤ ρ (uh - v) := by
    have he : e = -(uh - v) - (v - u) := by simp only [e]; abel
    rw [he, map_sub, map_neg]
    linarith [neg_le_abs (r (uh - v)), hρ (uh - v)]
  have hrd : -r d ≤ ρ d := (neg_le_abs _).trans (hρ d)
  have hAe : A e d ≤ ‖A‖ * ‖e‖ * ‖d‖ :=
    (le_abs_self _).trans (A.le_opNorm₂ e d)
  have hdis : A uh d - f d ≤ A uh e - f e := by
    have he : e = d + (vh - uh) := by simp only [e, d]; abel
    rw [he, map_add, map_add]
    linarith only [hdisc]
  have he₁ : A e e = r e - (A uh e - f e) := by
    simp only [hr, e, map_sub, sub_apply]
    ring
  have he₂ : -(A uh d - f d) = A e d - r d := by
    simp only [hr, e, map_sub, sub_apply]
    ring
  have hyoung : ‖A‖ * ‖e‖ * ‖d‖ ≤ α / 2 * ‖e‖ ^ 2 + ‖A‖ ^ 2 / (2 * α) * ‖d‖ ^ 2 := by
    have hc : ‖A‖ ^ 2 / (2 * α) * α = ‖A‖ ^ 2 / 2 := by field_simp
    nlinarith [sq_nonneg (α * ‖e‖ - ‖A‖ * ‖d‖)]
  linarith only [hcoerce e, hre, hrd, hAe, hdis, he₁, he₂, hyoung]

/-- **Falk's estimate**: for a coercive bounded form `A` with constant `α ≥ 0`, a solution `u` of
the variational inequality on `K`, a solution `u_h` of the variational inequality on a second set
`K_h` (not necessarily contained in `K`), and any `v ∈ K`, `v_h ∈ K_h`,
`(α / 2) ‖u - u_h‖² ≤ ‖A u - f‖ (‖u_h - v‖ + ‖u - v_h‖) + (‖A‖² / (2 α)) ‖u - v_h‖²`; for
`α = 0` the last term is `0` and the estimate is trivial. -/
theorem falk_obstacle_error_le (A : V →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α : ℝ}
    (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (K Kh : Set V) {u uh : V}
    (hsol : ∀ v ∈ K, f (v - u) ≤ A u (v - u))
    (hdisc : ∀ v ∈ Kh, f (v - uh) ≤ A uh (v - uh))
    {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α / 2 * ‖u - uh‖ ^ 2 ≤
      ‖A u - f‖ * (‖uh - v‖ + ‖u - vh‖) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rw [mul_add]
  exact falk_error_le_of_abs_residual_le A f hα hcoerce (ρ := fun w ↦ ‖A u - f‖ * ‖w‖)
    (fun w ↦ by
      rw [ContinuousLinearMap.coe_coe, ← sub_apply, ← Real.norm_eq_abs]
      exact (A u - f).le_opNorm w) (hsol v hv) (hdisc vh hvh)

/-- **Falk's estimate with a pivot space**: if the residual `A u - f` is represented as
`w ↦ ⟪g, J w⟫` by some `g ∈ H` through a linear map `J : V → H` into a real seminormed
inner product space, the residual terms are measured in `H`:
`(α / 2) ‖u - u_h‖² ≤ ‖g‖ (‖J (u_h - v)‖ + ‖J (u - v_h)‖) + (‖A‖² / (2 α)) ‖u - v_h‖²`,
for a coercive bounded form `A` with constant `α ≥ 0` (trivial for `α = 0`). Neither the linear
functional `f` nor `J` need be bounded. -/
theorem falk_obstacle_error_le_of_pivot {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : V →L[ℝ] StrongDual ℝ V) (f : V →ₗ[ℝ] ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (J : V →ₗ[ℝ] H) (K Kh : Set V) {u uh : V}
    {g : H} (hg : ∀ w, A u w - f w = ⟪g, J w⟫_ℝ)
    (hsol : ∀ v ∈ K, f (v - u) ≤ A u (v - u))
    (hdisc : ∀ v ∈ Kh, f (v - uh) ≤ A uh (v - uh))
    {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α / 2 * ‖u - uh‖ ^ 2 ≤
      ‖g‖ * (‖J (uh - v)‖ + ‖J (u - vh)‖) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rw [mul_add]
  exact falk_error_le_of_abs_residual_le A f hα hcoerce (ρ := fun w ↦ ‖g‖ * ‖J w‖)
    (fun w ↦ by rw [hg]; exact abs_real_inner_le_norm g (J w)) (hsol v hv) (hdisc vh hvh)

end TauCeti

namespace LinearMap

/-- **Falk's estimate in an energy seminorm.** Let `G : X → E` and `J : X → H` be linear maps from
a real vector space into real seminormed inner product spaces, and let `f` be a linear functional on
`X`, with no continuity assumed. If the residual of `u` is `⟪G u, G w⟫ - f w = ⟪g, J w⟫`, and `u`
and `u_h` satisfy their variational inequalities for the form `⟪G ·, G ·⟫` at `v` and `v_h`, then
`‖G (u - u_h)‖² ≤ 2 ‖g‖ (‖J (u_h - v)‖ + ‖J (u - v_h)‖) + ‖G (u - v_h)‖²`. The constants do not
involve any comparison between the seminorms `‖G ·‖` and `‖J ·‖`. -/
theorem falk_energy_error_le {X E H : Type*} [AddCommGroup X] [Module ℝ X]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : X →ₗ[ℝ] E) (J : X →ₗ[ℝ] H) (f : X →ₗ[ℝ] ℝ) {u uh v vh : X} {g : H}
    (hg : ∀ w, ⟪G u, G w⟫_ℝ - f w = ⟪g, J w⟫_ℝ) (hsol : f (v - u) ≤ ⟪G u, G (v - u)⟫_ℝ)
    (hdisc : f (vh - uh) ≤ ⟪G uh, G (vh - uh)⟫_ℝ) :
    ‖G (u - uh)‖ ^ 2 ≤
      2 * ‖g‖ * (‖J (uh - v)‖ + ‖J (u - vh)‖) + ‖G (u - vh)‖ ^ 2 := by
  -- Pull the seminorm of `E` back to `X`; the energy form then has coercivity constant `1` and
  -- norm at most `1`. By definition the induced seminorm of `w` is `‖G w‖`.
  let : SeminormedAddCommGroup X := .induced X E G
  let : NormedSpace ℝ X := .induced ℝ X E G
  have hnorm (w : X) : ‖w‖ = ‖G w‖ := rfl
  let A : X →L[ℝ] StrongDual ℝ X := LinearMap.mkContinuous₂
    ((innerₗ E).compl₁₂ G G) 1 fun x y ↦ by
      rw [one_mul, LinearMap.compl₁₂_apply, hnorm, hnorm]
      exact norm_inner_le_norm (𝕜 := ℝ) (G x) (G y)
  have hA (x y : X) : A x y = ⟪G x, G y⟫_ℝ := by
    simp only [A, LinearMap.mkContinuous₂_apply, LinearMap.compl₁₂_apply, innerₗ_apply_apply]
  have hA1 : ‖A‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  -- Only the competitors `v` and `v_h` are tested.
  have h := TauCeti.falk_obstacle_error_le_of_pivot A f zero_le_one
    (fun w ↦ by rw [hA, real_inner_self_eq_norm_sq, one_mul, hnorm]) J {v} {vh}
    (fun w ↦ by rw [hA, hg]) (Set.forall_mem_singleton.2 (by rwa [hA]))
    (Set.forall_mem_singleton.2 (by rwa [hA])) (Set.mem_singleton v) (Set.mem_singleton vh)
  have hA2 : ‖A‖ ^ 2 * ‖u - vh‖ ^ 2 ≤ ‖u - vh‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg A) hA1)
  rw [← hnorm, ← hnorm]
  linarith

end LinearMap
