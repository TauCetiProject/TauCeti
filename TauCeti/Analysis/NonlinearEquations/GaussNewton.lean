/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Gauss–Newton method

Let `E`, `F` be finite-dimensional real inner product spaces and `f : E → F`. The Gauss–Newton
map `gaussNewtonMap f x = x - f'(x)⁺ f(x)` replaces the inverse of the derivative in the Newton
map by the Moore–Penrose inverse `LinearMap.moorePenroseInverse`, and `gaussNewtonSeq` iterates it.
At points where `f` is differentiable, its fixed points are the solutions of the normal equations
`f'(x)* f(x) = 0`, the stationary points of `‖f‖²`.

On a convex set `D` on which the derivative `f'` is injective and satisfies the affine-covariant
condition `‖f'(x)⁺ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²`, and with the incompatibility condition
`‖f'(x)⁺ f(x⋆)‖ ≤ κ ‖x - x⋆‖` at a point `x⋆ ∈ D`, one step satisfies
`‖x₊ - x⋆‖ ≤ (ω / 2) ‖x - x⋆‖² + κ ‖x - x⋆‖`. If `x₀ ∈ D`,
`ρ = ‖x₀ - x⋆‖ < 2 (1 - κ) / ω` and `B(x⋆, ρ) ⊆ D`, the iterates stay in `D` and converge
to `x⋆` (for this, `D` need not be convex). Also, `x⋆` is the only fixed point in
`D ∩ B(x⋆, 2 (1 - κ) / ω)`. For a compatible problem, `f x⋆ = 0`, the incompatibility condition
holds with `κ = 0`, and the convergence is quadratic: `‖x_{k+1} - x⋆‖ ≤ (ω / 2) ‖x_k - x⋆‖²`
whenever `‖x₀ - x⋆‖ < 2 / ω` and `B(x⋆, ‖x₀ - x⋆‖) ⊆ D` (here too `D` need not be convex).

The one-step estimate applies the remainder estimate
`ContinuousLinearMap.norm_apply_sub_sub_le_of_affineCovariant` with `A = f'(x)⁺`, using
`f'(x)⁺ f'(x) = 1` for injective `f'(x)`.

## Main definitions

* `TauCeti.gaussNewtonMap f`: the Gauss–Newton map `x ↦ x - f'(x)⁺ f(x)`.
* `TauCeti.gaussNewtonSeq f x₀`: the Gauss–Newton iterates from `x₀`.

## Main results

* `TauCeti.gaussNewtonMap_eq_self_iff`: at a point where `f` has a derivative, the fixed-point
  condition is equivalent to the normal equations.
* `TauCeti.norm_gaussNewtonMap_sub_le`: the one-step estimate.
* `TauCeti.gaussNewtonSeq_tendsto`: local convergence.
* `TauCeti.gaussNewtonSeq_quadratic`: quadratic convergence when `f x⋆ = 0`.
* `TauCeti.eq_of_gaussNewtonMap_eq_self`: local uniqueness of the fixed point.

## References

* P. Deuflhard, A. Hohmann, *Numerical Analysis in Modern Scientific Computing: An Introduction*,
  2nd ed., Texts in Applied Mathematics 43, Springer, 2003, Section 4.3.2, (4.12)–(4.15) and
  Theorem 4.14, pp. 94–95.

The one-step estimate follows `norm_gaussNewtonStep_sub_le` of B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/NonlinearEquations/GaussNewtonAndContinuation.lean`, there with an abstract left inverse of a
globally differentiable map.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The **Gauss–Newton map** `x ↦ x - f'(x)⁺ f(x)`, with the Moore–Penrose inverse
`LinearMap.moorePenroseInverse` of the derivative. -/
noncomputable def gaussNewtonMap (f : E → F) (x : E) : E :=
  x - ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f x)

/-- The formula for one Gauss–Newton step at `x`. -/
theorem gaussNewtonMap_def (f : E → F) (x : E) :
    gaussNewtonMap f x = x - ((fderiv ℝ f x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f x) :=
  gaussNewtonMap.eq_def f x

/-- The **Gauss–Newton iterates** `x_k = G^k(x₀)` of the Gauss–Newton map `G`. -/
noncomputable def gaussNewtonSeq (f : E → F) (x₀ : E) (k : ℕ) : E :=
  (gaussNewtonMap f)^[k] x₀

/-- The Gauss–Newton iterate of index `k` is the `k`-th iterate of the Gauss–Newton map. -/
theorem gaussNewtonSeq_def (f : E → F) (x₀ : E) (k : ℕ) :
    gaussNewtonSeq f x₀ k = (gaussNewtonMap f)^[k] x₀ :=
  gaussNewtonSeq.eq_def f x₀ k

/-- The Gauss–Newton sequence starts at `x₀`. -/
@[simp] theorem gaussNewtonSeq_zero (f : E → F) (x₀ : E) : gaussNewtonSeq f x₀ 0 = x₀ := by
  simp only [gaussNewtonSeq_def, Function.iterate_zero_apply]

/-- The next Gauss–Newton iterate applies the Gauss–Newton map to the current one. -/
@[simp] theorem gaussNewtonSeq_succ (f : E → F) (x₀ : E) (k : ℕ) :
    gaussNewtonSeq f x₀ (k + 1) = gaussNewtonMap f (gaussNewtonSeq f x₀ k) := by
  simp only [gaussNewtonSeq_def, Function.iterate_succ_apply']

/-- **Fixed points of the Gauss–Newton map** (Deuflhard–Hohmann, p. 94). At a point where `f`
has derivative `f'x`, the Gauss–Newton map fixes `x` if and only if the normal equations
`f'x* f(x) = 0` hold. -/
theorem gaussNewtonMap_eq_self_iff {f : E → F} {f'x : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f'x x) :
    gaussNewtonMap f x = x ↔ ContinuousLinearMap.adjoint f'x (f x) = 0 := by
  rw [gaussNewtonMap_def, hf.fderiv, sub_eq_self, LinearMap.moorePenroseInverse_apply_eq_zero_iff,
    ContinuousLinearMap.adjoint_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]

/-- **The one-step estimate of Gauss–Newton** (Deuflhard–Hohmann, (4.15) in the proof of
Theorem 4.14). Let `D` be convex, `f` have injective derivative `f' x` at every `x ∈ D`, with
`‖f'(x)⁺ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` and `‖f'(x)⁺ f(x⋆)‖ ≤ κ ‖x - x⋆‖` on `D`, where
`x⋆ ∈ D`. Then `‖x₊ - x⋆‖ ≤ (ω / 2) ‖x - x⋆‖² + κ ‖x - x⋆‖` for the Gauss–Newton step
`x₊` from `x ∈ D`. -/
theorem norm_gaussNewtonMap_sub_le {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω κ : ℝ}
    {xStar : E} (hDc : Convex ℝ D) (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hinj : ∀ x ∈ D, Function.Injective (f' x))
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hκ : ∀ x ∈ D, ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f xStar)‖ ≤
      κ * ‖x - xStar‖)
    (hxStar : xStar ∈ D) {x : E} (hx : x ∈ D) :
    ‖gaussNewtonMap f x - xStar‖ ≤ ω / 2 * ‖x - xStar‖ ^ 2 + κ * ‖x - xStar‖ := by
  set P := LinearMap.toContinuousLinearMap
    ((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse
  have hP (v : E) : P (f' x v) = v :=
    LinearMap.congr_fun (LinearMap.moorePenroseInverse_comp_of_injective _ (hinj x hx)) v
  have key := P.norm_apply_sub_sub_le_of_affineCovariant (hDc.segment_subset hx hxStar) hf
    (fun y hy ↦ hcov x hx y hy)
  -- `x₊ - x⋆ = P (f x⋆ - f x - f'(x) (x⋆ - x)) - P (f x⋆)`
  have h1 : gaussNewtonMap f x - xStar = P (f xStar - f x - f' x (xStar - x)) - P (f xStar) := by
    rw [gaussNewtonMap_def, (hf x hx).fderiv]
    simp only [map_sub, hP]
    simp only [P, LinearMap.coe_toContinuousLinearMap']
    abel
  rw [norm_sub_rev xStar] at key
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add key (hκ x hx))

/-- With a negative constant `ω`, the affine-covariant condition forces any two points of `D` to
coincide. -/
private theorem eq_of_affineCovariant_of_neg {f' : E → E →L[ℝ] F} {D : Set E} {ω : ℝ}
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hω : ω < 0) {x y : E} (hx : x ∈ D) (hy : y ∈ D) : x = y := by
  have h := (norm_nonneg _).trans (hcov x hx y hy)
  have : ‖y - x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y - x‖]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm this (sq_nonneg _))))).symm

/-- `TauCeti.gaussNewtonSeq_tendsto` for a convex set `D` containing `x⋆`. -/
private theorem gaussNewtonSeq_tendsto_of_convex {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E}
    {ω κ : ℝ} {xStar x₀ : E} (hDc : Convex ℝ D) (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hinj : ∀ x ∈ D, Function.Injective (f' x))
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hκ : ∀ x ∈ D, ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f xStar)‖ ≤
      κ * ‖x - xStar‖)
    (hxStar : xStar ∈ D) (hx₀ : x₀ ∈ D) (hρ : ‖x₀ - xStar‖ < 2 * (1 - κ) / ω)
    (hball : ball xStar ‖x₀ - xStar‖ ⊆ D) :
    (∀ k, gaussNewtonSeq f x₀ k ∈ D) ∧
    (x₀ ≠ xStar → ∀ k, gaussNewtonSeq f x₀ (k + 1) ∈ ball xStar ‖x₀ - xStar‖) ∧
    Tendsto (gaussNewtonSeq f x₀) atTop (𝓝 xStar) := by
  have hone (x : E) (hx : x ∈ D) := norm_gaussNewtonMap_sub_le hDc hf hinj hcov hκ hxStar hx
  set ρ := ‖x₀ - xStar‖
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · -- `D` is a single point, fixed by the Gauss–Newton map
    have h0 : x₀ = xStar := eq_of_affineCovariant_of_neg hcov hω hx₀ hxStar
    have hfix : gaussNewtonMap f xStar = xStar := by simpa [sub_eq_zero] using hone xStar hxStar
    have hseq (k : ℕ) : gaussNewtonSeq f x₀ k = xStar :=
      h0 ▸ (gaussNewtonSeq_def f xStar k).trans (Function.iterate_fixed hfix k)
    refine ⟨fun k ↦ (hseq k).symm ▸ hxStar, fun h ↦ absurd h0 h, ?_⟩
    rw [show gaussNewtonSeq f x₀ = fun _ ↦ xStar from funext hseq]
    exact tendsto_const_nhds
  · simp only [div_zero] at hρ
    exact absurd hρ (norm_nonneg _).not_gt
  -- the contraction factor `θ = max ((ω / 2) ρ + κ) 0 < 1`
  set θ := max (ω / 2 * ρ + κ) 0
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hθ1 : θ < 1 := by
    rw [lt_div_iff₀ hω] at hρ
    exact max_lt (by linarith) one_pos
  have hstep (x : E) (hx : x ∈ D) (hxρ : ‖x - xStar‖ ≤ ρ) :
      ‖gaussNewtonMap f x - xStar‖ ≤ θ * ‖x - xStar‖ := by
    refine (hone x hx).trans ?_
    have h1 : ω / 2 * ‖x - xStar‖ + κ ≤ θ :=
      (by nlinarith : ω / 2 * ‖x - xStar‖ + κ ≤ ω / 2 * ρ + κ).trans (le_max_left _ _)
    nlinarith [norm_nonneg (x - xStar)]
  -- a point within `θ ^ (k + 1) ρ` of `x⋆` lies in `D`
  have hmem (k : ℕ) (y : E) (hy : ‖y - xStar‖ ≤ θ ^ (k + 1) * ρ) : y ∈ D := by
    have hρnn : 0 ≤ ρ := norm_nonneg _
    rcases hρnn.eq_or_lt with hρ0 | hρ0
    · rw [← hρ0, mul_zero, norm_le_zero_iff, sub_eq_zero] at hy
      exact hy ▸ hxStar
    · exact hball (mem_ball_iff_norm.2 (hy.trans_lt
        (mul_lt_of_lt_one_left hρ0 (pow_lt_one₀ hθ0 hθ1 k.succ_ne_zero))))
  have hseq (k : ℕ) : gaussNewtonSeq f x₀ k ∈ D ∧ ‖gaussNewtonSeq f x₀ k - xStar‖ ≤ θ ^ k * ρ := by
    induction k with
    | zero => exact ⟨hx₀, by simp [ρ]⟩
    | succ k ih =>
      have h := hstep _ ih.1 (ih.2.trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hθ0 hθ1.le)))
      have hb : ‖gaussNewtonSeq f x₀ (k + 1) - xStar‖ ≤ θ ^ (k + 1) * ρ := by
        rw [gaussNewtonSeq_succ, pow_succ]
        nlinarith [ih.2]
      exact ⟨hmem k _ hb, hb⟩
  refine ⟨fun k ↦ (hseq k).1, fun hne k ↦ ?_, ?_⟩
  · have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact mem_ball_iff_norm.2 ((hseq (k + 1)).2.trans_lt
      (mul_lt_of_lt_one_left hρ0 (pow_lt_one₀ hθ0 hθ1 k.succ_ne_zero)))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hseq k).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const ρ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The center `x⋆` lies in the ball `B(x⋆, ‖x₀ - x⋆‖)` with the point `x₀` added. -/
private theorem mem_insert_ball_norm_sub_self (x₀ xStar : E) :
    xStar ∈ insert x₀ (ball xStar ‖x₀ - xStar‖) := by
  rcases eq_or_ne x₀ xStar with h | h
  exacts [Or.inl h.symm, Or.inr (mem_ball_self (norm_pos_iff.2 (sub_ne_zero.2 h)))]

/-- **Local convergence of Gauss–Newton** (Deuflhard–Hohmann, Theorem 4.14). Under the
hypotheses of `TauCeti.norm_gaussNewtonMap_sub_le` except the convexity of `D` and `x⋆ ∈ D`, let
`x₀ ∈ D` with `ρ = ‖x₀ - x⋆‖ < 2 (1 - κ) / ω` and `B(x⋆, ρ) ⊆ D`. Then the Gauss–Newton iterates
stay in `D`, lie in `B(x⋆, ρ)` from the first step on when `x₀ ≠ x⋆`, and converge to `x⋆`. -/
theorem gaussNewtonSeq_tendsto {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω κ : ℝ}
    {xStar x₀ : E} (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hinj : ∀ x ∈ D, Function.Injective (f' x))
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hκ : ∀ x ∈ D, ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f xStar)‖ ≤
      κ * ‖x - xStar‖)
    (hx₀ : x₀ ∈ D) (hρ : ‖x₀ - xStar‖ < 2 * (1 - κ) / ω)
    (hball : ball xStar ‖x₀ - xStar‖ ⊆ D) :
    (∀ k, gaussNewtonSeq f x₀ k ∈ D) ∧
    (x₀ ≠ xStar → ∀ k, gaussNewtonSeq f x₀ (k + 1) ∈ ball xStar ‖x₀ - xStar‖) ∧
    Tendsto (gaussNewtonSeq f x₀) atTop (𝓝 xStar) := by
  set ρ := ‖x₀ - xStar‖
  -- the hypotheses hold on the convex set `D' = {x₀} ∪ B(x⋆, ρ) ⊆ D`, which contains `x⋆`
  set D' := insert x₀ (ball xStar ρ)
  have hD' : D' ⊆ D := insert_subset hx₀ hball
  have hD'c : Convex ℝ D' := convex_insert_ball (mem_closedBall_iff_norm.2 le_rfl)
  have hxStar : xStar ∈ D' := mem_insert_ball_norm_sub_self x₀ xStar
  obtain ⟨h1, h2, h3⟩ := gaussNewtonSeq_tendsto_of_convex hD'c (fun y hy ↦ hf y (hD' hy))
    (fun y hy ↦ hinj y (hD' hy)) (fun y hy z hz ↦ hcov y (hD' hy) z (hD' hz))
    (fun y hy ↦ hκ y (hD' hy)) hxStar (mem_insert _ _) hρ (subset_insert _ _)
  exact ⟨fun k ↦ hD' (h1 k), h2, h3⟩

/-- **Quadratic convergence of Gauss–Newton for compatible problems** (Deuflhard–Hohmann,
Theorem 4.14 with `κ = 0`). Let `f` have injective derivative `f' x` at every `x ∈ D`, with
`‖f'(x)⁺ (f'(y) - f'(x)) (y - x)‖ ≤ ω ‖y - x‖²` on `D`, and let `f x⋆ = 0`. If `x₀ ∈ D`,
`‖x₀ - x⋆‖ < 2 / ω` and `B(x⋆, ‖x₀ - x⋆‖) ⊆ D`, then every Gauss–Newton step satisfies
`‖x_{k+1} - x⋆‖ ≤ (ω / 2) ‖x_k - x⋆‖²`. -/
theorem gaussNewtonSeq_quadratic {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω : ℝ}
    {xStar x₀ : E} (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hinj : ∀ x ∈ D, Function.Injective (f' x))
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hzero : f xStar = 0) (hx₀ : x₀ ∈ D) (hρ : ‖x₀ - xStar‖ < 2 / ω)
    (hball : ball xStar ‖x₀ - xStar‖ ⊆ D) :
    ∀ k, ‖gaussNewtonSeq f x₀ (k + 1) - xStar‖ ≤ ω / 2 * ‖gaussNewtonSeq f x₀ k - xStar‖ ^ 2 := by
  -- work on the convex set `D' = {x₀} ∪ B(x⋆, ‖x₀ - x⋆‖) ⊆ D`, which contains `x⋆`
  set D' := insert x₀ (ball xStar ‖x₀ - xStar‖)
  have hD' : D' ⊆ D := insert_subset hx₀ hball
  have hf' (x : E) (hx : x ∈ D') := hf x (hD' hx)
  have hinj' (x : E) (hx : x ∈ D') := hinj x (hD' hx)
  have hcov' (x : E) (hx : x ∈ D') (y : E) (hy : y ∈ D') := hcov x (hD' hx) y (hD' hy)
  -- for a compatible problem the incompatibility condition holds with `κ = 0`
  have hκ (x : E) (_ : x ∈ D') :
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f xStar)‖ ≤ 0 * ‖x - xStar‖ := by
    rw [hzero, map_zero, norm_zero, zero_mul]
  have hD'k := (gaussNewtonSeq_tendsto hf' hinj' hcov' hκ (mem_insert _ _)
    (by rwa [sub_zero, mul_one]) (subset_insert _ _)).1
  intro k
  have h := norm_gaussNewtonMap_sub_le (convex_insert_ball (mem_closedBall_iff_norm.2 le_rfl))
    hf' hinj' hcov' hκ (mem_insert_ball_norm_sub_self x₀ xStar) (hD'k k)
  rwa [zero_mul, add_zero, ← gaussNewtonSeq_succ] at h

/-- **Local uniqueness of the Gauss–Newton fixed point** (Deuflhard–Hohmann, Theorem 4.14). Under
the hypotheses of `TauCeti.norm_gaussNewtonMap_sub_le`, `x⋆` is the only fixed point of the
Gauss–Newton map in `D ∩ B(x⋆, 2 (1 - κ) / ω)`. -/
theorem eq_of_gaussNewtonMap_eq_self {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} {ω κ : ℝ}
    {xStar : E} (hDc : Convex ℝ D) (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x)
    (hinj : ∀ x ∈ D, Function.Injective (f' x))
    (hcov : ∀ x ∈ D, ∀ y ∈ D,
      ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse ((f' y - f' x) (y - x))‖ ≤
        ω * ‖y - x‖ ^ 2)
    (hκ : ∀ x ∈ D, ‖((f' x : E →L[ℝ] F) : E →ₗ[ℝ] F).moorePenroseInverse (f xStar)‖ ≤
      κ * ‖x - xStar‖)
    (hxStar : xStar ∈ D) {z : E} (hz : z ∈ D) (hzb : ‖z - xStar‖ < 2 * (1 - κ) / ω)
    (hfix : gaussNewtonMap f z = z) : z = xStar := by
  have h := norm_gaussNewtonMap_sub_le hDc hf hinj hcov hκ hxStar hz
  rw [hfix] at h
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · exact eq_of_affineCovariant_of_neg hcov hω hz hxStar
  · simp only [div_zero] at hzb
    exact absurd hzb (norm_nonneg _).not_gt
  -- a nonzero error `e` would satisfy `1 ≤ (ω / 2) ‖e‖ + κ < 1`
  by_contra hne
  have he : 0 < ‖z - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [lt_div_iff₀ hω] at hzb
  nlinarith

end TauCeti
