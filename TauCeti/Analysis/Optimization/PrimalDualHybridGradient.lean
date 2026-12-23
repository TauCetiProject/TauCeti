/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# The primal–dual hybrid gradient method

Let `X` and `Y` be real Hilbert spaces, `K : X →L[ℝ] Y` a bounded linear map, `g : X → EReal`
closed proper convex and `f : Y → EReal`. The problem `min_x g x + f (K x)` has the saddle
formulation `min_x max_y L(x, y)` with the *saddle function*
`L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` (`TauCeti.saddleLagrangian`), where `f⋆` is the
Legendre–Fenchel conjugate for the inner product.

The *primal–dual hybrid gradient method* (PDHG, also called the Chambolle–Pock algorithm) with
step sizes `τ, σ > 0` alternates a proximal step in each variable, the dual one at an
extrapolated primal point (`TauCeti.pdhgStep`):
`x⁺ = prox(τ g)(x - τ K* y)` and `y⁺ = prox(σ f⋆)(y + σ K (2 x⁺ - x))`.

Each step is a proximal-point step for the monotone operator of the saddle problem, in the metric
of the quadratic form `‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫` on `X × Y` (`TauCeti.pdhgNormSq`),
which is nonnegative when `τ σ ‖K‖² ≤ 1`. Concretely, for every `(x, y)` with `g x` and `f⋆ y`
finite, one step from `z` to `z⁺` satisfies
`L(x⁺, y) + (‖z⁺ - (x, y)‖² + ‖z⁺ - z‖²) / 2 ≤ L(x, y⁺) + ‖z - (x, y)‖² / 2` in this metric
(`TauCeti.saddleLagrangian_pdhgStep_add_le`). Summing it along the run and using convexity of
`g` and `f⋆` gives the *ergodic gap bound* (`TauCeti.pdhg_gap_le`): if `τ σ ‖K‖² ≤ 1`, the
averages `Xₖ`, `Yₖ` of the iterates `1, …, k` satisfy
`L(Xₖ, y) ≤ L(x, Yₖ) + (‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ) / k`.

Only the conjugate `f⋆` enters the method, so `f` is only asked to be finite somewhere; together
with the finiteness of `f⋆ y` this makes `f⋆` closed proper convex
(`TauCeti.closedProperConvex_fenchelConjugate_innerₗ`).

## Main definitions

* `TauCeti.saddleLagrangian K f g x y`: the saddle function `⟪y, K x⟫ + g x - f⋆ y`.
* `TauCeti.pdhgNormSq K τ σ z`: the quadratic form `‖z.1‖² / τ + ‖z.2‖² / σ - 2 ⟪z.2, K z.1⟫`.
* `TauCeti.pdhgStep K f g τ σ`: one step of the method.
* `TauCeti.pdhgSeq K f g τ σ z₀`: its iterates from `z₀`.

## Main results

* `TauCeti.pdhgNormSq_nonneg`: the quadratic form is nonnegative when `τ σ ‖K‖² ≤ 1`.
* `TauCeti.saddleLagrangian_pdhgStep_add_le`: the one-step inequality.
* `TauCeti.pdhg_gap_le`: the ergodic gap bound.

## References

* A. Chambolle and T. Pock, A first-order primal-dual algorithm for convex problems with
  applications to imaging, *J. Math. Imaging Vision* 40 (2011), 120–145.
* A. Chambolle and T. Pock, An introduction to continuous optimization for imaging, *Acta
  Numerica* 25 (2016), 161–319: (3.12), Algorithm 6, p. 212, and Theorem 5.1, pp. 213–214.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

section InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

/-- The *saddle function* `L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` of the problem
`min_x g x + f (K x)`, with `f⋆` the Legendre–Fenchel conjugate of `f` for the inner product of
`Y` (Chambolle–Pock (3.12)). -/
noncomputable def saddleLagrangian (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X)
    (y : Y) : EReal :=
  ((⟪y, K x⟫ : ℝ) : EReal) + g x + -fenchelConjugate (innerₗ Y) f y

/-- The defining formula of the saddle function. -/
theorem saddleLagrangian_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X) (y : Y) :
    saddleLagrangian K f g x y =
      ((⟪y, K x⟫ : ℝ) : EReal) + g x + -fenchelConjugate (innerₗ Y) f y := (rfl)

/-- The quadratic form `‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫` of `z = (a, b)`: the squared norm of
the metric in which the primal–dual hybrid gradient method is a proximal-point method
(Chambolle–Pock (5.7)). It is nonnegative when `τ σ ‖K‖² ≤ 1` (`TauCeti.pdhgNormSq_nonneg`). -/
noncomputable def pdhgNormSq (K : X →L[ℝ] Y) (τ σ : ℝ) (z : X × Y) : ℝ :=
  ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ - 2 * ⟪z.2, K z.1⟫

/-- The defining formula of the primal–dual quadratic form. -/
theorem pdhgNormSq_def (K : X →L[ℝ] Y) (τ σ : ℝ) (z : X × Y) :
    pdhgNormSq K τ σ z = ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ - 2 * ⟪z.2, K z.1⟫ := (rfl)

variable {K : X →L[ℝ] Y} {τ σ : ℝ}

/-- The quadratic form of the primal–dual metric is nonnegative when `τ σ ‖K‖² ≤ 1`, since
`2 |⟪b, K a⟫| ≤ 2 ‖K‖ ‖a‖ ‖b‖ ≤ ‖a‖² / τ + ‖b‖² / σ`. -/
theorem pdhgNormSq_nonneg (hτ : 0 < τ) (hσ : 0 < σ) (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z : X × Y) :
    0 ≤ pdhgNormSq K τ σ z := by
  have hinner : ⟪z.2, K z.1⟫ ≤ ‖z.2‖ * (‖K‖ * ‖z.1‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
  have hdiv : ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ =
      (σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2) / (τ * σ) := by
    field_simp
  -- `σ a² + τ b² - 2 τ σ ‖K‖ a b = σ (a - τ ‖K‖ b)² + τ b² (1 - τ σ ‖K‖²)`.
  have hkey : 2 * (‖z.2‖ * (‖K‖ * ‖z.1‖)) * (τ * σ) ≤ σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2 := by
    nlinarith [mul_nonneg hσ.le (sq_nonneg (‖z.1‖ - τ * ‖K‖ * ‖z.2‖)),
      mul_nonneg (mul_nonneg hτ.le (sq_nonneg ‖z.2‖)) (sub_nonneg.2 hK)]
  rw [pdhgNormSq_def, hdiv, sub_nonneg]
  calc 2 * ⟪z.2, K z.1⟫ ≤ 2 * (‖z.2‖ * (‖K‖ * ‖z.1‖)) := by linarith
    _ ≤ (σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2) / (τ * σ) := by
      rw [le_div_iff₀ (mul_pos hτ hσ)]
      exact hkey

/-- When `τ σ ‖K‖² ≤ 1`, the primal–dual quadratic form is at most twice the diagonal one. -/
private theorem pdhgNormSq_le (hτ : 0 < τ) (hσ : 0 < σ) (hK : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (z : X × Y) : pdhgNormSq K τ σ z ≤ 2 * (‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ) := by
  have h := pdhgNormSq_nonneg hτ hσ hK (z.1, -z.2)
  simp only [pdhgNormSq_def, norm_neg, inner_neg_left] at h ⊢
  linarith

end InnerProductSpace

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of the *primal–dual hybrid gradient method* (Chambolle–Pock, Algorithm 6): from
`z = (x, y)`, the primal proximal step `x⁺ = prox(τ g)(x - τ K* y)` followed by the dual proximal
step `y⁺ = prox(σ f⋆)(y + σ K (2 x⁺ - x))` at the extrapolated point `2 x⁺ - x`. -/
noncomputable def pdhgStep (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (τ σ : ℝ)
    (z : X × Y) : X × Y :=
  (prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2),
    prox (fenchelConjugate (innerₗ Y) f) σ
      (z.2 + σ • K ((2 : ℝ) • prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2) - z.1)))

/-- The iterates of the primal–dual hybrid gradient method from `z₀`. -/
noncomputable def pdhgSeq (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (τ σ : ℝ)
    (z₀ : X × Y) (k : ℕ) : X × Y :=
  (pdhgStep K f g τ σ)^[k] z₀

variable {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal} {τ σ : ℝ}

/-- The primal part of a step is the proximal point `prox(τ g)(x - τ K* y)`. -/
@[simp]
theorem pdhgStep_fst (z : X × Y) :
    (pdhgStep K f g τ σ z).1 = prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2) := (rfl)

/-- The dual part of a step is the proximal point `prox(σ f⋆)(y + σ K (2 x⁺ - x))`. -/
@[simp]
theorem pdhgStep_snd (z : X × Y) :
    (pdhgStep K f g τ σ z).2 = prox (fenchelConjugate (innerₗ Y) f) σ
      (z.2 + σ • K ((2 : ℝ) • (pdhgStep K f g τ σ z).1 - z.1)) := (rfl)

/-- The run starts at `z₀`. -/
@[simp]
theorem pdhgSeq_zero (z₀ : X × Y) : pdhgSeq K f g τ σ z₀ 0 = z₀ := (rfl)

/-- Each iterate is one step from the previous one. -/
theorem pdhgSeq_succ (z₀ : X × Y) (k : ℕ) :
    pdhgSeq K f g τ σ z₀ (k + 1) = pdhgStep K f g τ σ (pdhgSeq K f g τ σ z₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- The one-step inequality of the primal–dual hybrid gradient method, between real
representatives: the gap `L(x⁺, y) - L(x, y⁺)` plus half the primal–dual quadratic form of
`z⁺ - (x, y)` and of `z⁺ - z` is at most half the quadratic form of `z - (x, y)`. -/
private theorem pdhgStep_toReal_le (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    (z : X × Y) {x : X} (hx : g x ≠ ⊤) {y : Y} (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    (g (pdhgStep K f g τ σ z).1).toReal + ⟪y, K (pdhgStep K f g τ σ z).1⟫ -
        (fenchelConjugate (innerₗ Y) f y).toReal -
        ((g x).toReal + ⟪(pdhgStep K f g τ σ z).2, K x⟫ -
          (fenchelConjugate (innerₗ Y) f (pdhgStep K f g τ σ z).2).toReal) +
        (pdhgNormSq K τ σ (pdhgStep K f g τ σ z - (x, y)) +
          pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z)) / 2 ≤
      pdhgNormSq K τ σ (z - (x, y)) / 2 := by
  set h := fenchelConjugate (innerₗ Y) f
  obtain ⟨x₀, y₀⟩ := z
  set x₁ := prox g τ (x₀ - τ • ContinuousLinearMap.adjoint K y₀) with hx₁
  set y₁ := prox h σ (y₀ + σ • K ((2 : ℝ) • x₁ - x₀)) with hy₁
  have hz : pdhgStep K f g τ σ (x₀, y₀) = (x₁, y₁) := Prod.ext (pdhgStep_fst _) (pdhgStep_snd _)
  -- The proximal inequalities of the primal and of the dual step.
  have hA := apply_prox_add_smul_add_le hg hτ x₀ (-ContinuousLinearMap.adjoint K y₀) x
  rw [smul_neg, ← sub_eq_add_neg, ← hx₁] at hA
  have hB := apply_prox_add_smul_add_le hf hσ y₀ (K ((2 : ℝ) • x₁ - x₀)) y
  rw [← hy₁] at hB
  rw [← EReal.coe_toReal (apply_prox_ne_top hg hτ _) (hg.ne_bot _), ← hx₁,
    ← EReal.coe_toReal hx (hg.ne_bot x), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hA
  rw [← EReal.coe_toReal (apply_prox_ne_top hf hσ _) (hf.ne_bot _), ← hy₁,
    ← EReal.coe_toReal hy (hf.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hB
  -- Expand every inner product into the pairings `⟪yᵢ, K xⱼ⟫` and combine.
  rw [inner_neg_right, real_inner_comm, ContinuousLinearMap.adjoint_inner_left] at hA
  rw [hz]
  simp only [pdhgNormSq_def, Prod.mk_sub_mk, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_right] at hA hB ⊢
  rw [norm_sub_rev x x₁, norm_sub_rev x x₀] at hA
  rw [norm_sub_rev y y₁, norm_sub_rev y y₀] at hB
  linear_combination hA + hB

/-- **The one-step inequality of the primal–dual hybrid gradient method.** Let `g` be closed
proper convex, `f` finite somewhere, `τ, σ > 0`, and `(x, y)` with `g x` and `f⋆ y` finite. One
step from `z` to `z⁺ = pdhgStep K f g τ σ z` satisfies, with `‖·‖²_M` the quadratic form
`TauCeti.pdhgNormSq K τ σ`,
`L(x⁺, y) + (‖z⁺ - (x, y)‖²_M + ‖z⁺ - z‖²_M) / 2 ≤ L(x, y⁺) + ‖z - (x, y)‖²_M / 2`.
This is the proximal-point inequality of the method in the primal–dual metric
(Chambolle–Pock, proof of Theorem 5.1). -/
theorem saddleLagrangian_pdhgStep_add_le (hg : ClosedProperConvex g) {v : Y} (hf : f v ≠ ⊤)
    (hτ : 0 < τ) (hσ : 0 < σ) (z : X × Y) {x : X} (hx : g x ≠ ⊤) {y : Y}
    (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    saddleLagrangian K f g (pdhgStep K f g τ σ z).1 y +
        (((pdhgNormSq K τ σ (pdhgStep K f g τ σ z - (x, y)) +
          pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z)) / 2 : ℝ) : EReal) ≤
      saddleLagrangian K f g x (pdhgStep K f g τ σ z).2 +
        ((pdhgNormSq K τ σ (z - (x, y)) / 2 : ℝ) : EReal) := by
  have hf' := closedProperConvex_fenchelConjugate_innerₗ hf hy
  have h := pdhgStep_toReal_le (K := K) hg hf' hτ hσ z hx hy
  have h₁ : g (pdhgStep K f g τ σ z).1 ≠ ⊤ := pdhgStep_fst z ▸ apply_prox_ne_top hg hτ _
  have h₂ : fenchelConjugate (innerₗ Y) f (pdhgStep K f g τ σ z).2 ≠ ⊤ :=
    pdhgStep_snd z ▸ apply_prox_ne_top hf' hσ _
  rw [saddleLagrangian_def, saddleLagrangian_def, ← EReal.coe_toReal h₁ (hg.ne_bot _),
    ← EReal.coe_toReal hx (hg.ne_bot x), ← EReal.coe_toReal hy (hf'.ne_bot y),
    ← EReal.coe_toReal h₂ (hf'.ne_bot _)]
  norm_cast
  linarith

/-- **Jensen's inequality for averages of extended-real convex functions.** If `φ` has convex
real epigraph and never takes the value `⊥`, and `φ` is finite at the points `p i` for
`i = 1, …, k`, then `φ` is finite at their average and its value there is at most the average
of the values. -/
private theorem toReal_apply_average_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hφ : Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2}) (hbot : ∀ q, φ q ≠ ⊥)
    {k : ℕ} (hk : 0 < k) {p : ℕ → E} (hp : ∀ i ∈ Icc 1 k, φ (p i) ≠ ⊤) :
    φ ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, p i) ≠ ⊤ ∧
      (φ ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, p i)).toReal ≤
        (k : ℝ)⁻¹ * ∑ i ∈ Icc 1 k, (φ (p i)).toReal := by
  have hconv := convexOn_toReal hφ hbot
  have hw₀ : ∀ i ∈ Icc 1 k, (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw₁ : ∑ _i ∈ Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne')]
  rw [smul_sum, mul_sum]
  exact ⟨hconv.1.sum_mem hw₀ hw₁ hp, by
    simpa only [smul_eq_mul] using hconv.map_sum_le hw₀ hw₁ hp⟩

/-- Along a run with `τ σ ‖K‖² ≤ 1`, the real gaps `L(xᵢ, y) - L(x, yᵢ)` of the iterates
`1, …, k` sum to at most `‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ`: the one-step inequalities telescope,
and the quadratic form is nonnegative and at most twice the diagonal one. -/
private theorem sum_pdhgSeq_toReal_le (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y) (k : ℕ) {x : X} (hx : g x ≠ ⊤) {y : Y}
    (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    ∑ i ∈ Icc 1 k, ((g (pdhgSeq K f g τ σ z₀ i).1).toReal + ⟪y, K (pdhgSeq K f g τ σ z₀ i).1⟫ -
        (fenchelConjugate (innerₗ Y) f y).toReal -
        ((g x).toReal + ⟪(pdhgSeq K f g τ σ z₀ i).2, K x⟫ -
          (fenchelConjugate (innerₗ Y) f (pdhgSeq K f g τ σ z₀ i).2).toReal)) ≤
      ‖x - z₀.1‖ ^ 2 / τ + ‖y - z₀.2‖ ^ 2 / σ := by
  set z := pdhgSeq K f g τ σ z₀
  set N : ℕ → ℝ := fun i ↦ pdhgNormSq K τ σ (z i - (x, y)) / 2 with hN
  have hsum (n : ℕ) : ∑ i ∈ Icc 1 n, ((g (z i).1).toReal + ⟪y, K (z i).1⟫ -
      (fenchelConjugate (innerₗ Y) f y).toReal - ((g x).toReal + ⟪(z i).2, K x⟫ -
        (fenchelConjugate (innerₗ Y) f (z i).2).toReal)) + N n ≤ N 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := pdhgStep_toReal_le (K := K) hg hf hτ hσ (z n) hx hy
      have hpos := pdhgNormSq_nonneg hτ hσ hK (pdhgStep K f g τ σ (z n) - z n)
      rw [sum_Icc_succ_top (Nat.le_add_left 1 n)]
      simp only [hN, z, pdhgSeq_succ] at hstep ih ⊢
      linarith
  have hNk : 0 ≤ N k := div_nonneg (pdhgNormSq_nonneg hτ hσ hK _) zero_le_two
  have hN0 := pdhgNormSq_le hτ hσ hK (z₀ - (x, y))
  simp only [hN, z, pdhgSeq_zero, Prod.fst_sub, Prod.snd_sub, norm_sub_rev z₀.1,
    norm_sub_rev z₀.2] at hN0 hsum hNk ⊢
  linarith [hsum k]

/-- **The ergodic gap bound of the primal–dual hybrid gradient method** (Chambolle–Pock,
Theorem 5.1, (5.10), with `h = 0`). Let `g` be closed proper convex, `f` finite somewhere,
`τ, σ > 0` with `τ σ ‖K‖² ≤ 1`, and `k ≥ 1`. For every `(x, y)` with `g x` and `f⋆ y` finite, the
averages `Xₖ`, `Yₖ` of the iterates `1, …, k` from `z₀ = (x⁰, y⁰)` satisfy
`L(Xₖ, y) ≤ L(x, Yₖ) + (‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ) / k`.
A closed proper convex `f` is finite somewhere by `TauCeti.ClosedProperConvex.exists_ne_top`. -/
theorem pdhg_gap_le (hg : ClosedProperConvex g) {v : Y} (hf : f v ≠ ⊤) (hτ : 0 < τ)
    (hσ : 0 < σ) (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y) {k : ℕ} (hk : 0 < k) {x : X}
    (hx : g x ≠ ⊤) {y : Y} (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    saddleLagrangian K f g ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, (pdhgSeq K f g τ σ z₀ i).1) y ≤
      saddleLagrangian K f g x ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, (pdhgSeq K f g τ σ z₀ i).2) +
        (((‖x - z₀.1‖ ^ 2 / τ + ‖y - z₀.2‖ ^ 2 / σ) / k : ℝ) : EReal) := by
  have hf' := closedProperConvex_fenchelConjugate_innerₗ hf hy
  have hbound := sum_pdhgSeq_toReal_le (K := K) hg hf' hτ hσ hK z₀ k hx hy
  rw [saddleLagrangian_def, saddleLagrangian_def]
  set h := fenchelConjugate (innerₗ Y) f
  set z := pdhgSeq K f g τ σ z₀
  -- The iterates `i ≥ 1` are proximal points, where `g` and `f⋆` are finite.
  have hgi : ∀ i ∈ Icc 1 k, g (z i).1 ≠ ⊤ := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hi).1
    simpa only [z, pdhgSeq_succ, pdhgStep_fst] using apply_prox_ne_top hg hτ _
  have hhi : ∀ i ∈ Icc 1 k, h (z i).2 ≠ ⊤ := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hi).1
    simpa only [z, pdhgSeq_succ, pdhgStep_snd] using apply_prox_ne_top hf' hσ _
  -- By convexity, `g` and `f⋆` are finite at the averages and below the averaged values.
  obtain ⟨hgX, hgXle⟩ := toReal_apply_average_le hg.convex_epigraph hg.ne_bot hk hgi
  obtain ⟨hhY, hhYle⟩ := toReal_apply_average_le hf'.convex_epigraph hf'.ne_bot hk hhi
  rw [← EReal.coe_toReal hgX (hg.ne_bot _), ← EReal.coe_toReal hx (hg.ne_bot x),
    ← EReal.coe_toReal hy (hf'.ne_bot y), ← EReal.coe_toReal hhY (hf'.ne_bot _)]
  norm_cast
  -- Average the real gaps; the pairings with `K` are linear in the averaged variable.
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have havg : (k : ℝ)⁻¹ * _ ≤ _ / k := (inv_mul_eq_div _ _).trans_le
    (div_le_div_of_nonneg_right hbound hk'.le)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_sub, mul_add, ← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at havg
  simp only [map_smul, map_sum, real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum, mul_sum] at havg hgXle hhYle ⊢
  linarith

end Hilbert

end TauCeti
