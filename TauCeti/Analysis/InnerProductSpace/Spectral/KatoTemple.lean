/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The Kato–Temple bound

Let `T` be a symmetric operator on a finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ`,
and let `x ≠ 0` have Rayleigh quotient `R = T.rayleighQuotient x` and residual `r = T x - R x`.
The classical residual bound, `|R - λ| ≤ ‖r‖ / ‖x‖` for some eigenvalue `λ`, is linear in the
residual. The Kato–Temple bound is quadratic: with `ε² = ‖r‖² / ‖x‖²`, if the open interval
`(a, b)` contains `R` and no eigenvalue of `T` other than `λ`, then

  `-ε² / (R - a) ≤ R - λ ≤ ε² / (b - R)`.

It rests on Temple's inequality: if no eigenvalue of `T` lies in the open interval `(α, β)`, then
`(β - R) (R - α) ≤ ε²`. Indeed the residual is orthogonal to `x`, which gives the identity
`re ⟪(T - α) x, (T - β) x⟫ = ‖r‖² + (R - α) (R - β) ‖x‖²` for every operator, and for a
symmetric operator the left side is `∑ i, (μᵢ - α) (μᵢ - β) |cᵢ|²` in an orthonormal eigenbasis,
a sum of nonnegative terms when no eigenvalue `μᵢ` lies in `(α, β)`.

For `T = diag(0, 1)` and `x = (1, 1/2)`, `R = 1/5` and `ε² = 4/25`; with `(a, b) = (-1, 1)` the
upper bound `(4/25) / (4/5) = 1/5 = R - 0` is attained, while the residual bound only gives
`|R - 0| ≤ 2/5`. The uniqueness of the eigenvalue in `(a, b)` is needed: with `(a, b) = (-1, 2)`
neither eigenvalue satisfies both inequalities.

The theorem does not use that `λ` is an eigenvalue: it holds for every `λ ∈ [a, b]` such that every
eigenvalue in `(a, b)` equals `λ`. When `(a, b)` contains an eigenvalue, that eigenvalue is the
only such `λ` in `(a, b)`.

## Main results

* `ContinuousLinearMap.re_inner_sub_smul_sub_smul`: the identity
  `re ⟪T x - α x, T x - β x⟫ = ‖T x - R x‖² + (R - α) (R - β) ‖x‖²`, for every operator.
* `ContinuousLinearMap.sq_norm_mul_sub_rayleighQuotient_mul_rayleighQuotient_sub_le`: Temple's
  inequality `‖x‖² (β - R) (R - α) ≤ ‖T x - R x‖²` when no eigenvalue lies in `(α, β)`.
* `ContinuousLinearMap.kato_temple`: the Kato–Temple bound.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Lemma 3.2 and Theorem 3.8, p. 62, for a unit vector and a Hermitian matrix; the bound is due to
  Tosio Kato and George Temple.
-/

public section

open Module.End RCLike
open scoped ComplexConjugate InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For every operator `T`, real `α, β` and vector `x` with Rayleigh quotient `R`,
`re ⟪T x - α x, T x - β x⟫ = ‖T x - R x‖² + (R - α) (R - β) ‖x‖²`: the residual `T x - R x` is
orthogonal to `x` in the real inner product. -/
theorem re_inner_sub_smul_sub_smul (T : E →L[𝕜] E) (x : E) (α β : ℝ) :
    re ⟪T x - (α : 𝕜) • x, T x - (β : 𝕜) • x⟫_𝕜 =
      ‖T x - (T.rayleighQuotient x : 𝕜) • x‖ ^ 2 +
        (T.rayleighQuotient x - α) * (T.rayleighQuotient x - β) * ‖x‖ ^ 2 := by
  set R := T.rayleighQuotient x with hRdef
  set r := T x - (R : 𝕜) • x
  -- The residual is orthogonal to `x`: `re ⟪T x, x⟫ = R ‖x‖²`.
  have hR : re ⟪T x, x⟫_𝕜 = R * ‖x‖ ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [hRdef, rayleighQuotient, reApplyInnerSelf_apply, div_mul_cancel₀ _ (by positivity)]
  have hr : re ⟪r, x⟫_𝕜 = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_ofReal, map_sub, re_ofReal_mul, hR,
      inner_self_eq_norm_sq, sub_self]
  have hxr : re ⟪x, r⟫_𝕜 = 0 := by rw [← inner_re_symm, hr]
  have hTx (γ : ℝ) : T x - (γ : 𝕜) • x = r + ((R - γ : ℝ) : 𝕜) • x := by
    simp only [r, ofReal_sub, sub_smul]
    abel
  rw [hTx α, hTx β]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_add,
    conj_ofReal, re_ofReal_mul, hr, hxr, inner_self_eq_norm_sq, mul_zero, add_zero]
  ring

variable [FiniteDimensional 𝕜 E]

/-- **Temple's inequality.** Let `T` be symmetric and `α ≤ β` such that no eigenvalue of `T` lies
in the open interval `(α, β)`. Then for every `x`, with `R` its Rayleigh quotient,
`‖x‖² (β - R) (R - α) ≤ ‖T x - R x‖²`. -/
theorem sq_norm_mul_sub_rayleighQuotient_mul_rayleighQuotient_sub_le (T : E →L[𝕜] E)
    (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ μ : ℝ, HasEigenvalue (T : E →ₗ[𝕜] E) (μ : 𝕜) → μ ∉ Set.Ioo α β) (x : E) :
    ‖x‖ ^ 2 * ((β - T.rayleighQuotient x) * (T.rayleighQuotient x - α)) ≤
      ‖T x - (T.rayleighQuotient x : 𝕜) • x‖ ^ 2 := by
  -- In an orthonormal eigenbasis, `re ⟪T x - α x, T x - β x⟫` is a sum of the nonnegative terms
  -- `(μᵢ - α) (μᵢ - β) ‖⟪bᵢ, x⟫‖²`.
  set b := hT.eigenvectorBasis rfl
  set μ := hT.eigenvalues rfl
  have hcoord (γ : ℝ) (i : Fin (Module.finrank 𝕜 E)) :
      ⟪b i, T x - (γ : 𝕜) • x⟫_𝕜 = ((μ i - γ : ℝ) : 𝕜) * ⟪b i, x⟫_𝕜 := by
    rw [inner_sub_right, inner_smul_right, ← coe_coe, ← hT, hT.apply_eigenvectorBasis,
      inner_smul_left, conj_ofReal, ofReal_sub, sub_mul]
  have hnonneg : 0 ≤ re ⟪T x - (α : 𝕜) • x, T x - (β : 𝕜) • x⟫_𝕜 := by
    rw [← b.sum_inner_mul_inner, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq (p q : ℝ) (z : 𝕜) :
        conj ((p : 𝕜) * z) * ((q : 𝕜) * z) = ((p * q * ‖z‖ ^ 2 : ℝ) : 𝕜) := by
      rw [map_mul, conj_ofReal, ofReal_mul, ofReal_mul, ofReal_pow, ← RCLike.conj_mul]
      ring
    rw [← inner_conj_symm, hcoord, hcoord, hsq, ofReal_re]
    have hμ : μ i ∉ Set.Ioo α β := h _ (hT.hasEigenvalue_eigenvalues rfl i)
    have : 0 ≤ (μ i - α) * (μ i - β) := by
      rcases le_or_gt (μ i) α with h₁ | h₁
      · nlinarith
      · have : β ≤ μ i := not_lt.1 fun h₂ ↦ hμ ⟨h₁, h₂⟩
        nlinarith
    exact mul_nonneg this (sq_nonneg _)
  rw [re_inner_sub_smul_sub_smul] at hnonneg
  linarith

/-- **The Kato–Temple bound.** Let `T` be symmetric, `x ≠ 0` with Rayleigh quotient `R` and
`ε² = ‖T x - R x‖² / ‖x‖²`, and let `a < R < b`. If `λ ∈ [a, b]` and every eigenvalue of `T` in
`(a, b)` equals `λ`, then `-ε² / (R - a) ≤ R - λ ≤ ε² / (b - R)`. In particular this holds when
`λ` is the only eigenvalue of `T` in `(a, b)` (Saad, Lemma 3.2 and Theorem 3.8). -/
theorem kato_temple (T : E →L[𝕜] E) (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {x : E} (hx : x ≠ 0)
    {a b lam : ℝ} (ha : a < T.rayleighQuotient x) (hb : T.rayleighQuotient x < b)
    (hlam : lam ∈ Set.Icc a b)
    (huniq : ∀ μ : ℝ, HasEigenvalue (T : E →ₗ[𝕜] E) (μ : 𝕜) → μ ∈ Set.Ioo a b → μ = lam) :
    -(‖T x - (T.rayleighQuotient x : 𝕜) • x‖ ^ 2 / ‖x‖ ^ 2) / (T.rayleighQuotient x - a) ≤
        T.rayleighQuotient x - lam ∧
      T.rayleighQuotient x - lam ≤
        ‖T x - (T.rayleighQuotient x : 𝕜) • x‖ ^ 2 / ‖x‖ ^ 2 / (b - T.rayleighQuotient x) := by
  set R := T.rayleighQuotient x
  set ε2 := ‖T x - (R : 𝕜) • x‖ ^ 2 / ‖x‖ ^ 2
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  have hε2 : 0 ≤ ε2 := by positivity
  -- Temple's inequality, divided by `‖x‖²`.
  have temple {α β : ℝ} (hαβ : α ≤ β)
      (h : ∀ μ : ℝ, HasEigenvalue (T : E →ₗ[𝕜] E) (μ : 𝕜) → μ ∉ Set.Ioo α β) :
      (β - R) * (R - α) ≤ ε2 := by
    rw [le_div_iff₀ hx2, mul_comm]
    exact T.sq_norm_mul_sub_rayleighQuotient_mul_rayleighQuotient_sub_le hT hαβ h x
  rcases le_or_gt lam R with hlR | hlR
  · -- No eigenvalue lies in `(λ, b)`, so `(b - R) (R - λ) ≤ ε²`.
    have h := temple (hlR.trans hb.le) fun μ hμ hμI ↦
      hμI.1.ne' (huniq μ hμ ⟨hlam.1.trans_lt hμI.1, hμI.2⟩)
    refine ⟨(div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε2) (sub_pos.2 ha).le).trans
      (sub_nonneg.2 hlR), ?_⟩
    rw [le_div_iff₀ (sub_pos.2 hb)]
    linarith
  · -- No eigenvalue lies in `(a, λ)`, so `(λ - R) (R - a) ≤ ε²`.
    have h := temple hlam.1 fun μ hμ hμI ↦
      hμI.2.ne (huniq μ hμ ⟨hμI.1, hμI.2.trans_le hlam.2⟩)
    refine ⟨?_, (sub_neg.2 hlR).le.trans (div_nonneg hε2 (sub_pos.2 hb).le)⟩
    rw [neg_div, neg_le, neg_sub, le_div_iff₀ (sub_pos.2 ha)]
    linarith [mul_comm (lam - R) (R - a)]

end ContinuousLinearMap
