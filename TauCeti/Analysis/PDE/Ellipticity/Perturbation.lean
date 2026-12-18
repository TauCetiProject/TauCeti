/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm

/-!
# Coefficient fields frozen off a set

Coefficients in perturbative regularity estimates are often only known to be close to an elliptic
matrix `A` on a set `s`, and are frozen at `A` off it: the field `s.piecewise a (fun _ => A)` stays
within `δ` of `A` everywhere, in operator norm of the bilinear forms
(`TauCeti.PDE.norm_matrixBilinearForm_piecewise_sub_le`).

Divergence-form equations are invariant under `a ↦ a / λ`, so perturbative estimates are
normalized by dividing the coefficients by the ellipticity constant `λ > 0`. This divides the
deviation of `a` from a frozen matrix `A` by `λ`, pointwise
(`TauCeti.PDE.norm_matrixBilinearForm_inv_smul_sub_inv_smul_le`) and in mean
(`TauCeti.PDE.setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le`): a deviation at most
`δ λ` becomes one at most `δ`, and a bound `Λ ≤ ratio · λ` on `a` becomes the bound `ratio`
(`TauCeti.PDE.norm_matrixBilinearForm_inv_smul_le_of_le_mul`).
-/

public section

namespace TauCeti

namespace PDE

open Matrix MeasureTheory

variable {X n : Type*} [Fintype n] {a : X → Matrix n n ℝ}

/-- **A coefficient field frozen off a set.** Replacing a coefficient field `a` by a matrix `A` off
a set `s` keeps its bilinear forms within `δ ≥ 0` of that of `A` everywhere, as soon as they are
within `δ` on `s`. -/
lemma norm_matrixBilinearForm_piecewise_sub_le {s : Set X} [DecidablePred (· ∈ s)]
    {A : Matrix n n ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) (x : X) :
    ‖matrixBilinearForm (s.piecewise a (fun _ => A) x) - matrixBilinearForm A‖ ≤ δ := by
  by_cases hx : x ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact ha x hx
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ hδ fun η ξ => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, sub_self, zero_apply, norm_zero]
    positivity

/-- Multiplying two coefficient matrices by `c` multiplies the operator norm of the difference of
their bilinear forms by `|c|`. -/
lemma norm_matrixBilinearForm_smul_sub_smul (c : ℝ) (A B : Matrix n n ℝ) :
    ‖matrixBilinearForm (c • A) - matrixBilinearForm (c • B)‖ =
      |c| * ‖matrixBilinearForm A - matrixBilinearForm B‖ := by
  -- The bound `‖c • T‖ ≤ |c| ‖T‖` for every `c`, tested on pairs of vectors; applied to `c⁻¹` it
  -- gives the reverse inequality.
  have key (c : ℝ) (A B : Matrix n n ℝ) :
      ‖matrixBilinearForm (c • A) - matrixBilinearForm (c • B)‖ ≤
        |c| * ‖matrixBilinearForm A - matrixBilinearForm B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound₂
      (matrixBilinearForm (c • A) - matrixBilinearForm (c • B))
      (mul_nonneg (abs_nonneg c) (ContinuousLinearMap.opNorm_nonneg _)) fun η ξ => ?_
    have h := (matrixBilinearForm A - matrixBilinearForm B).le_opNorm₂ η ξ
    simp only [FunLike.coe_sub, Pi.sub_apply, matrixBilinearForm_smul_apply, ← mul_sub,
      norm_mul, Real.norm_eq_abs] at h ⊢
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h) (abs_nonneg c)
  refine (key c A B).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]
    exact ContinuousLinearMap.opNorm_nonneg _
  have h := key c⁻¹ (c • A) (c • B)
  rwa [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, le_inv_mul_iff₀ (abs_pos.2 hc)] at h

/-- **Normalizing a deviation from a frozen matrix.** If the bilinear forms of `A` and `B` are
within `δ λ` in operator norm, with `λ > 0`, then those of `λ⁻¹ A` and `λ⁻¹ B` are within `δ`. -/
lemma norm_matrixBilinearForm_inv_smul_sub_inv_smul_le {A B : Matrix n n ℝ} {lam δ : ℝ}
    (hlam : 0 < lam) (h : ‖matrixBilinearForm A - matrixBilinearForm B‖ ≤ δ * lam) :
    ‖matrixBilinearForm (lam⁻¹ • A) - matrixBilinearForm (lam⁻¹ • B)‖ ≤ δ := by
  rwa [norm_matrixBilinearForm_smul_sub_smul, abs_of_pos (inv_pos.2 hlam), inv_mul_le_iff₀ hlam,
    mul_comm]

/-- **Normalizing a bound on a coefficient matrix.** If the bilinear form of `A` has operator norm
at most `Λ ≤ ratio · λ`, with `λ > 0`, then that of `λ⁻¹ A` has operator norm at most `ratio`. -/
lemma norm_matrixBilinearForm_inv_smul_le_of_le_mul {A : Matrix n n ℝ} {lam Lam ratio : ℝ}
    (hlam : 0 < lam) (hA : ‖matrixBilinearForm A‖ ≤ Lam) (hratio : Lam ≤ ratio * lam) :
    ‖matrixBilinearForm (lam⁻¹ • A)‖ ≤ ratio := by
  have hr : ‖matrixBilinearForm A‖ ≤ ratio * lam := hA.trans hratio
  refine ContinuousLinearMap.opNorm_le_bound₂ _
    (nonneg_of_mul_nonneg_left ((ContinuousLinearMap.opNorm_nonneg _).trans hr) hlam)
    fun η ξ => ?_
  have h := (matrixBilinearForm A).le_opNorm₂ η ξ
  rw [matrixBilinearForm_smul_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le),
    inv_mul_le_iff₀ hlam]
  calc ‖matrixBilinearForm A η ξ‖ ≤ ‖matrixBilinearForm A‖ * ‖η‖ * ‖ξ‖ := h
    _ ≤ ratio * lam * ‖η‖ * ‖ξ‖ := by gcongr
    _ = lam * (ratio * ‖η‖ * ‖ξ‖) := by ring

/-- **Normalizing a mean deviation from a frozen matrix.** If the mean over `s` of the deviation of
the bilinear forms of a coefficient field `a` from that of a matrix `A` is at most `δ λ`, with
`λ > 0`, then the mean deviation of `λ⁻¹ a` from `λ⁻¹ A` is at most `δ`. -/
lemma setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {A : Matrix n n ℝ} {lam δ : ℝ} (hlam : 0 < lam)
    (h : ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∂μ ≤ δ * lam) :
    ⨍ x in s, ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm (lam⁻¹ • A)‖ ∂μ ≤ δ := by
  simp only [Pi.smul_apply, norm_matrixBilinearForm_smul_sub_smul, abs_of_pos (inv_pos.2 hlam)]
  rwa [average_const_mul, inv_mul_le_iff₀ hlam, mul_comm]

end PDE

end TauCeti
