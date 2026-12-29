/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.PDE.Ellipticity.Basic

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
`δ λ` becomes one at most `δ`. A frozen matrix uniformly elliptic with constants `λ, Λ`, with
`Λ ≤ ratio · λ`, and within `δ λ` of `a` in mean becomes one uniformly elliptic with constants
`1, ratio` and within `δ` of `λ⁻¹ a` in mean
(`TauCeti.PDE.uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul`).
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

/-- **Normalizing a deviation from a frozen matrix.** If the bilinear forms of `A` and `B` are
within `δ λ` in operator norm, with `λ > 0`, then those of `λ⁻¹ A` and `λ⁻¹ B` are within `δ`. -/
lemma norm_matrixBilinearForm_inv_smul_sub_inv_smul_le {A B : Matrix n n ℝ} {lam δ : ℝ}
    (hlam : 0 < lam) (h : ‖matrixBilinearForm A - matrixBilinearForm B‖ ≤ δ * lam) :
    ‖matrixBilinearForm (lam⁻¹ • A) - matrixBilinearForm (lam⁻¹ • B)‖ ≤ δ := by
  rw [← matrixBilinearForm_sub, ← smul_sub]
  rw [← matrixBilinearForm_sub] at h
  exact norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam h

/-- **Normalizing a mean deviation from a frozen matrix.** If the mean over `s` of the deviation of
the bilinear forms of a coefficient field `a` from that of a matrix `A` is at most `δ λ`, with
`λ > 0`, then the mean deviation of `λ⁻¹ a` from `λ⁻¹ A` is at most `δ`. -/
lemma setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {A : Matrix n n ℝ} {lam δ : ℝ} (hlam : 0 < lam)
    (h : ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∂μ ≤ δ * lam) :
    ⨍ x in s, ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm (lam⁻¹ • A)‖ ∂μ ≤ δ := by
  simp only [Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub, norm_matrixBilinearForm_smul,
    abs_of_pos (inv_pos.2 hlam)] at h ⊢
  rwa [average_const_mul, inv_mul_le_iff₀ hlam, mul_comm]

/-- **Normalizing a frozen matrix.** If a matrix `A` is uniformly elliptic on `Ω` with constants
`λ, Λ`, where `Λ ≤ ratio · λ`, and the mean over `s` of the deviation of a coefficient field `a`
from `A` is at most `δ λ`, then `λ⁻¹ A` is uniformly elliptic on `Ω` with constants `1, ratio`,
and the mean deviation of `λ⁻¹ a` from it is at most `δ`. -/
lemma uniformlyEllipticOn_inv_smul_and_setAverage_le_of_le_mul [DecidableEq n] {Y : Type*}
    [MeasurableSpace X] {μ : Measure X} {s : Set X} {Ω : Set Y} {A : Matrix n n ℝ}
    {lam Lam ratio δ : ℝ}
    (hratio : Lam ≤ ratio * lam)
    (hA : UniformlyEllipticOn Ω (fun _ => A) lam Lam ∧
      ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∂μ ≤ δ * lam) :
    UniformlyEllipticOn Ω (fun _ => lam⁻¹ • A) 1 ratio ∧
      ⨍ x in s, ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm (lam⁻¹ • A)‖ ∂μ ≤ δ :=
  ⟨hA.1.inv_smul_of_le_mul hratio,
    setAverage_norm_matrixBilinearForm_inv_smul_sub_inv_smul_le hA.1.pos hA.2⟩

end PDE

end TauCeti
