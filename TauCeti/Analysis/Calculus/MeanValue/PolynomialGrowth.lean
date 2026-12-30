/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial growth from a polynomial bound on the derivative

If a differentiable function `f` on a normed space has derivative bounded by `C (1 + ‖x‖) ^ m`,
then `f` itself is bounded by `(‖f 0‖ + C) (1 + ‖x‖) ^ (m + 1)`
(`Differentiable.norm_le_mul_one_add_norm_pow_succ`). This is the mean value inequality on the
ball of radius `‖x‖`, on which the derivative is bounded by `C (1 + ‖x‖) ^ m`. Applied to the
derivative, a polynomial bound on the second derivative bounds the first one
(`Differentiable.norm_fderiv_le_mul_one_add_norm_pow_succ`), and composing with a function of
bounded derivative keeps the degree `m + 1`
(`Differentiable.norm_comp_le_mul_one_add_norm_pow_succ`). Polynomial bounds of degrees `m` and
`n` multiply to one of degree `m + n` (`TauCeti.norm_mul_le_mul_one_add_norm_pow_add`), a
displacement `y - a` has a bound of degree `1` (`TauCeti.norm_sub_le_one_add_norm_mul`), and
polynomial weights pull back along continuous linear maps
(`ContinuousLinearMap.one_add_norm_apply_pow_le`). Together these bound the derivative of a product
`x ↦ f (π x) * g (ρ x)` (`Differentiable.exists_norm_fderiv_mul_comp_le`).

For a function on the half-line `[0, ∞)`, whose derivative at `0` is one-sided, the same argument
bounds the increments (`TauCeti.norm_sub_le_of_norm_hasDerivWithinAt_Ici_le`) and the values
(`TauCeti.norm_le_of_norm_hasDerivWithinAt_Ici_le`).

## Main results

* `Differentiable.norm_le_mul_one_add_norm_pow_succ`: a polynomial bound of degree `m` on the
  derivative gives a polynomial bound of degree `m + 1` on the function.
* `Differentiable.norm_fderiv_le_mul_one_add_norm_pow_succ`: a polynomial bound of degree `m` on
  the second derivative gives a polynomial bound of degree `m + 1` on the derivative.
* `Differentiable.norm_comp_le_mul_one_add_norm_pow_succ`: a polynomial bound of degree `m` on the
  derivative of `g` and a bound on the derivative of `φ` give a polynomial bound of degree `m + 1`
  on `φ ∘ g`.
* `TauCeti.norm_mul_le_mul_one_add_norm_pow_add`: the product of functions with polynomial bounds
  of degrees `m` and `n` has a polynomial bound of degree `m + n`.
* `TauCeti.norm_sub_le_one_add_norm_mul`: `‖y - a‖ ≤ (1 + ‖a‖) (1 + ‖y‖) ^ 1`.
* `ContinuousLinearMap.one_add_norm_apply_pow_le`: `(1 + ‖T x‖) ^ N ≤ (1 + ‖T‖) ^ N (1 + ‖x‖) ^ N`.
* `Differentiable.exists_norm_fderiv_mul_comp_le`: if the derivatives of `f` and `g` have polynomial
  growth, so does the derivative of `x ↦ f (π x) * g (ρ x)` for continuous linear maps `π`, `ρ`.
* `TauCeti.norm_sub_le_of_norm_hasDerivWithinAt_Ici_le` and
  `TauCeti.norm_le_of_norm_hasDerivWithinAt_Ici_le`: a polynomial bound of degree `m` on the
  derivative on `[0, ∞)` gives a Lipschitz bound on `[0, R]` with constant `C (1 + R) ^ m` and a
  polynomial bound of degree `m + 1` on the function.
-/

public section

open Metric Set

/-- An increment `‖y - z‖ ≤ C (1 + r) ^ m r` gives `‖y‖ ≤ (‖z‖ + C) (1 + r) ^ (m + 1)`. -/
private theorem norm_le_mul_one_add_pow_succ_of_norm_sub_le {F : Type*} [SeminormedAddCommGroup F]
    {y z : F} {C r : ℝ} {m : ℕ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : ‖y - z‖ ≤ C * (1 + r) ^ m * r) : ‖y‖ ≤ (‖z‖ + C) * (1 + r) ^ (m + 1) :=
  calc ‖y‖ ≤ ‖z‖ + ‖y - z‖ := norm_le_insert' y z
    _ ≤ ‖z‖ * (1 + r) ^ (m + 1) + C * (1 + r) ^ (m + 1) := by
      gcongr
      · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right hr))
      · calc ‖y - z‖ ≤ C * (1 + r) ^ m * r := h
          _ ≤ C * (1 + r) ^ m * (1 + r) := by gcongr; linarith
          _ = C * (1 + r) ^ (m + 1) := by ring
    _ = (‖z‖ + C) * (1 + r) ^ (m + 1) := by ring

/-- **Polynomial growth from the derivative.** If `f` is differentiable and
`‖f' x‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then `‖f x‖ ≤ (‖f 0‖ + C) (1 + ‖x‖) ^ (m + 1)` for every
`x`. -/
theorem Differentiable.norm_le_mul_one_add_norm_pow_succ {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : Differentiable 𝕜 f) {C : ℝ} {m : ℕ}
    (h : ∀ x, ‖fderiv 𝕜 f x‖ ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    ‖f x‖ ≤ (‖f 0‖ + C) * (1 + ‖x‖) ^ (m + 1) := by
  let := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  -- On the closed ball of radius `‖x‖` the derivative is bounded by `C (1 + ‖x‖) ^ m`.
  have hmvt : ‖f x - f 0‖ ≤ C * (1 + ‖x‖) ^ m * ‖x - 0‖ := by
    refine (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hf y) (fun y hy ↦ (h y).trans ?_) (mem_closedBall_self (norm_nonneg x))
      (by simp)
    gcongr
    simpa using hy
  rw [sub_zero] at hmvt
  exact norm_le_mul_one_add_pow_succ_of_norm_sub_le hC (norm_nonneg x) hmvt

/-- **Polynomial growth of the derivative from the second derivative.** If `f'` is differentiable
and `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then
`‖f' x‖ ≤ (‖f' 0‖ + C) (1 + ‖x‖) ^ (m + 1)` for every `x`. -/
theorem Differentiable.norm_fderiv_le_mul_one_add_norm_pow_succ {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : Differentiable 𝕜 (fderiv 𝕜 f)) {C : ℝ} {m : ℕ}
    (h : ∀ x, ‖iteratedFDeriv 𝕜 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) (x : E) :
    ‖fderiv 𝕜 f x‖ ≤ (‖fderiv 𝕜 f 0‖ + C) * (1 + ‖x‖) ^ (m + 1) :=
  hf.norm_le_mul_one_add_norm_pow_succ (fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h y) x

/-- **Polynomial growth of a composition.** If `‖g' x‖ ≤ C (1 + ‖x‖) ^ m` for every `x` and
`‖φ' y‖ ≤ B` for every `y`, then `‖φ (g x)‖ ≤ (‖φ (g 0)‖ + B C) (1 + ‖x‖) ^ (m + 1)` for every
`x`. -/
theorem Differentiable.norm_comp_le_mul_one_add_norm_pow_succ {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : E → F} {φ : F → G}
    (hg : Differentiable 𝕜 g) (hφ : Differentiable 𝕜 φ) {C B : ℝ} {m : ℕ}
    (hC : ∀ x, ‖fderiv 𝕜 g x‖ ≤ C * (1 + ‖x‖) ^ m) (hB : ∀ y, ‖fderiv 𝕜 φ y‖ ≤ B) (x : E) :
    ‖φ (g x)‖ ≤ (‖φ (g 0)‖ + B * C) * (1 + ‖x‖) ^ (m + 1) := by
  refine (hφ.comp hg).norm_le_mul_one_add_norm_pow_succ (fun y ↦ ?_) x
  rw [fderiv_comp y (hφ _) (hg _), mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0)))

namespace TauCeti

section HalfLine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → F} {C : ℝ} {m : ℕ}

/-- **Increments on the half-line.** If `‖f' t‖ ≤ C (1 + t) ^ m` for `t ≥ 0`, then `f` is Lipschitz
on `[0, R]` with constant `C (1 + R) ^ m`. -/
theorem norm_sub_le_of_norm_hasDerivWithinAt_Ici_le
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * (1 + t) ^ m) {a b R : ℝ} (ha : a ∈ Icc 0 R)
    (hb : b ∈ Icc 0 R) : ‖f b - f a‖ ≤ C * (1 + R) ^ m * |b - a| := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 le_rfl)
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f') (s := Icc 0 R)
    (fun t ht ↦ (hf t ht.1).mono Icc_subset_Ici_self) (fun t ht ↦ (h t ht.1).trans ?_)
    (convex_Icc 0 R) ha hb
  have := ht.1
  gcongr
  exact ht.2

/-- **Polynomial growth on the half-line.** If `‖f' t‖ ≤ C (1 + t) ^ m` for `t ≥ 0`, then
`‖f t‖ ≤ (‖f 0‖ + C) (1 + t) ^ (m + 1)` for `t ≥ 0`. -/
theorem norm_le_of_norm_hasDerivWithinAt_Ici_le
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * (1 + t) ^ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ (‖f 0‖ + C) * (1 + t) ^ (m + 1) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 le_rfl)
  have hinc := norm_sub_le_of_norm_hasDerivWithinAt_Ici_le hf h (left_mem_Icc.2 ht)
    (right_mem_Icc.2 ht)
  rw [sub_zero, abs_of_nonneg ht] at hinc
  exact norm_le_mul_one_add_pow_succ_of_norm_sub_le hC ht hinc

end HalfLine

/-- **Polynomial growth of a product.** If `‖u x‖ ≤ C (1 + ‖x‖) ^ m` and `‖v x‖ ≤ D (1 + ‖x‖) ^ n`
for every `x`, then `‖u x * v x‖ ≤ C D (1 + ‖x‖) ^ (m + n)`. -/
theorem norm_mul_le_mul_one_add_norm_pow_add {E R : Type*} [SeminormedAddGroup E]
    [NonUnitalSeminormedRing R] {u v : E → R} {C D : ℝ} {m n : ℕ}
    (hu : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖) ^ m) (hv : ∀ x, ‖v x‖ ≤ D * (1 + ‖x‖) ^ n) (x : E) :
    ‖u x * v x‖ ≤ C * D * (1 + ‖x‖) ^ (m + n) :=
  calc ‖u x * v x‖ ≤ ‖u x‖ * ‖v x‖ := norm_mul_le _ _
    _ ≤ C * (1 + ‖x‖) ^ m * (D * (1 + ‖x‖) ^ n) :=
      mul_le_mul (hu x) (hv x) (norm_nonneg _) ((norm_nonneg _).trans (hu x))
    _ = C * D * (1 + ‖x‖) ^ (m + n) := by ring

/-- **Polynomial growth of a displacement.** The displacement `y - a` from a fixed point `a` has a
polynomial bound of degree `1`: `‖y - a‖ ≤ (1 + ‖a‖) (1 + ‖y‖) ^ 1`. -/
theorem norm_sub_le_one_add_norm_mul {E : Type*} [SeminormedAddGroup E] (a y : E) :
    ‖y - a‖ ≤ (1 + ‖a‖) * (1 + ‖y‖) ^ 1 := by
  rw [pow_one]
  exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg y, norm_nonneg a])

end TauCeti

/-- Polynomial weights pull back along a continuous linear map `T` at the cost of the factor
`(1 + ‖T‖) ^ N`. -/
theorem ContinuousLinearMap.one_add_norm_apply_pow_le {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂}
    [RingHomIsometric σ] (T : E →SL[σ] F) (N : ℕ) (x : E) :
    (1 + ‖T x‖) ^ N ≤ (1 + ‖T‖) ^ N * (1 + ‖x‖) ^ N := by
  rw [← mul_pow]
  gcongr
  nlinarith [T.le_opNorm x, norm_nonneg T, norm_nonneg x]

/-- **Polynomial growth of the derivative of a product.** If `f` and `g` are differentiable with
derivatives of polynomial growth and `π`, `ρ` are continuous linear maps, the derivative of
`x ↦ f (π x) * g (ρ x)` has polynomial growth. -/
theorem Differentiable.exists_norm_fderiv_mul_comp_le {𝕜 E E₁ E₂ R : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedRing R] [NormedAlgebra 𝕜 R] {f : E₁ → R} {g : E₂ → R} (hf : Differentiable 𝕜 f)
    (hg : Differentiable 𝕜 g) {C D : ℝ} {m n : ℕ} (hfC : ∀ x, ‖fderiv 𝕜 f x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hgD : ∀ x, ‖fderiv 𝕜 g x‖ ≤ D * (1 + ‖x‖) ^ n) (π : E →L[𝕜] E₁) (ρ : E →L[𝕜] E₂) :
    ∃ (K : ℝ) (N : ℕ), ∀ x, ‖fderiv 𝕜 (fun x ↦ f (π x) * g (ρ x)) x‖ ≤ K * (1 + ‖x‖) ^ N := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hfC 0)
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hgD 0)
  have hf' := hf.norm_le_mul_one_add_norm_pow_succ hfC
  have hg' := hg.norm_le_mul_one_add_norm_pow_succ hgD
  refine ⟨(‖f 0‖ + C) * (1 + ‖π‖) ^ (m + 1) * (D * (1 + ‖ρ‖) ^ n) * ‖ρ‖ +
    (C * (1 + ‖π‖) ^ m) * ‖π‖ * ((‖g 0‖ + D) * (1 + ‖ρ‖) ^ (n + 1)), m + n + 1, fun x ↦ ?_⟩
  have hd := ((hf (π x)).hasFDerivAt.comp x π.hasFDerivAt).fun_mul'
    ((hg (ρ x)).hasFDerivAt.comp x ρ.hasFDerivAt)
  simp only [Function.comp_apply] at hd
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖f (π x) * fderiv 𝕜 g (ρ x) (ρ v) + fderiv 𝕜 f (π x) (π v) * g (ρ x)‖
      ≤ ‖f (π x)‖ * (‖fderiv 𝕜 g (ρ x)‖ * (‖ρ‖ * ‖v‖)) +
          ‖fderiv 𝕜 f (π x)‖ * (‖π‖ * ‖v‖) * ‖g (ρ x)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> refine (norm_mul_le _ _).trans ?_ <;>
          gcongr <;> exact ContinuousLinearMap.le_opNorm_of_le _ (ContinuousLinearMap.le_opNorm _ v)
    _ ≤ (‖f 0‖ + C) * ((1 + ‖π‖) ^ (m + 1) * (1 + ‖x‖) ^ (m + 1)) *
          (D * ((1 + ‖ρ‖) ^ n * (1 + ‖x‖) ^ n) * (‖ρ‖ * ‖v‖)) +
        C * ((1 + ‖π‖) ^ m * (1 + ‖x‖) ^ m) * (‖π‖ * ‖v‖) *
          ((‖g 0‖ + D) * ((1 + ‖ρ‖) ^ (n + 1) * (1 + ‖x‖) ^ (n + 1))) := by
        gcongr
        · exact (hf' _).trans (by gcongr; exact π.one_add_norm_apply_pow_le _ x)
        · exact (hgD _).trans (by gcongr; exact ρ.one_add_norm_apply_pow_le _ x)
        · exact (hfC _).trans (by gcongr; exact π.one_add_norm_apply_pow_le _ x)
        · exact (hg' _).trans (by gcongr; exact ρ.one_add_norm_apply_pow_le _ x)
    _ = _ := by ring
