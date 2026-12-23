/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Swap

/-!
# Convolution with a kernel on a short interval

For a kernel `k` and `δ ≥ 0`, `shortConv δ k f` is the function `x ↦ ∫ t in 0..δ, k t • f (x - t)`.
It is the convolution of `f` with the restriction of `k` to `[0, δ]`. That restriction is in general
discontinuous at `0` and at `δ`, so regularity is taken from `f`, whose support need not be compact.
The derivative is computed by `HasCompactSupport.hasFDerivAt_convolution_right_of_integrable`, which
differentiates `MeasureTheory.convolution` for an integrable, compactly supported left factor.
The definition is an interval integral because the kernels are integrated by parts on `[0, δ]`.

## Main results

* `contDiff_shortConv`, `iteratedDeriv_shortConv`: the convolution of a continuous kernel with a
  `C^n` function is `C^n`, and its derivatives fall on the function.
* `shortConv_eq_zero_of_notMem_Icc`, `norm_shortConv_le`: support and supremum bounds.
* `integral_smul_intervalIntegral_swap`, `integral_shortConv_smul`: Fubini for averages against the
  kernel, and the adjoint formula against a vector-valued function.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2 and Theorem 3.1.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

namespace TauCeti.DixmierMalliavin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convolution `x ↦ ∫ t in 0..δ, k t • f (x - t)` of `f` with the restriction of the kernel `k`
to `[0, δ]`. The restricted kernel may jump at `0`, and `f` need not have compact support. -/
noncomputable def shortConv (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..δ, k t • f (x - t)

variable {δ L : ℝ} {k : ℝ → ℝ}

/-- The defining formula for the one-sided convolution. -/
theorem shortConv_apply (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    shortConv δ k f x = ∫ t in (0 : ℝ)..δ, k t • f (x - t) := (rfl)

section Regularity

variable {f : ℝ → E}

/-- If `f` vanishes off `[0, L]` then its one-sided convolution vanishes off `[0, L + δ]`. -/
theorem shortConv_eq_zero_of_notMem_Icc (hδ : 0 ≤ δ) (hf : ∀ x ∉ Icc 0 L, f x = 0) {x : ℝ}
    (hx : x ∉ Icc 0 (L + δ)) : shortConv δ k f x = 0 := by
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hδ] at ht
  have : f (x - t) = 0 := hf _ fun h ↦ hx ⟨by linarith [h.1, ht.1], by linarith [h.2, ht.2]⟩
  simp [this]

/-- Up to the orientation of the interval, `shortConv δ k f` is the convolution of `f` with the
restriction of `k` to the half-open interval between `0` and `δ`. -/
private theorem shortConv_eq_smul_convolution (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → E) :
    shortConv δ k f = fun x ↦ (if 0 ≤ δ then 1 else -1 : ℝ) •
      ((uIoc 0 δ).indicator k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x := by
  funext x
  rw [shortConv_apply, intervalIntegral.intervalIntegral_eq_integral_uIoc, convolution_def,
    ← integral_indicator measurableSet_uIoc]
  simp only [ContinuousLinearMap.lsmul_apply, indicator_smul_apply_left]

/-- The one-sided convolution of a continuous kernel with a `C^1` function is differentiable, and
the derivative falls on the function. -/
theorem hasDerivAt_shortConv (hk : Continuous k) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (shortConv δ k f) (shortConv δ k (deriv f) x) x := by
  have hcs : HasCompactSupport ((uIoc 0 δ).indicator k) :=
    .intro isCompact_uIcc fun _ ht ↦ indicator_of_notMem (mt (uIoc_subset_uIcc ·) ht) k
  have hi : Integrable ((uIoc 0 δ).indicator k) :=
    (hk.integrableOn_uIoc).integrable_indicator measurableSet_uIoc
  rw [shortConv_eq_smul_convolution, shortConv_eq_smul_convolution]
  refine ((hcs.hasFDerivAt_convolution_right_of_integrable (.lsmul ℝ ℝ) hi hf
    x).hasDerivAt.const_smul _).congr_deriv ?_
  have hd : ConvolutionExistsAt ((uIoc 0 δ).indicator k) (fderiv ℝ f) x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR ℝ) volume :=
    hcs.convolutionExists_left_of_continuous_right _ hi.locallyIntegrable
      (hf.continuous_fderiv one_ne_zero) x
  rw [convolution_def, ContinuousLinearMap.integral_apply hd.integrable]
  simp [convolution_def]

/-- The derivative of a one-sided convolution falls on the convolved function. -/
theorem deriv_shortConv (hk : Continuous k) (hf : ContDiff ℝ 1 f) :
    deriv (shortConv δ k f) = shortConv δ k (deriv f) :=
  funext fun x ↦ (hasDerivAt_shortConv hk hf x).deriv

/-- The one-sided convolution of a continuous kernel with a `C^n` function is `C^n`. -/
theorem contDiff_shortConv {n : ℕ∞} (hk : Continuous k) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (shortConv δ k f) := by
  refine contDiff_iff_forall_nat_le.2 fun m hm ↦ ?_
  replace hf : ContDiff ℝ m f := hf.of_le (by exact_mod_cast hm)
  clear hm
  induction m generalizing f with
  | zero =>
    have hc := hf.continuous
    exact contDiff_zero.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
  | succ m ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv, deriv_shortConv hk hf1]
    exact ⟨fun x ↦ (hasDerivAt_shortConv hk hf1 x).differentiableAt, by simp,
      ih (contDiff_succ_iff_deriv.1 (by exact_mod_cast hf)).2.2⟩

/-- Iterated derivatives of a one-sided convolution fall on the convolved function. -/
theorem iteratedDeriv_shortConv (hk : Continuous k) {m : ℕ} (hf : ContDiff ℝ m f) :
    iteratedDeriv m (shortConv δ k f) = shortConv δ k (iteratedDeriv m f) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      deriv_shortConv hk (hf.of_le (by exact_mod_cast Nat.le_add_left 1 m))]
    exact ih ((contDiff_succ_iff_deriv.1 (by exact_mod_cast hf)).2.2)

/-- The supremum bound `A * B * δ` for the one-sided convolution of a function bounded by `B` with a
kernel bounded by `A` on `[0, δ]`. -/
theorem norm_shortConv_le (hδ : 0 ≤ δ) {A B : ℝ} (hk : ∀ t ∈ Icc 0 δ, ‖k t‖ ≤ A)
    (hf : ∀ y, ‖f y‖ ≤ B) (x : ℝ) : ‖shortConv δ k f x‖ ≤ A * B * δ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := A * B)
    (f := fun t ↦ k t • f (x - t)) fun t ht ↦ by
      have hkt := hk t (Ioc_subset_Icc_self (uIoc_of_le hδ ▸ ht))
      rw [norm_smul]
      exact mul_le_mul hkt (hf _) (norm_nonneg _) ((norm_nonneg _).trans hkt)
  simpa [shortConv_apply, abs_of_nonneg hδ] using this

end Regularity

variable {f : ℝ → ℝ} {Θ : ℝ → E}

/-- Averaging `Θ` against the kernel and then against a continuous `f` supported in `[0, L]` may be
done in either order. -/
theorem integral_smul_intervalIntegral_swap (hk : Continuous k) (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc 0 L, f x = 0) (hΘ : Continuous Θ) :
    ∫ y, f y • ∫ t in (0 : ℝ)..δ, k t • Θ (y + t) =
      ∫ t in (0 : ℝ)..δ, k t • ∫ y, f y • Θ (y + t) := by
  simp_rw [← MeasureTheory.integral_smul, ← intervalIntegral.integral_smul]
  rw [intervalIntegral_integral_swap_of_continuous (K := Icc 0 L)
    (by unfold Function.uncurry; fun_prop) isCompact_Icc fun t _ y hy ↦ by simp [hf0 y hy]]
  exact integral_congr_ae (.of_forall fun y ↦ intervalIntegral.integral_congr fun t _ ↦
    smul_comm _ _ _)

/-- The one-sided convolution is adjoint to averaging translates: pairing `shortConv δ k f` with `Θ`
is the average over `t ∈ [0, δ]`, weighted by `k`, of the pairings of `f` with `Θ (· + t)`. -/
theorem integral_shortConv_smul [CompleteSpace E] (hδ : 0 ≤ δ) (hk : Continuous k)
    (hf : Continuous f) (hf0 : ∀ x ∉ Icc 0 L, f x = 0) (hΘ : Continuous Θ) :
    ∫ x, shortConv δ k f x • Θ x = ∫ t in (0 : ℝ)..δ, k t • ∫ y, f y • Θ (y + t) := by
  calc ∫ x, shortConv δ k f x • Θ x
      = ∫ x, ∫ t in (0 : ℝ)..δ, k t • f (x - t) • Θ x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [shortConv_apply]
        rw [← intervalIntegral.integral_smul_const]
        exact intervalIntegral.integral_congr fun t _ ↦ smul_assoc _ _ _
    _ = ∫ t in (0 : ℝ)..δ, ∫ x, k t • f (x - t) • Θ x :=
        (intervalIntegral_integral_swap_of_continuous (K := Icc 0 (L + δ))
          (by unfold Function.uncurry; fun_prop) isCompact_Icc
          fun t ht y hy ↦ by
            rw [uIcc_of_le hδ] at ht
            rw [hf0 (y - t) fun h ↦ hy ⟨by linarith [h.1, ht.1], by linarith [h.2, ht.2]⟩]
            simp).symm
    _ = _ := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [MeasureTheory.integral_smul, ← integral_add_right_eq_self (fun x ↦ f (x - t) • Θ x) t]
        simp

end TauCeti.DixmierMalliavin
