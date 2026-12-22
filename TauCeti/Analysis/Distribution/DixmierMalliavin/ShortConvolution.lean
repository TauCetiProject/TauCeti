/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution with a kernel on a short interval

For a kernel `k` and `δ ≥ 0`, `shortConv δ k f` is the function `x ↦ ∫ t in 0..δ, k t • f (x - t)`.
It is the convolution of `f` with the restriction of `k` to `[0, δ]`. That restriction is in general
discontinuous at `0`, which is why regularity is taken from `f`. The function `f` is not assumed to
have compact support, so the interval integral is used in place of `MeasureTheory.convolution`,
whose differentiability results need a compactly supported factor.

## Main results

* `contDiff_shortConv`, `iteratedDeriv_shortConv`: regularity and derivatives.
* `shortConv_eq_zero`, `norm_shortConv_le`: support and supremum bounds.
* `integral_shortConv_smul`: the adjoint formula against a vector-valued function.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2 and Theorem 3.1.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TauCeti.DixmierMalliavin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convolution `x ↦ ∫ t in 0..δ, k t • f (x - t)` of `f` with the restriction of the kernel `k`
to `[0, δ]`. The restricted kernel may jump at `0`, and `f` need not have compact support. -/
noncomputable def shortConv (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..δ, k t • f (x - t)

variable {δ L : ℝ} {k f : ℝ → ℝ}

/-- The defining formula for the one-sided convolution. -/
theorem shortConv_apply (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    shortConv δ k f x = ∫ t in (0 : ℝ)..δ, k t • f (x - t) := (rfl)

/-- The one-sided convolution of two `C^n` functions is `C^n`. -/
theorem contDiff_shortConv {n : ℕ∞} (hk : ContDiff ℝ n k) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (shortConv δ k f) :=
  ContDiff.parametric_intervalIntegral (f := fun p : ℝ × ℝ ↦ k p.2 • f (p.1 - p.2)) (by fun_prop)

/-- If `f` vanishes off `[0, L]` then its one-sided convolution vanishes off `[0, L + δ]`. -/
theorem shortConv_eq_zero (hδ : 0 ≤ δ) (hf : ∀ x ∉ Icc 0 L, f x = 0) {x : ℝ}
    (hx : x ∉ Icc 0 (L + δ)) : shortConv δ k f x = 0 := by
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hδ] at ht
  have : f (x - t) = 0 := hf _ fun h ↦ hx ⟨by linarith [h.1, ht.1], by linarith [h.2, ht.2]⟩
  simp [this]

/-- The derivative of a one-sided convolution falls on the convolved function. -/
theorem deriv_shortConv (hk : Continuous k) (hf : ContDiff ℝ 1 f) :
    deriv (shortConv δ k f) = shortConv δ k (deriv f) := by
  funext x
  have hd (y : ℝ) : HasDerivAt f (deriv f y) y := (hf.differentiable one_ne_zero y).hasDerivAt
  have hc' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc := hf.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - 1 - |δ|)
    (b := x + 1 + |δ|)).exists_bound_of_continuousOn hc'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y t ↦ k t • f (y - t)) (F' := fun y t ↦ k t • deriv f (y - t))
    (bound := fun t ↦ ‖k t‖ * M) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y ↦ (by fun_prop : Continuous fun t ↦ k t • f (y - t)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun t ↦ k t • f (x - t)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun t ↦ k t • deriv f (x - t)).aestronglyMeasurable
    (.of_forall fun t ht y hy ↦ ?_)
    ((by fun_prop : Continuous fun t ↦ ‖k t‖ * M).intervalIntegrable _ _)
    (.of_forall fun t _ y _ ↦ ?_)).2.deriv
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_left (hM _ ?_) (norm_nonneg _)
    have h1 := abs_lt.1 (Real.dist_eq y x ▸ Metric.mem_ball.1 hy)
    have h2 : |t| ≤ |δ| := by
      rcases le_total 0 δ with h | h
      · rw [uIoc_of_le h] at ht
        rw [abs_of_pos ht.1, abs_of_nonneg h]
        exact ht.2
      · rw [uIoc_of_ge h] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h]
        linarith [ht.1]
    have h3 := abs_le.1 h2
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  · exact ((hd (y - t)).comp_sub_const y t).const_smul (k t)

/-- Iterated derivatives of a one-sided convolution fall on the convolved function. -/
theorem iteratedDeriv_shortConv (hk : Continuous k) {m : ℕ} (hf : ContDiff ℝ m f) :
    iteratedDeriv m (shortConv δ k f) = shortConv δ k (iteratedDeriv m f) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      deriv_shortConv hk (hf.of_le (by exact_mod_cast Nat.le_add_left 1 m))]
    exact ih ((contDiff_succ_iff_deriv.1 (by exact_mod_cast hf)).2.2)

/-- The supremum bound `A * B * δ` for a one-sided convolution of functions bounded by `A` and `B`.
-/
theorem norm_shortConv_le (hδ : 0 ≤ δ) {A B : ℝ} (hk : ∀ t, ‖k t‖ ≤ A) (hf : ∀ y, ‖f y‖ ≤ B)
    (x : ℝ) : ‖shortConv δ k f x‖ ≤ A * B * δ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (C := A * B)
    (f := fun t ↦ k t • f (x - t)) fun t _ ↦ by
      rw [norm_smul]
      exact mul_le_mul (hk t) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hk t))
  simpa [shortConv, abs_of_nonneg hδ] using this

private theorem intervalIntegral_integral_comm {φ : ℝ → ℝ → E}
    (hφ : Continuous (Function.uncurry φ)) (hδ : 0 ≤ δ) {a b : ℝ}
    (h : ∀ t ∈ Icc 0 δ, ∀ y ∉ Icc a b, φ t y = 0) :
    ∫ t in (0 : ℝ)..δ, ∫ y, φ t y = ∫ y, ∫ t in (0 : ℝ)..δ, φ t y := by
  refine MeasureTheory.intervalIntegral_integral_swap ?_
  have hK : IntegrableOn (Function.uncurry φ) (Icc 0 δ ×ˢ Icc a b) (volume.prod volume) :=
    hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hS : IntegrableOn (Function.uncurry φ) (uIoc 0 δ ×ˢ univ) (volume.prod volume) := by
    refine hK.of_forall_sdiff_eq_zero (measurableSet_uIoc.prod MeasurableSet.univ) ?_
    rintro ⟨t, y⟩ ⟨⟨ht, -⟩, hty⟩
    rw [uIoc_of_le hδ] at ht
    exact h t (Ioc_subset_Icc_self ht) y fun hy ↦ hty ⟨Ioc_subset_Icc_self ht, hy⟩
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hS

variable {Θ : ℝ → E}

/-- Averaging `Θ` against the kernel and then against a continuous `f` supported in `[0, L]` may be
done in either order. -/
theorem integral_smul_integral_comp_add (hδ : 0 ≤ δ) (hk : Continuous k) (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc 0 L, f x = 0) (hΘ : Continuous Θ) :
    ∫ y, f y • ∫ t in (0 : ℝ)..δ, k t • Θ (y + t) =
      ∫ t in (0 : ℝ)..δ, k t • ∫ y, f y • Θ (y + t) := by
  simp_rw [← MeasureTheory.integral_smul, ← intervalIntegral.integral_smul]
  rw [intervalIntegral_integral_comm (a := 0) (b := L) (by unfold Function.uncurry; fun_prop) hδ
    fun t _ y hy ↦ by simp [hf0 y hy]]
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
        simp only [shortConv]
        rw [← intervalIntegral.integral_smul_const]
        exact intervalIntegral.integral_congr fun t _ ↦ smul_assoc _ _ _
    _ = ∫ t in (0 : ℝ)..δ, ∫ x, k t • f (x - t) • Θ x :=
        (intervalIntegral_integral_comm (a := 0) (b := L + δ)
          (by unfold Function.uncurry; fun_prop) hδ
          fun t ht y hy ↦ by
            rw [hf0 (y - t) fun h ↦ hy ⟨by linarith [h.1, ht.1], by linarith [h.2, ht.2]⟩]
            simp).symm
    _ = _ := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [MeasureTheory.integral_smul, ← integral_add_right_eq_self (fun x ↦ f (x - t) • Θ x) t]
        simp

end TauCeti.DixmierMalliavin
