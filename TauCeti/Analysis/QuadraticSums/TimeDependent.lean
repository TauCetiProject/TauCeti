/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Taylor.Parameter
import TauCeti.Analysis.Normed.Group.UniformContinuity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Time-dependent Taylor expansion along a path with absolutely continuous drift

Let `x = A + y` be a real path on `[a, b]`, where `A` is absolutely continuous with derivative `β`
and `y` is continuous. Let `f t z` be of class `C¹` in `(t, z)` and of class `C²` in `z`, with a
jointly continuous second derivative `∂²f/∂z²`. Along grids of `[a, b]` with vanishing mesh on
which the sums of the squared increments of `y` stay bounded, the difference

`f b (x b) - f a (x a) - ∑ᵢ ∂f/∂z (τᵢ, x τᵢ) Δᵢy - 1/2 ∑ᵢ ∂²f/∂z² (τᵢ, x τᵢ) (Δᵢy)²`

converges to `∫ₐᵇ (∂f/∂t + β ∂f/∂z) (s, x s) ds`
(`ContinuousOn.tendsto_sub_sum_deriv_mul_sub_sum_iteratedDeriv_mul_sq`). This is the pathwise part
of Itô's formula for a time-dependent function of a process with a drift. Neither a mixed
derivative nor a second time derivative of `f` is used, and `y` may have infinite variation.

In each cell, `y` moves first, while `t` and `A` have their values at the left end of the cell, and
then `t` and `A` move, while `y` has its value at the right end of the cell. The first change is
expanded to the second order in `y`, and the remainders are negligible since the sums of the
squared increments are bounded. The second change is an integral over the cell by the
fundamental theorem of calculus for absolutely continuous curves. Its sum is treated in
`ContinuousOn.tendsto_sum_comp_add_sub_comp_add`, for a curve in a Banach space.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Mathematics 850, Springer, 1981, pp. 143–150.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped Topology

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {τ : ι → ℕ → ℝ} {δ : ι → ℝ} {a b : ℝ}

variable {f : ℝ → ℝ → ℝ} {A β y : ℝ → ℝ}

/-- The Taylor remainders in the increments of `y`, with the time and `A` at the left ends of the
cells, are negligible if the sums of the squared increments of `y` stay bounded. -/
private theorem tendsto_sum_sub_taylor (hy : ContinuousOn y (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hf₂ : ∀ r, ContDiff ℝ 2 (f r))
    (hf₂c : Continuous (Function.uncurry fun r ↦ iteratedDeriv 2 (f r)))
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (n k), (y (τ k (i + 1)) - y (τ k i)) ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), (f (τ k i) (A (τ k i) + y (τ k (i + 1))) -
      (f (τ k i) (A (τ k i) + y (τ k i)) +
        deriv (f (τ k i)) (A (τ k i) + y (τ k i)) * (y (τ k (i + 1)) - y (τ k i)) +
        1 / 2 * iteratedDeriv 2 (f (τ k i)) (A (τ k i) + y (τ k i)) *
          (y (τ k (i + 1)) - y (τ k i)) ^ 2))) l (𝓝 0) := by
  have hmem (k : ι) {i : ℕ} (hi : i ≤ n k) : τ k i ∈ Icc a b :=
    (hτ k).mem_Icc_of_map_zero_of_map_last (h₀ k) (hn k) hi
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn hy).bddBelow
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hy).bddAbove
  have hyLR {x : ℝ} (hx : x ∈ Icc a b) : y x ∈ Icc L R := ⟨hL ⟨x, hx, rfl⟩, hR ⟨x, hx, rfl⟩⟩
  refine (tendsto_sum_sub_taylorWithinEval_two_param (l := l) (n := n)
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hA))
    (f := fun p z ↦ f p.1 (p.2 + z)) (a := L) (b := R) (K := C)
    (fun p _ z _ ↦ ((hf₂ p.1).comp (by fun_prop)).contDiffAt) ?_
    (u := fun k i ↦ (τ k i, A (τ k i))) (x := fun k i ↦ y (τ k i)) (y := fun k i ↦ y (τ k (i + 1)))
    (.of_forall fun k i ↦ mem_image_of_mem _ (hmem k i.isLt.le))
    (.of_forall fun k i ↦ hyLR (hmem k i.isLt.le)) (.of_forall fun k i ↦ hyLR (hmem k i.isLt))
    (δ := fun k ↦ ‖fun i : Fin (n k) ↦ y (τ k (i + 1)) - y (τ k i)‖)
    (.of_forall fun k i ↦ norm_le_pi_norm (fun i : Fin (n k) ↦ y (τ k (i + 1)) - y (τ k i)) i)
    ((isCompact_Icc.uniformContinuousOn_of_continuous hy).tendsto_norm_sub_of_dist_le
      (.of_forall fun k i ↦ hmem k i.isLt.le) (.of_forall fun k i ↦ hmem k i.isLt)
      (.of_forall fun k i ↦ ?_) hδ)
    (hC.mono fun k hk ↦ ?_)).congr fun k ↦ ?_
  · simp only [iteratedDeriv_comp_const_add]
    exact (hf₂c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1, q.1.2 + q.2))).continuousOn
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hτ k (mem_Iic.2 i.isLt.le) (mem_Iic.2 i.isLt)
      (Nat.le_succ _)))]
    exact hmesh k i i.isLt
  · rwa [Fin.sum_univ_eq_sum_range fun i ↦ (y (τ k (i + 1)) - y (τ k i)) ^ 2]
  · have hd2 (g : ℝ → ℝ) : deriv (deriv g) = iteratedDeriv 2 g := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [taylorWithinEval_univ_two, hd2, iteratedDeriv_comp_const_add, deriv_comp_const_add]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ f (τ k i) (A (τ k i) + y (τ k (i + 1))) -
      (f (τ k i) (A (τ k i) + y (τ k i)) +
        deriv (f (τ k i)) (A (τ k i) + y (τ k i)) * (y (τ k (i + 1)) - y (τ k i)) +
        1 / 2 * iteratedDeriv 2 (f (τ k i)) (A (τ k i) + y (τ k i)) *
          (y (τ k (i + 1)) - y (τ k i)) ^ 2)) (n k)

/-- **Time-dependent Taylor expansion along a path with absolutely continuous drift.** Let `A` be a
primitive of `β` on `[a, b]`, let `y` be continuous on `[a, b]`, and let `f t z` be of class `C¹` in
`(t, z)` and of class `C²` in `z`, with a jointly continuous second derivative in `z`. Along grids
of `[a, b]` with vanishing mesh on which the sums of the squared increments of `y` stay bounded, the
increment of `t ↦ f t (A t + y t)` minus the first-order and second-order sums in the increments of
`y` converges to `∫ₐᵇ (∂f/∂t + β ∂f/∂z) (s, A s + y s) ds`. -/
theorem ContinuousOn.tendsto_sub_sum_deriv_mul_sub_sum_iteratedDeriv_mul_sq
    (hy : ContinuousOn y (Icc a b)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hf₂ : ∀ r, ContDiff ℝ 2 (f r))
    (hf₂c : Continuous (Function.uncurry fun r ↦ iteratedDeriv 2 (f r)))
    (hβ : IntervalIntegrable β volume a b) (hA : ∀ x ∈ Icc a b, A x = A a + ∫ u in a..x, β u)
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) {C : ℝ}
    (hC : ∀ᶠ k in l, ∑ i ∈ Finset.range (n k), (y (τ k (i + 1)) - y (τ k i)) ^ 2 ≤ C) :
    Tendsto (fun k ↦ f b (A b + y b) - f a (A a + y a) -
      (∑ i ∈ Finset.range (n k),
        deriv (f (τ k i)) (A (τ k i) + y (τ k i)) * (y (τ k (i + 1)) - y (τ k i))) -
      1 / 2 * ∑ i ∈ Finset.range (n k),
        iteratedDeriv 2 (f (τ k i)) (A (τ k i) + y (τ k i)) * (y (τ k (i + 1)) - y (τ k i)) ^ 2) l
      (𝓝 (∫ x in a..b,
        (deriv (fun r ↦ f r (A x + y x)) x + β x * deriv (f x) (A x + y x)))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · simp [filter_eq_bot_of_isEmpty l]
  have hab : a ≤ b := by
    simpa only [h₀, hn] using hτ k₀ (mem_Iic.2 (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _)
  have hAc := intervalIntegral.continuousOn_of_forall_eq_add_integral hab A hβ hA
  -- The changes in the time and in `A`, along the curve `x ↦ (x, A x)`.
  have h₁ := ContinuousOn.tendsto_sum_comp_add_sub_comp_add (l := l) (φ := Function.uncurry f)
    (γ := fun x ↦ (x, A x)) (V := fun x ↦ ((1 : ℝ), β x)) (h := fun x ↦ ((0 : ℝ), y x))
    (continuousOn_const.prodMk hy) hf ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk hβ.1,
      (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk hβ.2⟩ (fun x hx ↦ by
      have hβ' := hβ.mono_set (show uIcc a x ⊆ uIcc a b by
        rw [uIcc_of_le hx.1, uIcc_of_le hab]
        exact Icc_subset_Icc_right hx.2)
      have hp := integral_pair (intervalIntegrable_const (c := (1 : ℝ))).1 hβ'.1
      rw [intervalIntegral.integral_of_le hx.1, hp, hA x hx, intervalIntegral.integral_of_le hx.1]
      simp [hx.1]) hτ h₀ hn hmesh hδ
  have h := h₁.add (tendsto_sum_sub_taylor hy hAc hf₂ hf₂c hτ h₀ hn hmesh hδ hC)
  rw [add_zero] at h
  refine (h.congr fun k ↦ ?_).trans_eq (congrArg 𝓝 ?_)
  · have htel := Finset.sum_range_sub (fun i ↦ f (τ k i) (A (τ k i) + y (τ k i))) (n k)
    simp only [h₀, hn] at htel
    rw [← htel, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.uncurry_apply_pair, Prod.mk_add_mk, add_zero]
    ring
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Prod.mk_add_mk, add_zero]
    rw [fderiv_uncurry_apply (hf.differentiable one_ne_zero _)]
    simp
