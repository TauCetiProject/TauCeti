/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Taylor.Parameter
import TauCeti.Analysis.Normed.Group.UniformContinuity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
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

In each cell, `t` and `A` move first, while `y` has its value at the right end of the cell, and then
`y` moves. The first kind of change is an integral over the cell by the fundamental theorem of
calculus for absolutely continuous curves. Its sum is treated in
`ContinuousOn.tendsto_sum_comp_add_sub_comp_add`, for a curve in a Banach space. The second kind of
change is expanded to the second order in `y`, and the remainders are negligible since the sums of
the squared increments are bounded.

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

section Curve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : F → ℝ} {γ V h : ℝ → F}

/-- The fundamental theorem of calculus for `φ (γ + c)` along a primitive `γ` of `V`. -/
private theorem integral_fderiv_add_const_eq_sub [CompleteSpace F] (hφ : ContDiff ℝ 1 φ)
    (hV : IntervalIntegrable V volume a b)
    (hγ : ∀ x ∈ Icc a b, γ x = γ a + ∫ u in a..x, V u) (c : F) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) :
    ∫ x in s..t, fderiv ℝ φ (γ x + c) (V x) = φ (γ t + c) - φ (γ s + c) := by
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le (hs.trans (hst.trans ht))]
    exact Icc_subset_Icc hs ht
  have hmem {x : ℝ} (hx : x ∈ uIcc s t) : x ∈ Icc a b := by
    simpa only [uIcc_of_le (hs.trans (hst.trans ht))] using hsub hx
  have hab : a ∈ uIcc a b := left_mem_uIcc
  have hac := (hV.absolutelyContinuousOnInterval_intervalIntegral' hab).mono hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ γ a + c) s t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have h := (hconst.add hac).integral_fderiv_apply_eq_sub (V := V) (by
    filter_upwards [hV.ae_hasDerivAt_integral] with x hx hmem
    exact (hx (hsub (uIoc_subset_uIcc hmem)) a hab).const_add (γ a + c)) hφ
  have heq {x : ℝ} (hx : x ∈ uIcc s t) :
      ((fun _ : ℝ ↦ γ a + c) + fun x ↦ ∫ u in a..x, V u) x = γ x + c := by
    rw [hγ x (hmem hx), Pi.add_apply]
    abel
  rw [heq right_mem_uIcc, heq left_mem_uIcc] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun x hx ↦ by simp only [heq hx]

/-- On one grid, the sum of the changes of `φ` along `γ` differs from `∫ₐᵇ Dφ(γ + h) V` by at most
`ρ ∫ₐᵇ ‖V‖`, if on each cell replacing `h` by its value at the right end changes `Dφ` by at most
`ρ`. -/
private theorem norm_sum_comp_add_sub_integral_le [CompleteSpace F] (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (hφ : ContDiff ℝ 1 φ) (hV : IntervalIntegrable V volume a b)
    (hγ : ∀ x ∈ Icc a b, γ x = γ a + ∫ u in a..x, V u) (hγc : ContinuousOn γ (Icc a b))
    {N : ℕ} {s : ℕ → ℝ} (hs : MonotoneOn s (Iic N)) (h₀ : s 0 = a) (hN : s N = b) {ρ : ℝ}
    (hρ : ∀ i < N, ∀ x ∈ Ioc (s i) (s (i + 1)),
      ‖fderiv ℝ φ (γ x + h (s (i + 1))) - fderiv ℝ φ (γ x + h x)‖ ≤ ρ) :
    ‖∑ i ∈ Finset.range N, (φ (γ (s (i + 1)) + h (s (i + 1))) - φ (γ (s i) + h (s (i + 1)))) -
      ∫ x in a..b, fderiv ℝ φ (γ x + h x) (V x)‖ ≤ ρ * ∫ x in a..b, ‖V x‖ := by
  have hint {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (fun x ↦ fderiv ℝ φ (γ x + g x) (V x)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hV ⊢
    exact hV.continuousOn_clm_apply
      ((hφ.continuous_fderiv one_ne_zero).comp_continuousOn (hγc.add hg)) isCompact_Icc
  have hcell {i : ℕ} (hi : i < N) : a ≤ s i ∧ s i ≤ s (i + 1) ∧ s (i + 1) ≤ b :=
    ⟨(hs.mem_Icc_of_map_zero_of_map_last h₀ hN hi.le).1,
      hs (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ,
      (hs.mem_Icc_of_map_zero_of_map_last h₀ hN hi).2⟩
  have hsub {i : ℕ} (hi : i < N) : uIcc (s i) (s (i + 1)) ⊆ uIcc a b := by
    rw [uIcc_of_le (hcell hi).2.1, uIcc_of_le hab]
    exact Icc_subset_Icc (hcell hi).1 (hcell hi).2.2
  have hsum {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
      ∑ i ∈ Finset.range N, ∫ x in s i..s (i + 1), g x = ∫ x in a..b, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := s)
      fun i hi ↦ hg.mono_set (hsub hi), h₀, hN]
  rw [← hsum (hint hh), ← hsum hV.norm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  have hc := hint (g := fun _ ↦ h (s (i + 1))) continuousOn_const
  rw [← integral_fderiv_add_const_eq_sub hφ hV hγ _ (hcell hi).1 (hcell hi).2.1 (hcell hi).2.2,
    ← intervalIntegral.integral_sub (hc.mono_set (hsub hi)) ((hint hh).mono_set (hsub hi)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (hcell hi).2.1 (.of_forall fun x hx ↦ ?_)
    ((hV.norm.mono_set (hsub hi)).const_mul ρ)
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hρ i hi x hx)

/-- **Changes along an absolutely continuous curve with a moving base point.** Let `γ` be a
primitive of `V` on `[a, b]` with values in a Banach space, let `h` be a continuous path and let `φ`
be of class `C¹`. Along grids of `[a, b]` with vanishing mesh, the sums of the changes of `φ` when
`γ` moves over a cell and `h` is kept at its value at the right end of the cell converge to
`∫ₐᵇ Dφ(γ + h) V`. The path `h` need not have bounded variation. -/
theorem ContinuousOn.tendsto_sum_comp_add_sub_comp_add [CompleteSpace F]
    (hh : ContinuousOn h (Icc a b)) (hφ : ContDiff ℝ 1 φ) (hV : IntervalIntegrable V volume a b)
    (hγ : ∀ x ∈ Icc a b, γ x = γ a + ∫ u in a..x, V u)
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      (φ (γ (τ k (i + 1)) + h (τ k (i + 1))) - φ (γ (τ k i) + h (τ k (i + 1))))) l
      (𝓝 (∫ x in a..b, fderiv ℝ φ (γ x + h x) (V x))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · simp [filter_eq_bot_of_isEmpty l]
  have hab : a ≤ b := by
    simpa only [h₀, hn] using hτ k₀ (mem_Iic.2 (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _)
  have hγc := intervalIntegral.continuousOn_of_forall_eq_add_integral hab γ hV hγ
  -- `Dφ (γ x + h y)` is uniformly continuous in `(x, y)`.
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ φ (γ p.1 + h p.2)) (Icc a b ×ˢ Icc a b) :=
    (hφ.continuous_fderiv one_ne_zero).comp_continuousOn
      ((hγc.comp continuousOn_fst fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.1).add
        (hh.comp continuousOn_snd fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < (∫ x in a..b, ‖V x‖) + 1 := by
    have := intervalIntegral.integral_nonneg (μ := volume) hab fun x _ ↦ norm_nonneg (V x)
    positivity
  obtain ⟨η, hη, hGη⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG)
    (ε / ((∫ x in a..b, ‖V x‖) + 1)) (by positivity)
  filter_upwards [hδ.eventually_le_const hη] with k hk
  rw [dist_eq_norm]
  refine (norm_sum_comp_add_sub_integral_le hab hh hφ hV hγ hγc (hτ k) (h₀ k) (hn k)
    (ρ := ε / ((∫ x in a..b, ‖V x‖) + 1)) fun i hi x hx ↦ ?_).trans_lt ?_
  · have hr := (hτ k).mem_Icc_of_map_zero_of_map_last (h₀ k) (hn k) hi
    have hl := (hτ k).mem_Icc_of_map_zero_of_map_last (h₀ k) (hn k) hi.le
    have hxab : x ∈ Icc a b := ⟨hl.1.trans hx.1.le, hx.2.trans hr.2⟩
    rw [← dist_eq_norm]
    refine hGη (x, τ k (i + 1)) ⟨hxab, hr⟩ (x, x) ⟨hxab, hxab⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 hx.2)]
    exact (sub_le_sub_left hx.1.le _).trans ((hmesh k i hi).trans hk)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end Curve

section Real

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

end Real
