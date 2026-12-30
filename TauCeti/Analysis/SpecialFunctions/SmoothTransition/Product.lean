/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Products of smooth cutoffs

Write `ψ = Real.smoothTransition`. For `c, τ ∈ ℝ` the function `s ↦ ψ (c (τ - s))` is a smooth
cutoff, nonincreasing when `c ≥ 0`. This file collects calculus and convergence facts about the
products `∏ k, ψ (c (τ k - z k))` of such cutoffs, with one threshold `τ k` for each variable, and
about the products over rows `∏ u, (1 - ∏ t, ψ (c (τ u t - x (u, t))))` of their complements. These
are the smooth approximations of the events `z k < τ k` for all `k`, and `x (u, t) ≥ τ u t` for all
`u` and some `t`, used in Gaussian comparison inequalities.

## Main statements

* `TauCeti.fderiv_prod_smoothTransition_apply_single`: the partial derivatives of the cutoff
  `z ↦ ∏ k, ψ (c (τ k - z k))`.
* `TauCeti.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`: its mixed second
  partial derivatives are nonnegative.
* `TauCeti.fderiv_fderiv_prod_one_sub_prod_smoothTransition_apply_single_self_nonpos` and
  `TauCeti.fderiv_fderiv_prod_one_sub_prod_smoothTransition_apply_single_single_nonneg`: the mixed
  second partial derivatives of `z ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - z u t)))` are nonpositive for two
  distinct variables of one row, and nonnegative for variables of distinct rows.
* `TauCeti.exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le`: a product
  `x ↦ ∏ k, ψ (c (τ k - ℓ k x))` of cutoffs of continuous linear functionals has bounded
  derivatives of every order.
* `TauCeti.exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le`: the same for
  `x ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - ℓ u t x)))`.
* `MeasureTheory.Measure.tendsto_integral_prod_one_sub_prod_smoothTransition`: for a finite
  measure and measurable functions `f u t`, the integrals of
  `∏ u, (1 - ∏ t, ψ ((n + 1) (τ u t - f u t)))` converge to the measure of
  `{x | ∀ u, ∃ t, τ u t ≤ f u t x}`.
-/

public section

open MeasureTheory Filter Topology

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

namespace TauCeti

/-- **The partial derivatives of a product of smooth cutoffs.** Differentiating the cutoff
`z ↦ ∏ k, ψ (c (τ k - z k))` on `ι → ℝ` in the `i`-th variable gives
`-c ψ' (c (τ i - z i)) ∏ k ≠ i, ψ (c (τ k - z k))`, of the sign of `-c`. -/
theorem fderiv_prod_smoothTransition_apply_single [DecidableEq ι] (c : ℝ) (τ y : ι → ℝ) (i : ι) :
    fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ k - z k))) y (Pi.single i 1) =
      -c * (deriv Real.smoothTransition (c * (τ i - y i)) *
        ∏ k ∈ Finset.univ.erase i, Real.smoothTransition (c * (τ k - y k))) := by
  rw [fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase
      (φ := fun k s ↦ Real.smoothTransition (c * (τ k - s))) (fun k ↦
        (Real.smoothTransition.contDiff.comp (by fun_prop) :
          ContDiff ℝ 1 fun s ↦ Real.smoothTransition (c * (τ k - s))).differentiable
            one_ne_zero _) i 1,
    fderiv_apply_one_eq_deriv,
    (((hasDerivAt_id' (y i)).const_sub (τ i)).const_mul c).smoothTransition.deriv]
  ring

/-- **The mixed partial derivatives of a product of smooth cutoffs are nonnegative.** For every
real `c`, the cutoff `z ↦ ∏ k, ψ (c (τ k - z k))` on `ι → ℝ` has nonnegative mixed second partial
derivatives `∂ᵢ∂ⱼ`, `i ≠ j`: each of the two differentiated factors has the sign of `-c`. -/
theorem fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg [DecidableEq ι]
    (c : ℝ) (τ y : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ k - z k)))) y
      (Pi.single i 1) (Pi.single j 1) := by
  have hφ' (k : ι) (t : ℝ) : fderiv ℝ (fun s ↦ Real.smoothTransition (c * (τ k - s))) t 1 =
      deriv Real.smoothTransition (c * (τ k - t)) * (c * -1) := by
    rw [fderiv_apply_one_eq_deriv]
    exact (((hasDerivAt_id' t).const_sub (τ k)).const_mul c).smoothTransition.deriv
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
      (φ := fun k s ↦ Real.smoothTransition (c * (τ k - s)))
      (fun _ ↦ (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt) hij 1 1,
    hφ', hφ']
  refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ Real.smoothTransition.nonneg _)
  -- The two derivative factors have the sign of `-c` each, so their product is nonnegative.
  nlinarith [mul_nonneg (mul_nonneg (Real.smoothTransition.deriv_nonneg (c * (τ i - y i)))
    (Real.smoothTransition.deriv_nonneg (c * (τ j - y j)))) (sq_nonneg c)]

/-- A row factor `y ↦ 1 - ∏ t, ψ (c (τ t - y t))` is twice continuously differentiable. -/
private theorem contDiff_one_sub_prod_smoothTransition (c : ℝ) (τ : ι → ℝ) :
    ContDiff ℝ 2 fun y : ι → ℝ ↦ 1 - ∏ t, Real.smoothTransition (c * (τ t - y t)) :=
  contDiff_const.sub (contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ 2 fun y : ι → ℝ ↦ c * (τ t - y t)))

/-- A row factor `1 - ∏ t, ψ (c (τ t - y t))` is nonnegative. -/
private theorem one_sub_prod_smoothTransition_nonneg (c : ℝ) (τ y : ι → ℝ) :
    0 ≤ 1 - ∏ t, Real.smoothTransition (c * (τ t - y t)) :=
  sub_nonneg.2 (Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _)
    fun _ _ ↦ Real.smoothTransition.le_one _)

/-- **Mixed partial derivatives within a row.** For every real `c`, the cutoff
`z ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - z u t)))` on `κ → ι → ℝ` has nonpositive mixed second partial
derivatives in two distinct variables `z u t` and `z u s` of one row. -/
theorem fderiv_fderiv_prod_one_sub_prod_smoothTransition_apply_single_self_nonpos
    [DecidableEq κ] [DecidableEq ι] (c : ℝ) (τ z : κ → ι → ℝ) (u : κ) {t s : ι} (hts : t ≠ s) :
    fderiv ℝ (fderiv ℝ (fun z : κ → ι → ℝ ↦
      ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ u t - z u t))))) z
      (Pi.single u (Pi.single t 1)) (Pi.single u (Pi.single s 1)) ≤ 0 := by
  have hφ (w : κ) : ContDiffAt ℝ 2
      (fun y : ι → ℝ ↦ 1 - ∏ k, Real.smoothTransition (c * (τ w k - y k))) (z w) :=
    (contDiff_one_sub_prod_smoothTransition c (τ w)).contDiffAt
  rw [fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase hφ]
  refine mul_nonpos_of_nonpos_of_nonneg ?_
    (Finset.prod_nonneg fun v _ ↦ one_sub_prod_smoothTransition_nonneg c (τ v) (z v))
  have hD : fderiv ℝ (fun y : ι → ℝ ↦ 1 - ∏ k, Real.smoothTransition (c * (τ u k - y k))) =
      fun y ↦ -fderiv ℝ (fun y : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ u k - y k))) y :=
    funext fun y ↦ fderiv_const_sub _
  rw [hD, fderiv_fun_neg, neg_apply, neg_apply]
  exact neg_nonpos.2
    (fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c (τ u) (z u) hts)

/-- **Mixed partial derivatives across rows.** For every real `c`, the cutoff
`z ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - z u t)))` on `κ → ι → ℝ` has nonnegative mixed second partial
derivatives in two variables `z u t` and `z v s` of distinct rows. -/
theorem fderiv_fderiv_prod_one_sub_prod_smoothTransition_apply_single_single_nonneg
    [DecidableEq κ] [DecidableEq ι] (c : ℝ) (τ z : κ → ι → ℝ) {u v : κ} (huv : u ≠ v) (t s : ι) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun z : κ → ι → ℝ ↦
      ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ u t - z u t))))) z
      (Pi.single u (Pi.single t 1)) (Pi.single v (Pi.single s 1)) := by
  have hφ (w : κ) : ContDiffAt ℝ 2
      (fun y : ι → ℝ ↦ 1 - ∏ k, Real.smoothTransition (c * (τ w k - y k))) (z w) :=
    (contDiff_one_sub_prod_smoothTransition c (τ w)).contDiffAt
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase hφ huv]
  refine mul_nonneg ?_
    (Finset.prod_nonneg fun w _ ↦ one_sub_prod_smoothTransition_nonneg c (τ w) (z w))
  simp only [fderiv_const_sub, neg_apply, fderiv_prod_smoothTransition_apply_single]
  -- The first partial derivatives of a row factor are `c` times these nonnegative numbers.
  have hD (u : κ) (t : ι) : 0 ≤ deriv Real.smoothTransition (c * (τ u t - z u t)) *
      ∏ k ∈ Finset.univ.erase t, Real.smoothTransition (c * (τ u k - z u k)) :=
    mul_nonneg (Real.smoothTransition.deriv_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Real.smoothTransition.nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (hD u t) (hD v s)) (sq_nonneg c)]

/-- A product `x ↦ ∏ k, ψ (c (τ k - ℓ k x))` of smooth cutoffs of continuous linear functionals
`ℓ k` has bounded derivatives: for every `m` there is one bound on its derivatives of all orders
at most `m`. -/
theorem exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ι → StrongDual ℝ E) (c : ℝ) (τ : ι → ℝ)
    (m : ℕ) :
    ∃ C, ∀ l ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ l
      (fun x : E ↦ ∏ k, Real.smoothTransition (c * (τ k - ℓ k x))) x‖ ≤ C := by
  set h : ι → ℝ → ℝ := fun k s ↦ Real.smoothTransition (c * (τ k - s))
  have hh (k : ι) : ContDiff ℝ m (h k) := Real.smoothTransition.contDiff.comp (by fun_prop)
  -- Every derivative of the one-variable cutoffs is bounded.
  have hB (k : ι) : ∀ l, ∃ C, ∀ t, ‖iteratedFDeriv ℝ l (h k) t‖ ≤ C := fun l ↦ by
    obtain ⟨A, hA⟩ := Real.smoothTransition.exists_forall_norm_iteratedDeriv_le l
    have hh' : h k = fun s ↦ Real.smoothTransition (c * τ k + (-c) • s) := by
      funext s
      simp only [h, smul_eq_mul]
      congr 1
      ring
    refine ⟨‖-c‖ ^ l * A, fun t ↦ ?_⟩
    rw [hh', norm_iteratedFDeriv_comp_add_const_smul, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    gcongr
    exact hA _
  choose B hB using fun k ↦ exists_forall_norm_iteratedFDeriv_le_of_forall_exists (𝕜 := ℝ)
    (f := h k) (N := m) fun l _ ↦ hB k l
  refine ⟨2 ^ (m * Fintype.card ι) * ∏ k, B k * max 1 ‖ℓ k‖ ^ m, fun l hl x ↦ ?_⟩
  have hB₀ (k : ι) : 0 ≤ B k := (norm_nonneg _).trans (hB k 0 (Nat.zero_le _) 0)
  refine norm_iteratedFDeriv_prod_le_of_forall_le (f := fun k ↦ h k ∘ ℓ k) Finset.univ
    (fun k _ ↦ (hh k).comp (ℓ k).contDiff) (k := m) le_rfl (fun k _ l hl ↦ ?_) l hl
  refine ((ℓ k).norm_iteratedFDeriv_comp_right_le (hh k) x (by exact_mod_cast hl)).trans ?_
  have := hB₀ k
  gcongr
  · exact hB k l hl _
  · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) l).trans
      (pow_le_pow_right₀ (le_max_left _ _) hl)

/-- A product over rows `x ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - ℓ u t x)))` of complements of products of
smooth cutoffs of continuous linear functionals has bounded derivatives: for every `m` there is
one bound on its derivatives of all orders at most `m`. -/
theorem exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : κ → ι → StrongDual ℝ E) (c : ℝ)
    (τ : κ → ι → ℝ) (m : ℕ) :
    ∃ C, ∀ l ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ l
      (fun x : E ↦ ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ u t - ℓ u t x)))) x‖ ≤ C := by
  have hG (u : κ) : ContDiff ℝ m fun x : E ↦ ∏ t, Real.smoothTransition (c * (τ u t - ℓ u t x)) :=
    contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (ℓ u t).contDiff).const_smul c)
  -- Each row factor has bounded derivatives of order at most `m`.
  have hrow (u : κ) : ∃ C, ∀ l ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ l
      (fun x : E ↦ 1 - ∏ t, Real.smoothTransition (c * (τ u t - ℓ u t x))) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le (ℓ u) c (τ u) m
    refine ⟨1 + C, fun l hl x ↦ ?_⟩
    rw [fun_iteratedFDeriv_sub_apply contDiffAt_const
      ((hG u).contDiffAt.of_le (by exact_mod_cast hl))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hC l hl x))
    rcases l with _ | l
    · simp
    · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)]
  choose C hC using hrow
  exact ⟨2 ^ (m * Fintype.card κ) * ∏ u, C u, fun l hl x ↦
    norm_iteratedFDeriv_prod_le_of_forall_le Finset.univ (fun u _ ↦ contDiff_const.sub (hG u))
      (k := m) le_rfl (fun u _ l hl ↦ hC u l hl x) l hl⟩

end TauCeti

namespace MeasureTheory.Measure

/-- **Smoothing a min–max event.** For a finite measure `μ` and measurable real functions
`f u t`, the integrals of the smooth cutoffs `∏ u, (1 - ∏ t, ψ ((n + 1) (τ u t - f u t)))` converge
to the measure of `{x | ∀ u, ∃ t, τ u t ≤ f u t x}`, the event that in every row `u`
some `f u t` reaches its threshold `τ u t`. -/
theorem tendsto_integral_prod_one_sub_prod_smoothTransition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : κ → ι → X → ℝ} (hf : ∀ u t, Measurable (f u t))
    (τ : κ → ι → ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ x, ∏ u, (1 - ∏ t, Real.smoothTransition ((n + 1) * (τ u t - f u t x))) ∂μ) atTop
      (𝓝 (μ.real {x | ∀ u, ∃ t, τ u t ≤ f u t x})) := by
  set A : Set X := {x | ∀ u, ∃ t, τ u t ≤ f u t x}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iUnion fun t ↦
      measurableSet_le measurable_const (hf u t)
  -- The smooth cutoffs converge pointwise to the indicator of `A`: the `u`-th factor tends to the
  -- indicator of the complement of `{x | ∀ t, f u t x < τ u t}`.
  have hpt (x : X) :
      Tendsto (fun n : ℕ ↦ ∏ u, (1 - ∏ t, Real.smoothTransition ((n + 1) * (τ u t - f u t x))))
        atTop (𝓝 (A.indicator 1 x)) := by
    have hu (u : κ) : Tendsto (fun n : ℕ ↦
        1 - ∏ t, Real.smoothTransition ((n + 1) * (τ u t - f u t x))) atTop
        (𝓝 ({x | ∀ t, 0 < τ u t - f u t x}ᶜ.indicator 1 x)) := by
      rw [Set.indicator_compl, Pi.sub_apply, Pi.one_apply]
      simpa only [sub_zero] using (Real.smoothTransition.tendsto_prod_indicator
        (fun t x ↦ τ u t - f u t x) (fun _ ↦ 0) x).const_sub 1
    have h : ∏ u, {x | ∀ t, 0 < τ u t - f u t x}ᶜ.indicator (1 : X → ℝ) x = A.indicator 1 x := by
      rw [prod_indicator_const_apply Finset.univ (fun u ↦ {x | ∀ t, 0 < τ u t - f u t x}ᶜ) 1 x,
        one_pow]
      congr 1
      ext x
      simp [A]
    rw [← h]
    exact tendsto_finsetProd _ fun u _ ↦ hu u
  -- The cutoffs take values in `[0, 1]`, so dominated convergence applies.
  rw [← integral_indicator_one hA]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hpt)
  · exact (Finset.measurable_prod _ fun u _ ↦ measurable_const.sub
      (Finset.measurable_prod _ fun t _ ↦ Real.smoothTransition.continuous.measurable.comp
        ((measurable_const.sub (hf u t)).const_mul _))).aestronglyMeasurable
  · rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ ?_
    have h₀ := Finset.prod_nonneg fun t (_ : t ∈ Finset.univ) ↦
      Real.smoothTransition.nonneg ((n + 1) * (τ u t - f u t x))
    have h₁ := Finset.prod_le_one₀ (fun t (_ : t ∈ Finset.univ) ↦
      Real.smoothTransition.nonneg ((n + 1) * (τ u t - f u t x)))
        fun t _ ↦ Real.smoothTransition.le_one _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

end MeasureTheory.Measure
