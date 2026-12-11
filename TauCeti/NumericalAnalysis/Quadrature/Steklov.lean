/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumericalAnalysis.Quadrature.Weights

/-!
# Steklov's theorem on the convergence of positive quadrature rules

A quadrature rule for a finite measure `μ` replaces `∫ t, f t ∂μ` by a finite sum
`∑ i, w i • f (x i)` with weights `w i` and nodes `x i`. This file proves that a family of rules
with eventually nonnegative weights converges for every continuous function on `[a, b]` as soon as
it converges on a dense set of continuous functions, in particular as soon as it converges on, or is
eventually exact on, every polynomial (R. Kress, *Linear Integral Equations*, 3rd ed., Applied
Mathematical Sciences 82, Springer, 2014, Corollary 12.5, p. 222).

The rules are indexed by an arbitrary type `ι` with a filter `l`, and the nodes of the rule `n` by
an arbitrary finite type `κ n`.

## Main results

* `TauCeti.norm_sum_smul_sub_integral_le`: the error of a rule on `f` is bounded by its error on
  `g` plus `(∑ i, |w i| + μ.real univ) * ε` when `‖f - g‖ ≤ ε` on a set that contains the nodes
  and carries `μ`.
* `TauCeti.tendsto_sum_smul_of_forall_exists_approx`: rules with bounded sums `∑ i, |w i|`
  converge on every function that is uniformly approximated by functions on which they converge.
* `TauCeti.tendsto_sum_iff_of_nonneg`: Steklov's theorem. Rules with eventually nonnegative
  weights and nodes eventually in `[a, b]` converge for every continuous function on `[a, b]` if and
  only if they converge on a dense subset of `C(Set.Icc a b, ℝ)`.
* `TauCeti.tendsto_sum_of_nonneg_of_tendsto_polynomial`,
  `TauCeti.tendsto_sum_of_nonneg_of_exact`: the polynomial forms.
-/

public section

open MeasureTheory Filter Topology Set Polynomial

namespace TauCeti

section General

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

/-- The error of a quadrature rule on `f` is at most its error on `g` plus
`(∑ i, |w i| + μ.real univ) * ε`, when `‖f t - g t‖ ≤ ε` on a set `K` that contains the nodes and
carries the measure. -/
theorem norm_sum_smul_sub_integral_le {κ : Type*} [Fintype κ] {w : κ → ℝ} {x : κ → X}
    (hμ : ∀ᵐ t ∂μ, t ∈ K) (hx : ∀ i, x i ∈ K) {f g : X → E} (hf : Integrable f μ)
    (hg : Integrable g μ) {ε : ℝ} (hfg : ∀ t ∈ K, ‖f t - g t‖ ≤ ε) :
    ‖∑ i, w i • f (x i) - ∫ t, f t ∂μ‖ ≤
      (∑ i, |w i| + μ.real univ) * ε + ‖∑ i, w i • g (x i) - ∫ t, g t ∂μ‖ := by
  have hsum : ‖∑ i, w i • f (x i) - ∑ i, w i • g (x i)‖ ≤ (∑ i, |w i|) * ε := by
    simpa [Real.norm_eq_abs] using
      norm_sum_smul_sub_smul_le (s := Finset.univ) (a := w) (fun i _ ↦ hfg _ (hx i))
  have hint : ‖(∫ t, f t ∂μ) - ∫ t, g t ∂μ‖ ≤ ε * μ.real univ := by
    rw [← integral_sub hf hg]
    exact norm_integral_le_of_norm_le_const (hμ.mono hfg)
  have heq : ∑ i, w i • f (x i) - ∫ t, f t ∂μ =
      (∑ i, w i • f (x i) - ∑ i, w i • g (x i)) + (∑ i, w i • g (x i) - ∫ t, g t ∂μ) -
        ((∫ t, f t ∂μ) - ∫ t, g t ∂μ) := by
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (∑ i, w i • f (x i) - ∑ i, w i • g (x i))
    (∑ i, w i • g (x i) - ∫ t, g t ∂μ)
  linarith

variable {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ n, Fintype (κ n)]
  {w : ∀ n, κ n → ℝ} {x : ∀ n, κ n → X}

/-- Quadrature rules whose nodes eventually lie in a set `K` carrying the measure, and whose sums
`∑ i, |w n i|` are bounded, converge on every function `f` that can be approximated on `K` to
within every `ε > 0` by an integrable function on which they converge. -/
theorem tendsto_sum_smul_of_forall_exists_approx (hμ : ∀ᵐ t ∂μ, t ∈ K)
    (hx : ∀ᶠ n in l, ∀ i, x n i ∈ K) (hw : IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i|)
    {f : X → E}
    (happrox : ∀ ε > 0, ∃ g : X → E, Integrable g μ ∧ (∀ t ∈ K, ‖f t - g t‖ ≤ ε) ∧
      Tendsto (fun n ↦ ∑ i, w n i • g (x n i)) l (𝓝 (∫ t, g t ∂μ))) :
    Tendsto (fun n ↦ ∑ i, w n i • f (x n i)) l (𝓝 (∫ t, f t ∂μ)) := by
  have hf : Integrable f μ := integrable_of_forall_exists_norm_sub_le fun ε hε ↦
    let ⟨g, hg, hfg, _⟩ := happrox ε hε
    ⟨g, hg, hμ.mono hfg⟩
  obtain ⟨C, hC⟩ := hw.eventually_le
  have : 0 < |C| + μ.real univ + 1 := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨g, hg, hfg, hlim⟩ := happrox (ε / (2 * (|C| + μ.real univ + 1))) (by positivity)
  filter_upwards [hx, hC, Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε)] with n hxn hCn hn
  have h1 := norm_sum_smul_sub_integral_le (w := w n) hμ hxn hf hg hfg
  have h2 : (∑ i, |w n i| + μ.real univ) * (ε / (2 * (|C| + μ.real univ + 1))) ≤ ε / 2 := by
    calc (∑ i, |w n i| + μ.real univ) * (ε / (2 * (|C| + μ.real univ + 1)))
        ≤ (|C| + μ.real univ + 1) * (ε / (2 * (|C| + μ.real univ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm] at hn ⊢
  linarith

end General

section Interval

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {ι : Type*} {l : Filter ι}
  {κ : ι → Type*} [∀ n, Fintype (κ n)] {w x : ∀ n, κ n → ℝ}

/-- **Steklov's theorem.** Let `μ` be a finite measure carried by `[a, b]`. Quadrature rules with
eventually nonnegative weights and nodes eventually in `[a, b]` converge to `∫ t, f t ∂μ` for every
function `f` continuous on `[a, b]` if and only if they converge on a dense subset `D` of
`C(Set.Icc a b, ℝ)`, whose elements enter through `Set.IccExtend`. -/
theorem tendsto_sum_iff_of_nonneg (hab : a ≤ b) (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ᶠ n in l, ∀ i, x n i ∈ Icc a b) (hw : ∀ᶠ n in l, ∀ i, 0 ≤ w n i) {D : Set C(Icc a b, ℝ)}
    (hD : Dense D) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) l (𝓝 (∫ t, f t ∂μ))) ↔
      ∀ g ∈ D, Tendsto (fun n ↦ ∑ i, w n i * IccExtend hab g (x n i)) l
        (𝓝 (∫ t, IccExtend hab g t ∂μ)) := by
  refine ⟨fun h g _ ↦ h _ (g.continuous.Icc_extend').continuousOn, fun h f hf ↦ ?_⟩
  have hint {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : Integrable u μ :=
    Measure.restrict_eq_self_of_ae_mem hμ ▸ hu.integrableOn_compact isCompact_Icc
  -- an element of `D` bounded below by `1 / 2` bounds the weight sums
  obtain ⟨g₀, hg₀D, hg₀⟩ := hD.exists_dist_lt (1 : C(Icc a b, ℝ)) (half_pos one_pos)
  have hbdd : IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i| := by
    refine isBoundedUnder_sum_abs_of_nonneg_of_isBoundedUnder (c := 1 / 2) hw
      (by norm_num) (hx.mono fun n hxn i ↦ ?_) (h g₀ hg₀D).isBoundedUnder_le
    have := (ContinuousMap.dist_apply_le_dist (f := (1 : C(Icc a b, ℝ))) (g := g₀)
      ⟨x n i, hxn i⟩).trans_lt hg₀
    rw [IccExtend_of_mem hab _ (hxn i)]
    rw [ContinuousMap.one_apply, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  refine tendsto_sum_smul_of_forall_exists_approx hμ hx hbdd
    fun ε hε ↦ ?_
  obtain ⟨g, hgD, hg⟩ := hD.exists_dist_lt
    (⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(Icc a b, ℝ)) hε
  refine ⟨IccExtend hab g, hint (g.continuous.Icc_extend').continuousOn, fun t ht ↦ ?_,
    h g hgD⟩
  rw [IccExtend_of_mem hab _ ht, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans hg.le

/-- Quadrature rules with eventually nonnegative weights and nodes eventually in `[a, b]` that
converge on every polynomial converge for every function continuous on `[a, b]`. -/
theorem tendsto_sum_of_nonneg_of_tendsto_polynomial (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ᶠ n in l, ∀ i, x n i ∈ Icc a b) (hw : ∀ᶠ n in l, ∀ i, 0 ≤ w n i)
    (hp : ∀ p : ℝ[X], Tendsto (fun n ↦ ∑ i, w n i * p.eval (x n i)) l (𝓝 (∫ t, p.eval t ∂μ)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) l (𝓝 (∫ t, f t ∂μ)) := by
  have hint {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : Integrable u μ :=
    Measure.restrict_eq_self_of_ae_mem hμ ▸ hu.integrableOn_compact isCompact_Icc
  have hbdd : IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i| :=
    isBoundedUnder_sum_abs_of_nonneg_of_isBoundedUnder
      (g := fun n i ↦ (1 : ℝ[X]).eval (x n i)) hw one_pos
      (Eventually.of_forall fun n i ↦ by rw [eval_one]) (hp 1).isBoundedUnder_le
  refine tendsto_sum_smul_of_forall_exists_approx hμ hx hbdd
    fun ε hε ↦ ?_
  obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn a b f hf ε hε
  refine ⟨fun t ↦ p.eval t, hint p.continuous.continuousOn, fun t ht ↦ ?_, hp p⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (hpf t ht).le

/-- Quadrature rules with eventually nonnegative weights and nodes eventually in `[a, b]` that are
eventually exact on every polynomial converge for every function continuous on `[a, b]`. -/
theorem tendsto_sum_of_nonneg_of_exact (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ᶠ n in l, ∀ i, x n i ∈ Icc a b) (hw : ∀ᶠ n in l, ∀ i, 0 ≤ w n i)
    (hexact : ∀ p : ℝ[X], ∀ᶠ n in l, ∫ t, p.eval t ∂μ = ∑ i, w n i * p.eval (x n i))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) l (𝓝 (∫ t, f t ∂μ)) :=
  tendsto_sum_of_nonneg_of_tendsto_polynomial hμ hx hw
    (fun p ↦ tendsto_const_nhds.congr' (hexact p)) hf

end Interval

end TauCeti
