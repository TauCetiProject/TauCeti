/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.UniformApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Steklov's theorem on the convergence of positive quadrature rules

A quadrature rule for a finite measure `μ` replaces `∫ t, f t ∂μ` by a finite sum
`∑ i, w i • f (x i)` with weights `w i` and nodes `x i`. This file proves that a family of rules
with nonnegative weights converges for every continuous function on `[a, b]` as soon as it
converges on a dense set of continuous functions, in particular as soon as it converges on, or is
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
* `TauCeti.isBoundedUnder_sum_abs_of_nonneg_of_tendsto`: nonnegative weights have bounded sums
  when the rules converge on values bounded below by a positive constant.
* `TauCeti.tendsto_sum_iff_of_nonneg`: Steklov's theorem. Rules with nonnegative weights and
  nodes in `[a, b]` converge for every continuous function on `[a, b]` if and only if they
  converge on a dense subset of `C(Set.Icc a b, ℝ)`.
* `TauCeti.tendsto_sum_of_nonneg_of_tendsto_polynomial`,
  `TauCeti.tendsto_sum_of_nonneg_of_exact`: the polynomial forms.
-/

public section

open MeasureTheory Filter Topology Set Polynomial

namespace TauCeti

section Weights

variable {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ n, Fintype (κ n)] {w : ∀ n, κ n → ℝ}

/-- If the weights `w n i` are eventually nonnegative and the sums `∑ i, w n i * g n i` converge
for values `g n i` that are eventually bounded below by a constant `c > 0`, then the sums
`∑ i, |w n i|` are bounded. -/
theorem isBoundedUnder_sum_abs_of_nonneg_of_tendsto (hw : ∀ᶠ n in l, ∀ i, 0 ≤ w n i)
    {g : ∀ n, κ n → ℝ} {c : ℝ} (hc : 0 < c) (hg : ∀ᶠ n in l, ∀ i, c ≤ g n i) {L : ℝ}
    (h : Tendsto (fun n ↦ ∑ i, w n i * g n i) l (𝓝 L)) :
    IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i| := by
  obtain ⟨B, hB⟩ := h.isBoundedUnder_le.eventually_le
  refine isBoundedUnder_of_eventually_le (a := c⁻¹ * B) ?_
  filter_upwards [hw, hg, hB] with n hwn hgn hBn
  rw [le_inv_mul_iff₀ hc, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hBn
  rw [abs_of_nonneg (hwn i), mul_comm]
  exact mul_le_mul_of_nonneg_left (hgn i) (hwn i)

end Weights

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
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfg _ (hx i)) (abs_nonneg _)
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
nonnegative weights and nodes in `[a, b]` converge to `∫ t, f t ∂μ` for every function `f`
continuous on `[a, b]` if and only if they converge on a dense subset `D` of `C(Set.Icc a b, ℝ)`,
whose elements enter through `Set.IccExtend`. -/
theorem tendsto_sum_iff_of_nonneg (hab : a ≤ b) (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ n i, x n i ∈ Icc a b) (hw : ∀ n i, 0 ≤ w n i) {D : Set C(Icc a b, ℝ)}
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
    refine isBoundedUnder_sum_abs_of_nonneg_of_tendsto (c := 1 / 2) (Eventually.of_forall hw)
      (by norm_num) (Eventually.of_forall fun n i ↦ ?_) (h g₀ hg₀D)
    have := (ContinuousMap.dist_apply_le_dist (f := (1 : C(Icc a b, ℝ))) (g := g₀)
      ⟨x n i, hx n i⟩).trans_lt hg₀
    rw [IccExtend_of_mem hab _ (hx n i)]
    rw [ContinuousMap.one_apply, Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  refine tendsto_sum_smul_of_forall_exists_approx hμ (Eventually.of_forall hx) hbdd
    fun ε hε ↦ ?_
  obtain ⟨g, hgD, hg⟩ := hD.exists_dist_lt
    (⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(Icc a b, ℝ)) hε
  refine ⟨IccExtend hab g, hint (g.continuous.Icc_extend').continuousOn, fun t ht ↦ ?_,
    h g hgD⟩
  rw [IccExtend_of_mem hab _ ht, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans hg.le

/-- Quadrature rules with nonnegative weights and nodes in `[a, b]` that converge on every
polynomial converge for every function continuous on `[a, b]`. -/
theorem tendsto_sum_of_nonneg_of_tendsto_polynomial (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ n i, x n i ∈ Icc a b) (hw : ∀ n i, 0 ≤ w n i)
    (hp : ∀ p : ℝ[X], Tendsto (fun n ↦ ∑ i, w n i * p.eval (x n i)) l (𝓝 (∫ t, p.eval t ∂μ)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) l (𝓝 (∫ t, f t ∂μ)) := by
  have hint {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : Integrable u μ :=
    Measure.restrict_eq_self_of_ae_mem hμ ▸ hu.integrableOn_compact isCompact_Icc
  have hbdd : IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i| :=
    isBoundedUnder_sum_abs_of_nonneg_of_tendsto (g := fun n i ↦ (1 : ℝ[X]).eval (x n i))
      (Eventually.of_forall hw) one_pos (Eventually.of_forall fun n i ↦ by rw [eval_one]) (hp 1)
  refine tendsto_sum_smul_of_forall_exists_approx hμ (Eventually.of_forall hx) hbdd
    fun ε hε ↦ ?_
  obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn a b f hf ε hε
  refine ⟨fun t ↦ p.eval t, hint p.continuous.continuousOn, fun t ht ↦ ?_, hp p⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (hpf t ht).le

/-- Quadrature rules with nonnegative weights and nodes in `[a, b]` that are eventually exact on
every polynomial converge for every function continuous on `[a, b]`. -/
theorem tendsto_sum_of_nonneg_of_exact (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ n i, x n i ∈ Icc a b) (hw : ∀ n i, 0 ≤ w n i)
    (hexact : ∀ p : ℝ[X], ∀ᶠ n in l, ∫ t, p.eval t ∂μ = ∑ i, w n i * p.eval (x n i))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n ↦ ∑ i, w n i * f (x n i)) l (𝓝 (∫ t, f t ∂μ)) :=
  tendsto_sum_of_nonneg_of_tendsto_polynomial hμ hx hw
    (fun p ↦ tendsto_const_nhds.congr' (hexact p)) hf

end Interval

end TauCeti
