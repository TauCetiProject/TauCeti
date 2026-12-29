/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ElementaryDifferentials
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Combinatorics.ButcherTree.Finite
import TauCeti.Combinatorics.ButcherTree.Ordering

/-!
# B-series and the exact flow

For a vector field `f : E → E` on a real normed space, a coefficient function `a` on the rooted
trees and the empty tree `∅`, and an order `N`, the truncated *B-series* is

  `B_N(a, y) = a(∅) y + ∑_{1 ≤ |t| ≤ N} (h^|t| a(t) / σ(t)) F(t)(y)`,

with `F(t)` the elementary differentials of `f` and `σ` the symmetry. The empty tree is written
`none` in `Option ButcherTree`. The main theorem is that the solution of `u' = f(u)` is a B-series,
with coefficients `e(∅) = 1` and `e(t) = 1/γ(t)`, `γ` the density: for `f` of class `C^N`,

  `u(h) = B_N(e, u(0)) + O(h^(N + 1))`.

The proof is by induction on `N`. Over ordered trees `τ` the B-series has the coefficients
`c(τ) = 1/(w(τ) γ(τ))`, with `w` the ordered weight. If `u(h) = u(0) + P(h) + O(h^N)` with `P` the
sum over the trees of order less than `N`, then Taylor's formula for `f` at `u(0)` and the expansion
of `f⁽ᵐ⁾(u(0))(P(h), …, P(h))/m!` over the `m`-tuples of trees give
`u'(h) = f(u(h)) = ∑_{|τ| ≤ N} |τ| h^(|τ| - 1) c(τ) F(τ)(u(0)) + O(h^N)`, since a tuple is the
family of children of one tree. Integration gives the next order.

## Main declarations

* `TauCeti.bSeries a f N h y`: the B-series truncated after order `N`.
* `TauCeti.exactCoeff`: the coefficients `1` and `1/γ(t)` of the exact flow.

## Main results

* `TauCeti.bSeries_zero`, `TauCeti.bSeries_succ`, `TauCeti.bSeries_zero_step`,
  `TauCeti.bSeries_congr`: the truncations, the step `0`, and the dependence on the coefficients.
* `TauCeti.isBigO_sub_bSeries_exactCoeff`: the solution of `u' = f(u)` is its B-series up to
  `O(h^(N + 1))`, for `f` of class `C^N` at `u(0)`.

## References

* E. Hairer, S. P. Nørsett, G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Theorem II.2.6, p. 148.
* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Theorem III.1.3, p. 53, (1.26)–(1.27) and Definition III.1.8, pp. 57–58.
-/

public section

open Asymptotics Filter Finset Topology
open scoped Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {y : E}

/-! ### B-series -/

/-- The B-series of the vector field `f` with coefficients `a`, truncated after order `N`:
`a(∅) y + ∑_{1 ≤ |t| ≤ N} (h^|t| a(t)/σ(t)) F(t)(y)`, where the empty tree `∅` is `none`. -/
noncomputable def bSeries (a : Option ButcherTree → ℝ) (f : E → E) (N : ℕ) (h : ℝ) (y : E) : E :=
  a none • y + ∑ n ∈ Icc 1 N, ∑ᶠ t : {t : ButcherTree // t.order = n},
    (h ^ n * a (some t) / (t : ButcherTree).symmetry) • (t : ButcherTree).differential ℝ f y

/-- Unfolds `TauCeti.bSeries`. -/
theorem bSeries_def (a : Option ButcherTree → ℝ) (f : E → E) (N : ℕ) (h : ℝ) (y : E) :
    bSeries a f N h y = a none • y + ∑ n ∈ Icc 1 N, ∑ᶠ t : {t : ButcherTree // t.order = n},
      (h ^ n * a (some t) / (t : ButcherTree).symmetry) • (t : ButcherTree).differential ℝ f y :=
  (rfl)

/-- Truncated at order `0`, a B-series is the term `a(∅) y` of the empty tree. -/
@[simp]
theorem bSeries_zero (a : Option ButcherTree → ℝ) (f : E → E) (h : ℝ) (y : E) :
    bSeries a f 0 h y = a none • y := by
  simp [bSeries_def]

/-- The next truncation of a B-series adds the trees of order `N + 1`. -/
theorem bSeries_succ (a : Option ButcherTree → ℝ) (f : E → E) (N : ℕ) (h : ℝ) (y : E) :
    bSeries a f (N + 1) h y = bSeries a f N h y + ∑ᶠ t : {t : ButcherTree // t.order = N + 1},
      (h ^ (N + 1) * a (some t) / (t : ButcherTree).symmetry) •
        (t : ButcherTree).differential ℝ f y := by
  rw [bSeries_def, bSeries_def, sum_Icc_succ_top (by omega), add_assoc]

/-- At step size `0`, a B-series is the term `a(∅) y` of the empty tree. -/
@[simp]
theorem bSeries_zero_step (a : Option ButcherTree → ℝ) (f : E → E) (N : ℕ) (y : E) :
    bSeries a f N 0 y = a none • y := by
  rw [bSeries_def, add_eq_left]
  refine sum_eq_zero fun n hn ↦ ?_
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hn).1)]

/-- The B-series truncated after order `N` depends only on the coefficients of the empty tree and
of the trees of order at most `N`. -/
theorem bSeries_congr {a a' : Option ButcherTree → ℝ} {N : ℕ} (h0 : a none = a' none)
    (h : ∀ t : ButcherTree, t.order ≤ N → a (some t) = a' (some t)) (f : E → E) (s : ℝ) (y : E) :
    bSeries a f N s y = bSeries a' f N s y := by
  rw [bSeries_def, bSeries_def, h0]
  congr 1
  refine sum_congr rfl fun n hn ↦ finsum_congr fun t ↦ ?_
  rw [h t (t.property.trans_le (mem_Icc.1 hn).2)]

/-- The B-series coefficients of the exact flow: `1` at the empty tree and `1/γ(t)` at a tree
`t`. -/
noncomputable def exactCoeff : Option ButcherTree → ℝ
  | none => 1
  | some t => 1 / t.density

/-- The coefficient of the empty tree is `1`. -/
@[simp]
theorem exactCoeff_none : exactCoeff none = 1 :=
  (rfl)

/-- The coefficient of a tree is the inverse of its density. -/
@[simp]
theorem exactCoeff_some (t : ButcherTree) : exactCoeff (some t) = 1 / t.density :=
  (rfl)

/-! ### B-series over ordered trees -/

/-- The ordered trees of order at most `n`. -/
private noncomputable def treesLE (n : ℕ) : Finset OrderedTree :=
  (OrderedTree.finite_setOf_order_le n).toFinset

private theorem mem_treesLE {n : ℕ} {τ : OrderedTree} : τ ∈ treesLE n ↔ τ.order ≤ n := by
  simp [treesLE]

/-- A B-series as a sum over ordered trees: the `ν(t) = w(t)/σ(t)` orderings of `t` have the same
elementary differential. -/
private theorem bSeries_eq_sum_treesLE (a : Option ButcherTree → ℝ) {N : ℕ}
    (hf : ContDiffAt ℝ (N - 1 : ℕ) f y) (h : ℝ) :
    bSeries a f N h y = a none • y + ∑ τ ∈ treesLE N,
      (h ^ τ.order * a (some (.mk τ)) / τ.orderedWeight) • τ.differential ℝ f y := by
  classical
  let X (t : ButcherTree) : E :=
    (h ^ t.order * a (some t) / t.symmetry) • t.differential ℝ f y
  let B : Finset ButcherTree := (ButcherTree.finite_setOf_order_le N).toFinset
  have hB (t : ButcherTree) : t ∈ B ↔ t.order ≤ N := by simp [B]
  rw [bSeries_def]
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ t ∈ B with t.order = n, X t := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hs : {t : ButcherTree | t.order = n} = ({t ∈ B | t.order = n} : Finset ButcherTree) := by
        ext t
        simpa [hB] using fun ht : t.order = n ↦ ht.trans_le (mem_Icc.1 hn).2
      rw [← finsum_mem_coe_finset, ← hs, ← finsum_subtype_eq_finsum_cond]
      exact finsum_congr fun t ↦ by simp only [X, t.property]
    _ = ∑ t ∈ B, X t :=
      sum_fiberwise_of_maps_to
        (fun t ht ↦ mem_Icc.2 ⟨t.one_le_order, (hB t).1 ht⟩) X
    _ = ∑ t ∈ B, ∑ τ ∈ treesLE N with ButcherTree.mk τ = t,
          (h ^ τ.order * a (some (.mk τ)) / τ.orderedWeight) • τ.differential ℝ f y := by
      refine sum_congr rfl fun t ht ↦ ?_
      have hcard : #{τ ∈ treesLE N | ButcherTree.mk τ = t} = t.orderingCount := by
        rw [ButcherTree.orderingCount_def, Nat.subtype_card]
        intro τ
        simp only [mem_filter, mem_treesLE, and_iff_right_iff_imp]
        rintro rfl
        simpa using (hB _).1 ht
      have hterm : ∀ τ ∈ ({τ ∈ treesLE N | ButcherTree.mk τ = t} : Finset OrderedTree),
          (h ^ τ.order * a (some (.mk τ)) / τ.orderedWeight) • τ.differential ℝ f y =
            (h ^ t.order * a (some t) / t.orderedWeight) • t.differential ℝ f y := by
        intro τ hτ
        obtain ⟨hτN, rfl⟩ := mem_filter.1 hτ
        rw [ButcherTree.order_mk, ButcherTree.orderedWeight_mk, ButcherTree.differential_mk τ
          (hf.of_le (by exact_mod_cast Nat.sub_le_sub_right (mem_treesLE.1 hτN) 1))]
      rw [sum_congr rfl hterm, sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hw := t.symmetry_mul_orderingCount
      have h₁ : (t.symmetry : ℝ) ≠ 0 := by exact_mod_cast t.symmetry_pos.ne'
      have h₂ : (t.orderingCount : ℝ) ≠ 0 := by exact_mod_cast t.orderingCount_pos.ne'
      simp only [X]
      rw [← hw, Nat.cast_mul]
      congr 1
      field_simp
    _ = _ := sum_fiberwise_of_maps_to (fun τ hτ ↦ (hB _).2 (by simpa using mem_treesLE.1 hτ)) _

/-! ### The expansion of the exact flow -/

/-- The coefficient `c(τ) = 1/(w(τ) γ(τ))` of the exact flow at an ordered tree. -/
private noncomputable def treeCoeff (τ : OrderedTree) : ℝ :=
  ((τ.orderedWeight * τ.density : ℕ) : ℝ)⁻¹

/-- `|τ| c(τ) = c(τ₁) ⋯ c(τ_m)/m!` for `τ = [τ₁, …, τ_m]`. -/
private theorem order_mul_treeCoeff_node (m : ℕ) (ch : Fin m → OrderedTree) :
    ((OrderedTree.node m ch).order : ℝ) * treeCoeff (.node m ch) =
      (m ! : ℝ)⁻¹ * ∏ i, treeCoeff (ch i) := by
  have h : ((OrderedTree.node m ch).order : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.1 (OrderedTree.one_le_order _))
  simp only [treeCoeff, OrderedTree.orderedWeight_node, OrderedTree.density_node, Nat.cast_mul,
    Nat.cast_prod, mul_inv, prod_mul_distrib, prod_inv_distrib]
  field_simp

/-- The nonconstant part `∑_{|τ| ≤ n} h^|τ| c(τ) F(τ)(y)` of the B-series of the exact flow. -/
private noncomputable def flowSum (f : E → E) (y : E) (n : ℕ) (h : ℝ) : E :=
  ∑ τ ∈ treesLE n, (h ^ τ.order * treeCoeff τ) • τ.differential ℝ f y

/-- The derivative of the term of `τ` in `flowSum`. -/
private noncomputable def derivTerm (f : E → E) (y : E) (h : ℝ) (τ : OrderedTree) : E :=
  (h ^ (τ.order - 1) * (τ.order * treeCoeff τ)) • τ.differential ℝ f y

private theorem hasDerivAt_flowSum (n : ℕ) (h : ℝ) :
    HasDerivAt (flowSum f y n) (∑ τ ∈ treesLE n, derivTerm f y h τ) h := by
  refine HasDerivAt.fun_sum fun τ _ ↦ ?_
  refine (((hasDerivAt_pow τ.order h).mul_const (treeCoeff τ)).smul_const _).congr_deriv ?_
  rw [derivTerm]
  congr 1
  ring

private theorem flowSum_zero (n : ℕ) : flowSum f y n 0 = 0 :=
  sum_eq_zero fun τ _ ↦ by
    rw [zero_pow (Nat.one_le_iff_ne_zero.1 τ.one_le_order), zero_mul, zero_smul]

/-- The Taylor polynomial of `f` at `y`, evaluated at the partial sum of order `n`, is the sum of
the terms `derivTerm` over the trees whose root has at most `n` children, each of order at most
`n`. -/
private theorem sum_iteratedFDeriv_flowSum (n : ℕ) (h : ℝ) :
    ∑ m ∈ range (n + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ flowSum f y n h) =
      ∑ p ∈ (range (n + 1)).sigma fun m ↦ Fintype.piFinset fun _ : Fin m ↦ treesLE n,
        derivTerm f y h (.node p.1 p.2) := by
  rw [sum_sigma]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [flowSum]
  rw [ContinuousMultilinearMap.map_sum_finset, smul_sum]
  refine sum_congr rfl fun ch _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_smul, derivTerm, order_mul_treeCoeff_node,
    OrderedTree.differential_node, OrderedTree.order_node, Nat.add_sub_cancel_left,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 1
  ring

/-- Up to `O(h^(n + 1))`, the Taylor polynomial of `f` at the partial sum of order `n` is the
derivative of the partial sum of order `n + 1`. -/
private theorem isBigO_sum_iteratedFDeriv_flowSum_sub (f : E → E) (y : E) (n : ℕ) :
    (fun h ↦ ∑ m ∈ range (n + 1),
        (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ flowSum f y n h) -
      ∑ τ ∈ treesLE (n + 1), derivTerm f y h τ) =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
  classical
  -- the trees with at most `n` children, each of order at most `n`
  let T : Finset OrderedTree :=
    ((range (n + 1)).sigma fun m ↦ Fintype.piFinset fun _ : Fin m ↦ treesLE n).image
      fun p ↦ .node p.1 p.2
  have hsub : treesLE (n + 1) ⊆ T := by
    rintro ⟨m, ch⟩ hτ
    rw [mem_treesLE] at hτ
    refine mem_image.2 ⟨⟨m, ch⟩, mem_sigma.2 ⟨mem_range.2 ?_,
      Fintype.mem_piFinset.2 fun i ↦ ?_⟩, rfl⟩
    · exact (OrderedTree.lt_order_node m ch).trans_le hτ
    · exact mem_treesLE.2 (Nat.lt_succ_iff.1
        ((OrderedTree.order_child_lt_order_node m ch i).trans_le hτ))
  have hsum (h : ℝ) : ∑ m ∈ range (n + 1),
        (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f y (fun _ ↦ flowSum f y n h) -
      ∑ τ ∈ treesLE (n + 1), derivTerm f y h τ =
        ∑ τ ∈ T \ treesLE (n + 1), derivTerm f y h τ := by
    rw [sum_iteratedFDeriv_flowSum, sub_eq_iff_eq_add, sum_sdiff hsub, sum_image]
    rintro ⟨m, ch⟩ _ ⟨m', ch'⟩ _ heq
    cases heq
    rfl
  simp only [hsum]
  refine IsBigO.fun_sum fun τ hτ ↦ ?_
  have hle : n + 1 ≤ τ.order - 1 := by
    have := mt mem_treesLE.2 (mem_sdiff.1 hτ).2
    omega
  simp only [derivTerm, mul_smul]
  exact (isBigO_smul_const_self _ _ (norm_smul_le · _)).trans (isBigO_pow_pow_nhds_zero_of_le hle)

/-- A curve that vanishes at `0` and has derivative `O(h^n)` is `O(h^(n + 1))`. -/
private theorem isBigO_pow_succ_of_hasDerivAt {g g' : ℝ → E} {n : ℕ}
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (h0 : g 0 = 0)
    (hg' : g' =O[𝓝 0] fun h ↦ h ^ n) : g =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
  obtain ⟨C, hC, hb⟩ := hg'.exists_nonneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and hb.bound)
  refine .of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
  have hs : ∀ t ∈ Metric.closedBall (0 : ℝ) ‖h‖, t ∈ Metric.ball (0 : ℝ) r := fun t ht ↦
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ht).trans_lt (mem_ball_zero_iff.1 hh))
  have hmv := (convex_closedBall (0 : ℝ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C * ‖h‖ ^ n) (fun t ht ↦ (hball t (hs t ht)).1.hasDerivWithinAt)
    (fun t ht ↦ (hball t (hs t ht)).2.trans (by
      rw [norm_pow]
      gcongr
      exact mem_closedBall_zero_iff.1 ht))
    (Metric.mem_closedBall_self (norm_nonneg h)) (mem_closedBall_zero_iff.2 le_rfl)
  rwa [h0, sub_zero, sub_zero, mul_assoc, ← pow_succ, ← norm_pow] at hmv

/-- The solution of `u' = f(u)` over ordered trees. -/
private theorem isBigO_sub_sub_flowSum {u : ℝ → E}
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) (n : ℕ) (hf : ContDiffAt ℝ n f (u 0)) :
    (fun h ↦ u h - u 0 - flowSum f (u 0) n h) =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
  have hu1 : (fun h ↦ u h - u 0) =O[𝓝 0] fun h ↦ h := by
    simpa using hu.self_of_nhds.isBigO_sub
  induction n with
  | zero =>
    have h0 : treesLE 0 = ∅ := eq_empty_of_forall_notMem fun τ hτ ↦
      absurd (τ.one_le_order.trans (mem_treesLE.1 hτ)) (by simp)
    simpa [flowSum, h0] using hu1
  | succ n ih =>
    have ih := ih (hf.of_le (by exact_mod_cast n.le_succ))
    refine isBigO_pow_succ_of_hasDerivAt (hu.mono fun t ht ↦
      (ht.sub_const (u 0)).sub (hasDerivAt_flowSum (n + 1) t)) (by simp [flowSum_zero]) ?_
    -- Taylor's formula for `f` along `u`
    let Q (v : E) : E := ∑ m ∈ range (n + 1), (m ! : ℝ)⁻¹ • iteratedFDeriv ℝ m f (u 0) fun _ ↦ v
    have h₁ : (fun h ↦ f (u h) - Q (u h - u 0)) =O[𝓝 0] fun h ↦ h ^ (n + 1) :=
      ((ContDiffAt.isBigO_sub_sum_iteratedFDeriv (n := n) (by exact_mod_cast hf)).comp_tendsto
        hu.self_of_nhds.continuousAt).trans (hu1.norm_left.pow (n + 1))
    -- the Taylor polynomial at `u(h) - u(0)` and at the partial sum
    have hQ : ContDiff ℝ 1 Q := .sum fun m _ ↦ .const_smul _
      ((iteratedFDeriv ℝ m f (u 0)).contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id))
    have hδ : Tendsto (fun h ↦ (u h - u 0, flowSum f (u 0) n h)) (𝓝 0) (𝓝 (0, 0)) := by
      refine .prodMk_nhds ?_ ?_
      · simpa using hu.self_of_nhds.continuousAt.tendsto.sub_const (u 0)
      · simpa [flowSum_zero] using (hasDerivAt_flowSum (f := f) (y := u 0) n 0).continuousAt.tendsto
    have h₂ : (fun h ↦ Q (u h - u 0) - Q (flowSum f (u 0) n h)) =O[𝓝 0] fun h ↦ h ^ (n + 1) :=
      ((hQ.hasStrictFDerivAt (x := 0) one_ne_zero).isBigO_sub.comp_tendsto hδ).trans ih
    refine ((h₁.add h₂).add (isBigO_sum_iteratedFDeriv_flowSum_sub f (u 0) n)).congr_left
      fun h ↦ ?_
    simp only [Q]
    abel

/-- **The exact flow is a B-series.** If `u' = f(u)` near `0` and `f` is of class `C^N` at `u(0)`,
then `u(h) = B_N(e, u(0)) + O(h^(N + 1))` as `h → 0`, with the coefficients `e(∅) = 1` and
`e(t) = 1/γ(t)`. -/
theorem isBigO_sub_bSeries_exactCoeff {N : ℕ} {u : ℝ → E} (hf : ContDiffAt ℝ N f (u 0))
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (f (u t)) t) :
    (fun h ↦ u h - bSeries exactCoeff f N h (u 0)) =O[𝓝 0] fun h ↦ h ^ (N + 1) := by
  refine (isBigO_sub_sub_flowSum hu N hf).congr_left fun h ↦ ?_
  rw [bSeries_eq_sum_treesLE _ (hf.of_le (by exact_mod_cast N.sub_le 1)), exactCoeff_none, one_smul,
    sub_sub, flowSum]
  congr 2
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [exactCoeff_some, ButcherTree.density_mk, treeCoeff, Nat.cast_mul]
  congr 1
  field_simp

end TauCeti
