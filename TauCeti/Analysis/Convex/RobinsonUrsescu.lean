/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.MetricRegularity
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Convex.Topology.InfiniteSum
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Baire.Absorbent

/-!
# The Robinson–Ursescu theorem

Let `T : E → Set F` be a set-valued map between real normed spaces whose graph
`{p | p.2 ∈ T p.1}` is closed and convex, and let `y₀ ∈ T x₀`. Suppose that `E` is complete and
that `F` is a Baire space (for instance complete). The Robinson–Ursescu theorem
(`TauCeti.mem_interior_range_iff_exists_metricallyRegularAt`) states that `T` is metrically
regular at `x₀` for `y₀` with some modulus exactly when `y₀` is an interior point of the range
`⋃ x, T x` of `T`. For instance, `T x = {y | y - A x ∈ C}`, for a bounded linear map `A` and a
closed convex set `C`, describes a convex constraint system. Applied to `T x = {A x}`, whose graph
is a closed subspace, the theorem contains the Banach open mapping theorem.

The proof has three steps.

* Baire's theorem, applied to the closed convex absorbent set of displacements `v` with
  `y₀ + v ∈ closure (T (ball x₀ 1))` intersected with its negative, makes the closure of
  `T (ball x₀ 1)` a neighbourhood of `y₀`.
* Convexity and completeness remove the closure (the Robinson–Ursescu lemma,
  `TauCeti.ball_subset_biUnion_closedBall_of_ball_subset_closure`): if `ball y₀ δ` lies in the
  closure of `T (ball x₀ r)`, then `ball y₀ (δ / 2)` lies in `T (closedBall x₀ r)`. A point of
  `ball y₀ (δ / 2)` is the second component of an infinite convex combination, with weights
  `2⁻¹, 2⁻², …`, of graph points chosen by successive approximation; a closed convex set contains
  its infinite convex combinations (`Convex.mem_of_hasSum`). Recentred at each interior point,
  this covers the whole interior of the closure
  (`TauCeti.interior_closure_biUnion_ball_subset_biUnion_closedBall`).
* Convexity of the graph turns `ball y₀ η ⊆ T (closedBall x₀ r)` into linear openness with
  modulus `2 (r + s) / η` for every `s > 0` (`TauCeti.linearlyOpenAt_of_ball_subset_biUnion`),
  hence into metric regularity (`TauCeti.metricallyRegularAt_of_ball_subset_biUnion`): near
  `(x₀, y₀)`, a point `y` close to some `v ∈ T x` is reached from `(x, v)` along a segment towards
  a graph point over `closedBall x₀ r`.

The converse, that metric regularity makes `y₀` an interior point of the range, holds for every
set-valued map between pseudo-extended-metric spaces
(`TauCeti.MetricallyRegularAt.mem_interior_iUnion`).

## Main results

* `TauCeti.ball_subset_biUnion_closedBall_of_ball_subset_closure`: the Robinson–Ursescu lemma.
* `TauCeti.interior_closure_biUnion_ball_subset_biUnion_closedBall`: the Robinson–Ursescu lemma on
  the whole interior of the closure of the image of a ball.
* `TauCeti.linearlyOpenAt_of_ball_subset_biUnion`: a map with convex graph whose image of a ball
  about `x₀` covers a ball about `y₀ ∈ T x₀` is linearly open there, with an explicit modulus.
* `TauCeti.metricallyRegularAt_of_ball_subset_biUnion`: openness around a graph point of a map
  with convex graph gives metric regularity.
* `TauCeti.mem_interior_range_iff_exists_metricallyRegularAt`: the Robinson–Ursescu theorem.

## References

* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, Theorem 5B.4, p. 263.
* A. D. Ioffe, *Variational Analysis of Regular Mappings: Theory and Applications*, Springer,
  2017, Theorem 6.23, p. 260.
* S. M. Robinson, Regularity and stability for convex multivalued functions, *Mathematics of
  Operations Research* 1 (1976), 130–143.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998, Theorem 9.48,
  p. 390.
* C. Ursescu, Multifunctions with convex closed graph, *Czechoslovak Mathematical Journal* 25
  (1975), 438–441.
-/

public section

open Filter Set Topology Metric
open scoped NNReal ENNReal Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : E → Set F} {x₀ : E} {y₀ : F}

omit [NormedSpace ℝ E] in
/-- The successive approximations of the Robinson–Ursescu lemma: if `ball y₀ δ` lies in the
closure of `⋃ x ∈ ball x₀ r, T x`, then for every `y` with `‖2 (y - y₀)‖ < δ` there are graph
points `(a k, b k)` over `ball x₀ r` and residuals `D k ∈ ball 0 δ`, starting from
`D 0 = 2 (y - y₀)`, with `D (k + 1) = 2 (y₀ + D k - b k)`. -/
private theorem exists_seq_of_ball_subset_closure {r δ : ℝ}
    (hδ : ball y₀ δ ⊆ closure (⋃ x ∈ ball x₀ r, T x)) {y : F} (hy : ‖(2 : ℝ) • (y - y₀)‖ < δ) :
    ∃ (a : ℕ → E) (b : ℕ → F) (D : ℕ → F), D 0 = (2 : ℝ) • (y - y₀) ∧ ∀ k, b k ∈ T (a k) ∧
      dist (a k) x₀ < r ∧ ‖D k‖ < δ ∧ D (k + 1) = (2 : ℝ) • (y₀ + D k - b k) := by
  -- One approximation step: a graph point over `ball x₀ r` within `δ / 2` of `y₀ + d`.
  have step (d : F) : ∃ p : E × F, ‖d‖ < δ →
      p.2 ∈ T p.1 ∧ dist p.1 x₀ < r ∧ ‖(2 : ℝ) • (y₀ + d - p.2)‖ < δ := by
    by_cases hd : ‖d‖ < δ
    · obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1
        (hδ (show y₀ + d ∈ ball y₀ δ by simpa using hd)) (δ / 2) (by linarith [norm_nonneg d])
      obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.1 hb
      refine ⟨(x, b), fun _ => ⟨hbx, hx, ?_⟩⟩
      dsimp only
      rw [norm_smul, Real.norm_two, ← dist_eq_norm]
      linarith
    · exact ⟨0, fun h => absurd h hd⟩
  choose P hP using step
  let D : ℕ → F := fun n => Nat.rec ((2 : ℝ) • (y - y₀)) (fun _ d => (2 : ℝ) • (y₀ + d - (P d).2)) n
  -- Both equations are the computation rules of `Nat.rec`.
  have hDs (n : ℕ) : D (n + 1) = (2 : ℝ) • (y₀ + D n - (P (D n)).2) := rfl
  have hD (n : ℕ) : ‖D n‖ < δ := by
    induction n with
    | zero => exact hy
    | succ n ih => exact hDs n ▸ (hP _ ih).2.2
  exact ⟨fun k => (P (D k)).1, fun k => (P (D k)).2, D, rfl, fun k =>
    ⟨(hP _ (hD k)).1, (hP _ (hD k)).2.1, hD k, hDs k⟩⟩

/-- The telescoping sum of the Robinson–Ursescu lemma: if `‖D k‖ ≤ δ` and
`D (k + 1) = 2 (y₀ + D k - b k)` for all `k`, then `∑ k, 2⁻¹ ^ (k + 1) • (b k - y₀) = 2⁻¹ • D 0`. -/
private theorem hasSum_smul_sub_of_seq {D b : ℕ → F} {δ : ℝ} (hD : ∀ k, ‖D k‖ ≤ δ)
    (hDs : ∀ k, D (k + 1) = (2 : ℝ) • (y₀ + D k - b k)) :
    HasSum (fun k => (1 / 2 / 2 ^ k : ℝ) • (b k - y₀)) ((2 : ℝ)⁻¹ • D 0) := by
  set w : ℕ → ℝ := fun k => 1 / 2 / 2 ^ k
  have hw : HasSum w 1 := hasSum_geometric_two' 1
  have hw0 (k : ℕ) : 0 ≤ w k := by positivity
  set g : ℕ → F := fun k => w k • D k
  have hw2 (k : ℕ) : w (k + 1) * 2 = w k := by simp only [w, pow_succ]; field_simp
  have hterm (k : ℕ) : w k • (b k - y₀) = g k - g (k + 1) := by
    simp only [g, hDs, smul_smul, hw2]
    module
  have hg (k : ℕ) : ‖g k‖ ≤ w k * δ := by
    rw [norm_smul_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hD k) (hw0 k)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hD 0)
  have hsum : Summable fun k => ‖w k • (b k - y₀)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [hterm]
      nlinarith [norm_sub_le (g k) (g (k + 1)), hg k, hg (k + 1), hw2 k, hw0 (k + 1)])
      (hw.summable.mul_right (2 * δ))
  have hgt : Tendsto g atTop (𝓝 0) :=
    squeeze_zero_norm hg (by simpa using hw.summable.tendsto_atTop_zero.mul_const δ)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  simp_rw [hterm, Finset.sum_range_sub']
  simpa [g, w] using tendsto_const_nhds.sub hgt

/-- The Robinson–Ursescu lemma: for a map `T` between real normed spaces, with `E` complete and
with closed convex graph, if `ball y₀ δ` lies in the closure of the image
`⋃ x ∈ ball x₀ r, T x`, then `ball y₀ (δ / 2)` lies in the image `⋃ x ∈ closedBall x₀ r, T x`
itself. -/
theorem ball_subset_biUnion_closedBall_of_ball_subset_closure [CompleteSpace E]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    {r δ : ℝ} (hδ : ball y₀ δ ⊆ closure (⋃ x ∈ ball x₀ r, T x)) :
    ball y₀ (δ / 2) ⊆ ⋃ x ∈ closedBall x₀ r, T x := by
  intro y hy
  have hy2 : ‖(2 : ℝ) • (y - y₀)‖ < δ := by
    rw [norm_smul, Real.norm_two, ← dist_eq_norm]
    linarith [mem_ball.1 hy]
  obtain ⟨a, b, D, hD0, hab⟩ := exists_seq_of_ball_subset_closure hδ hy2
  -- The weights `2⁻¹ ^ (k + 1)`, summing to `1`.
  set w : ℕ → ℝ := fun k => 1 / 2 / 2 ^ k
  have hw : HasSum w 1 := hasSum_geometric_two' 1
  have hw0 (k : ℕ) : 0 ≤ w k := by positivity
  -- First components: the displacements `a k - x₀` have a weighted sum of norm at most `r`.
  have hXb (k : ℕ) : ‖w k • (a k - x₀)‖ ≤ w k * r := by
    rw [norm_smul_of_nonneg (hw0 k), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hab k).2.1.le (hw0 k)
  have hXs : Summable fun k => w k • (a k - x₀) :=
    Summable.of_norm_bounded (hw.summable.mul_right r) hXb
  have hXr : ‖∑' k, w k • (a k - x₀)‖ ≤ r := by
    simpa using hXs.hasSum.norm_le_of_bounded (hw.mul_right r) hXb
  -- Second components: the displacements `b k - y₀` have weighted sum `y - y₀`.
  have hY : HasSum (fun k => w k • (b k - y₀)) (y - y₀) := by
    have := hasSum_smul_sub_of_seq (fun k => (hab k).2.2.1.le) fun k => (hab k).2.2.2
    rwa [hD0, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  -- The infinite convex combination of the graph points `(a k, b k)` lies on the graph.
  have h1 : HasSum (fun k => w k • a k) (x₀ + ∑' k, w k • (a k - x₀)) := by
    simpa [smul_sub] using (HasSum.smul_const hw x₀).add hXs.hasSum
  have h2 : HasSum (fun k => w k • b k) y := by
    simpa [smul_sub] using (HasSum.smul_const hw y₀).add hY
  have hmem := hcv.mem_of_hasSum hcl hw0 hw (p := fun k => (a k, b k)) (fun k => (hab k).1)
    (by simpa only [Prod.smul_mk] using h1.prodMk h2)
  refine mem_iUnion₂.2 ⟨_, ?_, hmem⟩
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]

/-- The Robinson–Ursescu lemma on the whole interior of the closure: for a map `T` between real
normed spaces, with `E` complete and with closed convex graph, every interior point of the closure
of the image `⋃ x ∈ ball x₀ r, T x` lies in the image `⋃ x ∈ closedBall x₀ r, T x`. -/
theorem interior_closure_biUnion_ball_subset_biUnion_closedBall [CompleteSpace E]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    {r : ℝ} : interior (closure (⋃ x ∈ ball x₀ r, T x)) ⊆ ⋃ x ∈ closedBall x₀ r, T x := by
  intro y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  exact ball_subset_biUnion_closedBall_of_ball_subset_closure hcl hcv
    (hball.trans interior_subset) (mem_ball_self (half_pos hδ))

/-- For a map with convex graph through `(x₀, y₀)` whose image of `closedBall x₀ r` contains
`ball y₀ η`, every `(x, v)` on the graph with `x ∈ ball x₀ s` and `v, y ∈ ball y₀ (η / 4)`
admits a point `x'` with `y ∈ T x'` and `dist x x' ≤ 2 (r + s) / η * dist y v`. -/
private theorem exists_dist_le_of_ball_subset_biUnion
    (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1}) {r s η : ℝ}
    (hball : ball y₀ η ⊆ ⋃ x ∈ closedBall x₀ r, T x) {x : E} (hx : x ∈ ball x₀ s) {y v : F}
    (hy : y ∈ ball y₀ (η / 4)) (hv' : v ∈ ball y₀ (η / 4)) (hv : v ∈ T x) :
    ∃ x', y ∈ T x' ∧ dist x x' ≤ 2 * (r + s) / η * dist y v := by
  rw [mem_ball] at hx hy hv'
  have hη : 0 < η := by linarith [dist_nonneg (x := y) (y := y₀)]
  by_cases hyv : y = v
  · exact ⟨x, hyv ▸ hv, by simp [hyv]⟩
  -- Move from `(x, v)` towards a graph point `(x'', z)` with `y` on the segment `[v, z]`.
  set t := 2 * dist y v / η
  have ht : 0 < t := by have := dist_pos.2 hyv; positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hη]; linarith [dist_triangle_right y v y₀]
  have htd : t⁻¹ * dist y v = η / 2 := by
    simp only [t]
    field_simp [(dist_pos.2 hyv).ne']
  obtain ⟨x'', hx'', hz⟩ := mem_iUnion₂.1 (hball (a := v + t⁻¹ • (y - v)) (by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul_of_nonneg (inv_nonneg.2 ht.le), ← dist_eq_norm, ← dist_eq_norm,
      htd]
    linarith))
  refine ⟨x + t • (x'' - x), ?_, ?_⟩
  · have := hcv.add_smul_sub_mem (x := (x, v)) (y := (x'', v + t⁻¹ • (y - v))) hv hz ⟨ht.le, ht1⟩
    simpa [smul_inv_smul₀ ht.ne'] using this
  · rw [mem_closedBall] at hx''
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul_of_nonneg ht.le,
      ← dist_eq_norm]
    have hrs : dist x'' x ≤ r + s := by linarith [dist_triangle_right x'' x x₀]
    calc t * dist x'' x ≤ t * (r + s) := mul_le_mul_of_nonneg_left hrs ht.le
      _ = 2 * (r + s) / η * dist y v := by simp only [t]; ring

/-- A map `T` between real normed spaces with convex graph, `y₀ ∈ T x₀`, whose image of
`closedBall x₀ r` contains `ball y₀ η` for some `η > 0`, is linearly open at `x₀` for `y₀` with
modulus `2 (r + s) / η`, for every `s > 0`. The radius `r` may be `0`. -/
theorem linearlyOpenAt_of_ball_subset_biUnion (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h₀ : y₀ ∈ T x₀) {r s η : ℝ≥0} (hs : 0 < s) (hη : 0 < η)
    (hball : ball y₀ η ⊆ ⋃ x ∈ closedBall x₀ r, T x) :
    LinearlyOpenAt T x₀ y₀ (2 * (r + s) / η) := by
  have hκ : 0 < 2 * (r + s) / η := by positivity
  refine (HasAubinPropertyAt.metricallyRegularAt (hasAubinPropertyAt_def.2
    ⟨h₀, ball x₀ s, ball_mem_nhds _ (NNReal.coe_pos.2 hs), ball y₀ (η / 4),
      ball_mem_nhds _ (by positivity), fun y hy v hv x hx => ?_⟩) hκ).linearlyOpenAt hκ
  obtain ⟨x', hx', hd⟩ :=
    exists_dist_le_of_ball_subset_biUnion hcv hball hx.2 hy hv hx.1
  calc infEDist x {x | y ∈ T x} ≤ edist x x' := infEDist_le_edist_of_mem hx'
    _ = ENNReal.ofReal (dist x x') := edist_dist x x'
    _ ≤ ENNReal.ofReal ((2 * (r + s) / η : ℝ≥0) * dist y v) :=
      ENNReal.ofReal_le_ofReal (by push_cast; exact hd)
    _ = (2 * (r + s) / η : ℝ≥0) * edist v y := by
      rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, edist_comm v y,
        edist_dist]

/-- A map `T` between real normed spaces with convex graph, `y₀ ∈ T x₀`, whose image of
`closedBall x₀ r` contains `ball y₀ η` for some `r, η > 0`, is metrically regular at `x₀` for `y₀`
with modulus `8 r / η`. -/
theorem metricallyRegularAt_of_ball_subset_biUnion (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h₀ : y₀ ∈ T x₀) {r η : ℝ≥0} (hr : 0 < r) (hη : 0 < η)
    (hball : ball y₀ η ⊆ ⋃ x ∈ closedBall x₀ r, T x) :
    MetricallyRegularAt T x₀ y₀ (8 * r / η) := by
  refine (linearlyOpenAt_of_ball_subset_biUnion hcv h₀ hr hη hball).metricallyRegularAt.mono ?_
  rw [← two_mul, ← mul_assoc]
  gcongr
  norm_num

/-- For a map with convex graph through `(x₀, y₀)` and `y₀` interior to its range, every short
enough step from `y₀` in a given direction `v` stays in the image of `ball x₀ 1`. -/
private theorem exists_forall_add_smul_mem (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h₀ : y₀ ∈ T x₀) (hint : y₀ ∈ interior (⋃ x, T x)) (v : F) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 ≤ c → c ≤ t → y₀ + c • v ∈ ⋃ x ∈ ball x₀ 1, T x := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  set σ := ε / (‖v‖ + 1)
  have hσ : 0 < σ := by positivity
  obtain ⟨x₁, hx₁⟩ := mem_iUnion.1 (hεs (show y₀ + σ • v ∈ ball y₀ ε by
    rw [mem_ball, dist_self_add_left, norm_smul_of_nonneg hσ.le]
    calc σ * ‖v‖ < σ * (‖v‖ + 1) := by linarith [mul_pos hσ one_pos]
      _ = ε := div_mul_cancel₀ ε (by positivity)))
  set M := 2 * (dist x₁ x₀ + 1)
  refine ⟨σ / M, by positivity, fun c hc0 hcM => ?_⟩
  set a := c / σ
  have ha0 : 0 ≤ a := by positivity
  have haM : a * M ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hσ]
    rwa [le_div_iff₀ (by positivity)] at hcM
  have ha1 : a ≤ 1 := by nlinarith [dist_nonneg (x := x₁) (y := x₀)]
  have hmem := hcv.add_smul_sub_mem (x := (x₀, y₀)) (y := (x₁, y₀ + σ • v)) h₀ hx₁ ⟨ha0, ha1⟩
  have hy : y₀ + a • (y₀ + σ • v - y₀) = y₀ + c • v := by
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ c hσ.ne']
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, hy] at hmem
  refine mem_iUnion₂.2 ⟨_, ?_, hmem⟩
  rw [mem_ball, dist_self_add_left, norm_smul_of_nonneg ha0, ← dist_eq_norm]
  nlinarith [dist_nonneg (x := x₁) (y := x₀)]

/-- The Baire step: for a map into a Baire space with convex graph through `(x₀, y₀)` and `y₀`
interior to its range, the closure of the image of `ball x₀ 1` contains a ball around `y₀`. -/
private theorem exists_ball_subset_closure_biUnion_ball [BaireSpace F]
    (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1}) (h₀ : y₀ ∈ T x₀)
    (hint : y₀ ∈ interior (⋃ x, T x)) :
    ∃ δ > 0, ball y₀ δ ⊆ closure (⋃ x ∈ ball x₀ 1, T x) := by
  set U := ⋃ x ∈ ball x₀ (1 : ℝ), T x
  have hU : Convex ℝ U := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    obtain ⟨x₁, hx₁, h₁⟩ := mem_iUnion₂.1 hy₁
    obtain ⟨x₂, hx₂, h₂⟩ := mem_iUnion₂.1 hy₂
    have := hcv (x := (x₁, y₁)) (y := (x₂, y₂)) h₁ h₂ ha hb hab
    exact mem_iUnion₂.2 ⟨_, convex_ball x₀ 1 hx₁ hx₂ ha hb hab, by simpa using this⟩
  -- Every short enough step from `y₀` in a given direction stays in `U`.
  choose t ht ht' using fun v => exists_forall_add_smul_mem hcv h₀ hint v
  -- The displacements from `y₀` into `closure U`, intersected with their negatives.
  set s : Set F := (fun v => y₀ + v) ⁻¹' closure U
  have hs (v : F) (c : ℝ) (hc : |c| ≤ min (t v) (t (-v))) : c • v ∈ s := by
    refine subset_closure ?_
    rcases le_or_gt 0 c with h | h
    · exact ht' v c h ((le_abs_self c).trans (hc.trans (min_le_left _ _)))
    · rw [← neg_smul_neg]
      exact ht' (-v) (-c) (by linarith) ((neg_le_abs c).trans (hc.trans (min_le_right _ _)))
  have hCabs : Absorbent ℝ (s ∩ -s) := absorbent_iff_eventually_nhdsNE_zero.2 fun v => by
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℝ) (lt_min (ht v) (ht (-v))))]
      with c hc
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hc
    refine ⟨hs v c hc, ?_⟩
    rw [Set.mem_neg, ← neg_smul]
    exact hs v (-c) (by rwa [abs_neg])
  have hscl : IsClosed s := isClosed_closure.preimage (continuous_const.add continuous_id)
  have hscv : Convex ℝ s := hU.closure.translate_preimage_right y₀
  have h0 : (0 : F) ∈ interior (s ∩ -s) :=
    ((hscv.inter hscv.neg).zero_mem_interior_iff_interior_nonempty
      fun v hv => ⟨hv.2, by rw [Set.mem_neg, neg_neg]; exact hv.1⟩).2
      (hCabs.interior_nonempty (hscl.inter hscl.neg))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hys := (hδs (show y - y₀ ∈ ball 0 δ by rwa [mem_ball, dist_zero_right, ← dist_eq_norm])).1
  simpa only [s, mem_preimage, add_sub_cancel] using hys

/-- The Robinson–Ursescu theorem: a map `T` between real normed spaces with closed convex graph,
with `E` complete and `F` a Baire space (for instance complete), is metrically regular at `x₀` for
`y₀ ∈ T x₀`, with some modulus, if and only if `y₀` is an interior point of its range
`⋃ x, T x`. -/
theorem mem_interior_range_iff_exists_metricallyRegularAt [CompleteSpace E] [BaireSpace F]
    (hcl : IsClosed {p : E × F | p.2 ∈ T p.1}) (hcv : Convex ℝ {p : E × F | p.2 ∈ T p.1})
    (h : y₀ ∈ T x₀) :
    y₀ ∈ interior (⋃ x, T x) ↔ ∃ κ : ℝ≥0, MetricallyRegularAt T x₀ y₀ κ := by
  refine ⟨fun hint => ?_, fun ⟨κ, hκ⟩ => hκ.mem_interior_iUnion⟩
  obtain ⟨δ, hδ, hsub⟩ := exists_ball_subset_closure_biUnion_ball hcv h hint
  have hball := ball_subset_biUnion_closedBall_of_ball_subset_closure hcl hcv hsub
  refine ⟨_, metricallyRegularAt_of_ball_subset_biUnion hcv h (r := 1) (η := (δ / 2).toNNReal)
    one_pos (Real.toNNReal_pos.2 (half_pos hδ)) ?_⟩
  rw [Real.coe_toNNReal _ (half_pos hδ).le, NNReal.coe_one]
  exact hball

end TauCeti
