/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.WeightedMaxNorm
public import TauCeti.Probability.StochasticApproximation.Noise
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Asynchronous stochastic approximation

Let `ι` be a finite set of coordinates and `F : (ι → ℝ) → (ι → ℝ)` a map. An **asynchronous
stochastic approximation** iteration moves each coordinate `i` of a random vector `x t` by its own
step `α t i` towards the `i`-th coordinate of `F`, evaluated at a vector of possibly outdated
coordinates, plus a noise `w t i`:

`x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i)`,

where the delayed time `τ t i j ≤ t` is the time at which the coordinate `j` seen by the
coordinate `i` was computed. The hypotheses of Tsitsiklis on the steps, the delayed times and the
noise, without the upper bound `1` on the steps and the constant bound on the sums of their squares,
are collected in two predicates.
`TauCeti.IsAsyncSARecursion` contains the update rule, adapted iterates, adapted steps `α t i ≥ 0`
whose squares are almost surely summable, delayed times `τ t i j ≤ t`, and a noise `w t` that is
measurable at time `t + 1` and has every coordinate in `L²`. The conditional expectation of `w t i`
at time `t`, as defined in Mathlib, is almost everywhere `0`, and that of its square grows at most
quadratically with the past iterates. On a finite measure space this makes the noise a martingale
difference. On an infinite one `w t i` need not be integrable, and Mathlib's conditional expectation
is then `0` by convention. Steps above `1` are allowed at early times: since the squared steps are
almost surely summable, almost surely the steps of all coordinates are at most `1` from some time
on.
`TauCeti.IsAsyncSA` extends it by the two hypotheses that make the iteration forget its past: almost
surely the steps of every coordinate have a divergent sum and the delayed times tend to infinity.
Neither predicate restricts the growth of `F`. On a finite measure space, the iterates are almost
surely bounded under the first predicate if `F` has at most linear growth with a factor `β < 1`, and
they converge almost surely to `xstar` under the second one if `F` contracts towards `xstar` with a
factor `β < 1`.

The growth and contraction hypotheses on `F` are stated in the weighted max norm
`TauCeti.weightedMaxNorm ξ x = max_i |x i| / |ξ i|`, the sup norm of `x / ξ`, for weights `ξ`
with no zero entry.

The first main result, `TauCeti.ae_bddAbove_asyncSA`, says that if `F` has at most linear growth
with a factor `β < 1`, `weightedMaxNorm ξ (F y) ≤ β * weightedMaxNorm ξ y + D`, then on a finite
measure space the iterates are almost surely bounded. This needs neither divergent step sums nor
delayed times tending to infinity, so it is stated for `TauCeti.IsAsyncSARecursion`. The noise may
grow with the iterates, so it is first divided by the running maximum
`G t = max 1 (max_{s ≤ t} weightedMaxNorm ξ (x s))`. The normalized noise series
`∑ α t i * (w t i / G t)` converge almost surely by `TauCeti.exists_ae_tendsto_sum_range_mul`. On
almost every path, from a late time on the steps are at most `1` and these partial sums hardly move,
so the noise adds at most a small multiple of `G t` to the bound of the next iterate
(`TauCeti.norm_succ_le_add_of_norm_sum_range_smul_sub_le`). The factor `β < 1` absorbs this, and `G`
stays below a level that depends on the path.

The second main result, `TauCeti.ae_tendsto_asyncSA`, says that if `F` contracts towards a point
`xstar` with a factor `β < 1` in a weighted max norm, then under `TauCeti.IsAsyncSA` on a finite
measure space `x t → xstar` almost surely. Such an `F` has at most linear growth with a factor below
`1`, so the iterates are almost surely bounded, and along almost every path the noise series
`∑ α t i * w t i` converge. A deterministic argument with nested boxes then finishes, where `β ≥ 0`
without loss of generality: once `x t` lies in the box of weighted radius `D` around `xstar` from
some time on, the delayed vectors eventually lie in it too, every input
`F (fun j ↦ x (τ t i j) j) i` is eventually within `|ξ i| * β * D` of `xstar i`, and the averaging
of these inputs plus a noise with convergent weighted partial sums puts `x t` eventually in the box
of radius `β * D + ε`, for every `ε > 0`.

## Main definitions

* `TauCeti.IsAsyncSARecursion`: the recursion of asynchronous stochastic approximation with the
  hypotheses on its steps, delayed times and noise. Almost-sure boundedness of the iterates also
  needs a growth bound on `F` with a factor `β < 1` and a finite measure space.
* `TauCeti.IsAsyncSA`: the hypotheses of asynchronous stochastic approximation, that is,
  `TauCeti.IsAsyncSARecursion` with, almost surely, divergent step sums and delayed times tending to
  infinity. Almost-sure convergence of the iterates also needs `F` to contract towards a point with
  a factor `β < 1`, and a finite measure space.

## Main results

* `TauCeti.ae_bddAbove_asyncSA`: almost-sure boundedness, on a finite measure space, of asynchronous
  stochastic approximation of a map of at most linear growth with a factor `β < 1` in a weighted max
  norm.
* `TauCeti.ae_tendsto_asyncSA`: almost-sure convergence, on a finite measure space, of asynchronous
  stochastic approximation of a map contracting towards `xstar` with a factor `β < 1` in a weighted
  max norm.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, Theorems 1 and 3, where the steps lie in `[0, 1]` and `∑ (α t i) ^ 2` is bounded
  by a constant.
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-dynamic programming*, Athena Scientific, 1996,
  Proposition 4.4.
-/

public section

open Filter Finset Topology MeasureTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The hypotheses of asynchronous stochastic approximation -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- The **recursion of asynchronous stochastic approximation** of the map `F` on a filtered measure
space, for the iterates `x`, the steps `α`, the noise `w`, the delayed times `τ` and the constants
`A`, `B` of the variance bound: the iterates and the steps are adapted, the steps are nonnegative
and almost surely have summable squares in every coordinate, the delayed times satisfy
`τ t i j ≤ t`, the noise `w t` is `ℱ (t + 1)`-measurable with every coordinate in `L²`, the
conditional expectation of `w t i` given `ℱ t`, as defined in Mathlib, is almost everywhere `0` and
that of `w t i ^ 2` is almost everywhere at most `A + B * max_{s ≤ t} ‖x s‖ ^ 2`, and the iterates
follow the update `x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i)`.
On a finite measure space the noise is then a martingale difference.

Steps above `1` are allowed at early times; the summable squares almost surely exclude them from
some time on. The step sums need not diverge and the delayed times need not tend to infinity: these
two hypotheses, which convergence uses and boundedness does not need, are added in
`TauCeti.IsAsyncSA`. -/
structure IsAsyncSARecursion (P : Measure Ω) (ℱ : Filtration ℕ m₀) (F : (ι → ℝ) → ι → ℝ)
    (x α w : ℕ → Ω → ι → ℝ) (τ : ℕ → Ω → ι → ι → ℕ) (A B : ℝ) : Prop where
  /-- The iterates are adapted. -/
  adapted_x : Adapted ℱ x
  /-- The steps are adapted. -/
  adapted_step : Adapted ℱ α
  /-- The steps are nonnegative. No upper bound is assumed. -/
  step_nonneg : ∀ t ω i, 0 ≤ α t ω i
  /-- The squared steps of every coordinate are almost surely summable. -/
  step_sq_summable : ∀ i, ∀ᵐ ω ∂P, Summable fun t ↦ α t ω i ^ 2
  /-- The delayed times are at most the current time. -/
  delay_le : ∀ t ω i j, τ t ω i j ≤ t
  /-- The noise at time `t` is `ℱ (t + 1)`-measurable. -/
  measurable_noise : ∀ t, Measurable[ℱ (t + 1)] (w t)
  /-- Every coordinate of the noise is square-integrable. -/
  memLp_noise : ∀ t i, MemLp (fun ω ↦ w t ω i) 2 P
  /-- The conditional expectation of every coordinate of the noise, as defined in Mathlib, is almost
  everywhere `0`. For a coordinate that is not integrable, which is only possible on an infinite
  measure space, this holds by convention. -/
  condExp_noise : ∀ t i, P[fun ω ↦ w t ω i | ℱ t] =ᵐ[P] 0
  /-- The conditional expectation of the square of every coordinate of the noise is almost
  everywhere bounded by a constant plus a multiple of the squared maximal norm of the past
  iterates. -/
  condExp_noise_sq : ∀ t i, P[fun ω ↦ w t ω i ^ 2 | ℱ t] ≤ᵐ[P]
    fun ω ↦ A + B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2
  /-- The update of every coordinate from the delayed coordinates. -/
  update : ∀ t ω i,
    x (t + 1) ω i = x t ω i + α t ω i * (F (fun j ↦ x (τ t ω i j) ω j) i - x t ω i + w t ω i)

/-- The hypotheses of an **asynchronous stochastic approximation** iteration of the map `F` on a
filtered measure space: the recursion `TauCeti.IsAsyncSARecursion`, in which moreover almost surely
the steps of every coordinate have a divergent sum and the delayed times `τ t i j` tend to infinity
with `t`. -/
structure IsAsyncSA (P : Measure Ω) (ℱ : Filtration ℕ m₀) (F : (ι → ℝ) → ι → ℝ)
    (x α w : ℕ → Ω → ι → ℝ) (τ : ℕ → Ω → ι → ι → ℕ) (A B : ℝ) : Prop
    extends IsAsyncSARecursion P ℱ F x α w τ A B where
  /-- The steps of every coordinate almost surely have a divergent sum. -/
  step_not_summable : ∀ i, ∀ᵐ ω ∂P, ¬Summable fun t ↦ α t ω i
  /-- The delayed times almost surely tend to infinity. -/
  delay_tendsto : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun t ↦ τ t ω i j) atTop atTop

/-! ### Convergence along a path -/

section Path

variable {ξ : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {β : ℝ} {xstar : ι → ℝ}
  {x α w : ℕ → ι → ℝ} {τ : ℕ → ι → ι → ℕ}

/-- **The boundedness step.** Along a path of the asynchronous iteration of a map of at most linear
growth with a factor `1 - ε` and a constant `D` in the weighted max norm of weights `ξ` with no zero
entry, where `0 < ε ≤ 1`, with nonnegative steps that are at most `1` from the time `T` on, let
`G t > 0` be a nondecreasing bound of the weighted max norms of the iterates up to time `t`. Let the
level `g ≥ G T` satisfy `(1 - ε) * ((1 + ε) * g) + D ≤ g`, and let the partial sums of the noise
series of the coordinate `i` normalized by `G` stay within `|ξ i| * ε / (2 * (1 + ε))` of a point
`L i` from the time `T` on. If `G ≤ (1 + ε) * g` up to time `T + n`, then the next iterate has
weighted max norm at most `(1 + ε) * g`. -/
private lemma weightedMaxNorm_succ_le (hξ : ∀ i, ξ i ≠ 0) {ε D g : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hF : ∀ y, weightedMaxNorm ξ (F y) ≤ (1 - ε) * weightedMaxNorm ξ y + D)
    (hα0 : ∀ t i, 0 ≤ α t i) (hτ : ∀ t i j, τ t i j ≤ t)
    {G : ℕ → ℝ} (hG : Monotone G) (hGpos : ∀ t, 0 < G t)
    (hxG : ∀ t, weightedMaxNorm ξ (x t) ≤ G t) {L : ι → ℝ} {T n : ℕ}
    (hα1 : ∀ t ≥ T, ∀ i, α t i ≤ 1)
    (hT : ∀ t ≥ T, ∀ i, dist (∑ s ∈ range t, α s i * (w s i / G s)) (L i) ≤
      |ξ i| * ε / (2 * (1 + ε)))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i))
    (hg : G T ≤ g) (hgD : (1 - ε) * ((1 + ε) * g) + D ≤ g)
    (hGn : ∀ s ≤ n, G (T + s) ≤ (1 + ε) * g) :
    weightedMaxNorm ξ (x (T + (n + 1))) ≤ (1 + ε) * g := by
  have hg0 : 0 < g := (hGpos T).trans_le hg
  refine (weightedMaxNorm_le_iff hξ (by positivity)).2 fun i ↦ ?_
  -- The delayed vectors have norm at most `(1 + ε) * g`, so the inputs of the averaging in the
  -- coordinate `i` are at most `|ξ i| * g`.
  have hin (s : ℕ) (hs : s ≤ n) : ‖F (fun j ↦ x (τ (T + s) i j) j) i‖ ≤ |ξ i| * g := by
    have hy : weightedMaxNorm ξ (fun j ↦ x (τ (T + s) i j) j) ≤ (1 + ε) * g :=
      (weightedMaxNorm_le_iff hξ (by positivity)).2 fun j ↦
        (weightedMaxNorm_le_iff hξ (by positivity)).1
          (((hxG _).trans (hG (hτ _ i j))).trans (hGn s hs)) j
    exact (weightedMaxNorm_le_iff hξ hg0.le).1 ((hF _).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hε1)) D).trans hgD)) i
  have hbound := norm_succ_le_add_of_norm_sum_range_smul_sub_le (t := n)
    (α := fun s ↦ α (T + s) i) (G := fun s ↦ G (T + s)) (z := fun s ↦ x (T + s) i)
    (v := fun s ↦ w (T + s) i / G (T + s)) (L := L i - ∑ r ∈ range T, α r i * (w r i / G r))
    (δ := |ξ i| * ε / (2 * (1 + ε))) (fun s _ ↦ hα0 _ i) (fun s _ ↦ hα1 _ (Nat.le_add_right T s) i)
    (hGpos _).le (fun a _ b _ hab ↦ hG (Nat.add_le_add_left hab T)) hin
    ((weightedMaxNorm_le_iff hξ hg0.le).1 ((hxG T).trans hg) i)
    (fun s _ ↦ by
      have h := hT (T + s) (Nat.le_add_right T s) i
      rw [Real.dist_eq, sum_range_add] at h
      rw [Real.norm_eq_abs]
      simp only [smul_eq_mul]
      convert h using 2
      ring)
    (fun s _ ↦ by
      have := (hGpos (T + s)).ne'
      simp only [smul_eq_mul, ← add_assoc, hx]
      field_simp
      ring)
  refine hbound.trans ?_
  calc |ξ i| * g + 2 * (G (T + n) * (|ξ i| * ε / (2 * (1 + ε))))
      ≤ |ξ i| * g + 2 * ((1 + ε) * g * (|ξ i| * ε / (2 * (1 + ε)))) := by
        gcongr
        exact hGn n le_rfl
    _ = |ξ i| * ((1 + ε) * g) := by field_simp

/-- Along a path of the asynchronous iteration of a map of at most linear growth with a factor
`β < 1` in the weighted max norm of weights `ξ` with no zero entry, with nonnegative steps that are
eventually at most `1`, let `G t > 0` be a nondecreasing bound of the weighted max norms of the
iterates up to time `t`, which increases at most to the norm of the new iterate. If the noise series
normalized by `G` converge, then `G` is bounded. -/
private lemma bddAbove_of_update (hξ : ∀ i, ξ i ≠ 0) (hβ1 : β < 1) {D : ℝ}
    (hF : ∀ y, weightedMaxNorm ξ (F y) ≤ β * weightedMaxNorm ξ y + D)
    (hα0 : ∀ t i, 0 ≤ α t i) (hα1 : ∀ i, ∀ᶠ t in atTop, α t i ≤ 1)
    (hτ : ∀ t i j, τ t i j ≤ t)
    {G : ℕ → ℝ} (hG : Monotone G) (hGpos : ∀ t, 0 < G t)
    (hxG : ∀ t, weightedMaxNorm ξ (x t) ≤ G t)
    (hGx : ∀ t, G (t + 1) ≤ max (G t) (weightedMaxNorm ξ (x (t + 1))))
    (hw : ∀ i, ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s i * (w s i / G s)) atTop (𝓝 L))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i)) :
    BddAbove (Set.range G) := by
  -- A factor `β < 0` can be replaced by `0`.
  obtain ⟨β, hβ0, hβ1, hF⟩ : ∃ β' : ℝ, 0 ≤ β' ∧ β' < 1 ∧
      ∀ y, weightedMaxNorm ξ (F y) ≤ β' * weightedMaxNorm ξ y + D :=
    ⟨max β 0, le_max_right _ _, max_lt hβ1 zero_lt_one, fun y ↦ (hF y).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weightedMaxNorm_nonneg _ _)) D)⟩
  -- Let `ε = 1 - β`, so that `β * (1 + ε) = 1 - ε ^ 2`.
  obtain ⟨ε, rfl⟩ : ∃ ε, β = 1 - ε := ⟨1 - β, by ring⟩
  have hε : 0 < ε := by linarith
  choose L hL using hw
  -- From a late time `T` on, the noise series hardly move and the steps are at most `1`.
  obtain ⟨T, hT⟩ := eventually_atTop.1 <| (eventually_all.2 fun i ↦
    (hL i).eventually (Metric.closedBall_mem_nhds _
      (div_pos (mul_pos (abs_pos.2 (hξ i)) hε) (by positivity : 0 < 2 * (1 + ε))))).and
    (eventually_all.2 hα1)
  -- The level `g` absorbs the constant `D`.
  set g := max (G T) (D / ε ^ 2)
  have hg0 : 0 < g := (hGpos T).trans_le (le_max_left _ _)
  have hgD : (1 - ε) * ((1 + ε) * g) + D ≤ g := by
    have := (div_le_iff₀ (by positivity)).1 (le_max_right (G T) (D / ε ^ 2))
    linarith
  have key (n : ℕ) : G (T + n) ≤ (1 + ε) * g := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    cases n with
    | zero => exact (le_max_left _ _).trans (le_mul_of_one_le_left hg0.le (by linarith))
    | succ n =>
      exact (hGx (T + n)).trans (max_le (ih n n.lt_succ_self)
        (weightedMaxNorm_succ_le (T := T) (n := n) hξ hε (by linarith) hF hα0 hτ hG hGpos hxG
          (fun t ht ↦ (hT t ht).2) (fun t ht ↦ (hT t ht).1) hx (le_max_left _ _) hgD
          fun s hs ↦ ih s (Nat.lt_succ_of_le hs)))
  refine ⟨(1 + ε) * g, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hG (Nat.le_add_left t T)).trans (key t)

/-- **The box step.** Along a path of the asynchronous iteration of a map contracting towards
`xstar` with a factor `β ≥ 0` in the weighted max norm of weights `ξ` with no zero entry, with
nonnegative steps that are eventually at most `1` and have divergent sums, convergent noise series
and delayed times tending to infinity: if eventually `weightedMaxNorm ξ (x t - xstar) ≤ D`, then for
every `ε > 0` eventually `weightedMaxNorm ξ (x t - xstar) ≤ β * D + ε`. -/
private lemma eventually_weightedMaxNorm_sub_le (hξ : ∀ i, ξ i ≠ 0) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    (hα0 : ∀ t i, 0 ≤ α t i) (hα1 : ∀ i, ∀ᶠ t in atTop, α t i ≤ 1)
    (hα : ∀ i, ¬Summable fun t ↦ α t i)
    (hτ : ∀ i j, Tendsto (fun t ↦ τ t i j) atTop atTop)
    (hw : ∀ i, ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s i * w s i) atTop (𝓝 L))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i))
    {D : ℝ} (hD : ∀ᶠ t in atTop, weightedMaxNorm ξ (x t - xstar) ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, weightedMaxNorm ξ (x t - xstar) ≤ β * D + ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hD
  have hD0 : 0 ≤ D := (weightedMaxNorm_nonneg _ _).trans (hT T le_rfl)
  -- Once all delayed times are at least `T`, every input of the update is within
  -- `|ξ i| * (β * D)` of `xstar i`.
  have hdelay : ∀ᶠ t in atTop, ∀ i j, T ≤ τ t i j :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hτ i j).eventually_ge_atTop T
  have hg (i : ι) : ∀ᶠ t in atTop,
      |F (fun j ↦ x (τ t i j) j) i - xstar i| ≤ |ξ i| * (β * D) := by
    filter_upwards [hdelay] with t ht
    have hy : weightedMaxNorm ξ ((fun j ↦ x (τ t i j) j) - xstar) ≤ D :=
      (weightedMaxNorm_le_iff hξ hD0).2 fun j ↦
        (weightedMaxNorm_le_iff hξ hD0).1 (hT _ (ht i j)) j
    exact (weightedMaxNorm_le_iff hξ (mul_nonneg hβ hD0)).1
      ((hF _).trans (mul_le_mul_of_nonneg_left hy hβ)) i
  -- Each coordinate averages these inputs plus a noise with convergent weighted partial sums.
  have hcoord (i : ι) : ∀ᶠ t in atTop, |x t i - xstar i| ≤ |ξ i| * (β * D + ε) := by
    obtain ⟨L, hL⟩ := hw i
    rw [mul_add]
    simpa only [Real.norm_eq_abs] using eventually_norm_le_add_of_tendsto_sum_range_smul
      (z := fun t ↦ x t i - xstar i) (g := fun t ↦ F (fun j ↦ x (τ t i j) j) i - xstar i)
      (mul_pos (abs_pos.2 (hξ i)) hε) (.of_forall fun t ↦ hα0 t i) (hα1 i)
      (hα i) (by simpa only [Real.norm_eq_abs] using hg i) (by simpa only [smul_eq_mul] using hL)
      fun t ↦ by simp only [smul_eq_mul]; rw [hx]; ring
  filter_upwards [eventually_all.2 hcoord] with t ht
  exact (weightedMaxNorm_le_iff hξ (by positivity)).2 ht

/-- Along a bounded path of the asynchronous iteration of a map contracting towards `xstar` with a
factor `β < 1` in the weighted max norm of weights `ξ` with no zero entry, with nonnegative steps
that are eventually at most `1` and have divergent sums, convergent noise series and delayed times
tending to infinity, the iterates converge to `xstar`. -/
private lemma tendsto_of_update (hξ : ∀ i, ξ i ≠ 0) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    (hα0 : ∀ t i, 0 ≤ α t i) (hα1 : ∀ i, ∀ᶠ t in atTop, α t i ≤ 1)
    (hα : ∀ i, ¬Summable fun t ↦ α t i)
    (hτ : ∀ i j, Tendsto (fun t ↦ τ t i j) atTop atTop)
    (hw : ∀ i, ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s i * w s i) atTop (𝓝 L))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i))
    (hbdd : BddAbove (Set.range fun t ↦ ‖x t‖)) :
    Tendsto x atTop (𝓝 xstar) := by
  -- A contraction factor `β < 0` can be replaced by `0`.
  obtain ⟨β, hβ0, hβ1, hF⟩ : ∃ β' : ℝ, 0 ≤ β' ∧ β' < 1 ∧
      ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β' * weightedMaxNorm ξ (y - xstar) :=
    ⟨max β 0, le_max_right _ _, max_lt hβ1 zero_lt_one, fun y ↦ (hF y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weightedMaxNorm_nonneg _ _))⟩
  obtain ⟨K, hK⟩ := hbdd
  set D₀ := (K + ‖xstar‖) * ‖ξ⁻¹‖
  have hD₀ (t : ℕ) : weightedMaxNorm ξ (x t - xstar) ≤ D₀ :=
    (weightedMaxNorm_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_sub_le_of_le (hK ⟨t, rfl⟩) le_rfl) (norm_nonneg _))
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  -- Iterating the box step `k` times shrinks the radius to `β ^ k * D₀ + ε / (1 - β)`.
  have hiter (ε : ℝ) (hε : 0 < ε) (k : ℕ) : ∀ᶠ t in atTop,
      weightedMaxNorm ξ (x t - xstar) ≤ β ^ k * D₀ + ε / (1 - β) := by
    induction k with
    | zero =>
      exact .of_forall fun t ↦ by
        rw [pow_zero, one_mul]
        exact (hD₀ t).trans (le_add_of_nonneg_right (div_nonneg hε.le hβ'.le))
    | succ k ih =>
      refine (eventually_weightedMaxNorm_sub_le hξ hβ0 hF hα0 hα1 hα hτ hw hx ih hε).mono
        fun t ht ↦ ht.trans_eq ?_
      field_simp
      ring
  have hlim : Tendsto (fun t ↦ weightedMaxNorm ξ (x t - xstar)) atTop (𝓝 0) := by
    refine tendsto_order.2
      ⟨fun a ha ↦ .of_forall fun t ↦ ha.trans_le (weightedMaxNorm_nonneg _ _), fun η hη ↦ ?_⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const D₀
    rw [zero_mul] at hpow
    obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (half_pos hη))).exists
    filter_upwards [hiter (η * (1 - β) / 2) (by positivity) k] with t ht
    have hdiv : η * (1 - β) / 2 / (1 - β) = η / 2 := by field_simp
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ norm_le_weightedMaxNorm_mul hξ _) ?_
  simpa using hlim.mul_const ‖ξ‖

end Path

/-! ### Almost-sure convergence -/

variable {P : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- The running maximum `max 1 (max_{s ≤ t} weightedMaxNorm ξ (x s))` of the weighted max norms of
the iterates, by which the noise is normalized in the proof of boundedness. -/
private noncomputable def runningMax (ξ : ι → ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  max 1 (partialSups (fun s ↦ weightedMaxNorm ξ (x s ω)) t)

private lemma one_le_runningMax (ξ : ι → ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    1 ≤ runningMax ξ x t ω :=
  le_max_left _ _

private lemma weightedMaxNorm_le_runningMax (ξ : ι → ℝ) (x : ℕ → Ω → ι → ℝ) {s t : ℕ}
    (hst : s ≤ t) (ω : Ω) : weightedMaxNorm ξ (x s ω) ≤ runningMax ξ x t ω :=
  (le_partialSups_of_le (fun s ↦ weightedMaxNorm ξ (x s ω)) hst).trans (le_max_right _ _)

private lemma runningMax_mono (ξ : ι → ℝ) (x : ℕ → Ω → ι → ℝ) (ω : Ω) :
    Monotone fun t ↦ runningMax ξ x t ω :=
  monotone_const.max (partialSups_monotone _)

private lemma runningMax_add_one (ξ : ι → ℝ) (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    runningMax ξ x (t + 1) ω = max (runningMax ξ x t ω) (weightedMaxNorm ξ (x (t + 1) ω)) := by
  rw [runningMax, runningMax, partialSups_add_one, max_assoc]

private lemma measurable_runningMax (ξ : ι → ℝ) {x : ℕ → Ω → ι → ℝ} (hx : Adapted ℱ x) (t : ℕ) :
    Measurable[ℱ t] (runningMax ξ x t) := by
  let : MeasurableSpace Ω := ℱ t
  have hcont : Continuous (weightedMaxNorm ξ) := by
    simp only [funext (weightedMaxNorm_def ξ)]
    fun_prop
  unfold runningMax
  simp only [partialSups_eq_sup'_range]
  exact measurable_const.max (Finset.measurable_range_sup'' fun s hs ↦
    hcont.measurable.comp ((hx s).mono (ℱ.mono hs) le_rfl))

/-- **Convergence of the normalized noise series.** For weights `ξ` with no zero entry, divide the
noise of the recursion of asynchronous stochastic approximation on a finite measure space by the
running maximum of the weighted max norms of the iterates. Its conditional second moments are then
almost surely bounded, so its series, weighted by the almost surely square-summable steps, converges
almost surely in every coordinate. -/
private lemma IsAsyncSARecursion.exists_ae_tendsto_sum_div_runningMax [IsFiniteMeasure P]
    {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) {F : (ι → ℝ) → ι → ℝ} {x α w : ℕ → Ω → ι → ℝ}
    {τ : ℕ → Ω → ι → ι → ℕ} {A B : ℝ} (h : IsAsyncSARecursion P ℱ F x α w τ A B) (i : ι) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto
      (fun t ↦ ∑ s ∈ range t, α s ω i * (w s ω i / runningMax ξ x s ω)) atTop (𝓝 L) := by
  set c : ℕ → Ω → ℝ := fun t ω ↦ (runningMax ξ x t ω)⁻¹
  have hc (t : ℕ) : StronglyMeasurable[ℱ t] (c t) :=
    (measurable_runningMax ξ h.adapted_x t).inv.stronglyMeasurable
  have hc0 (t : ℕ) (ω : Ω) : 0 < c t ω :=
    inv_pos.2 (one_pos.trans_le (one_le_runningMax ξ x t ω))
  have hc1 (t : ℕ) (ω : Ω) : c t ω ≤ 1 := inv_le_one_of_one_le₀ (one_le_runningMax ξ x t ω)
  have hwi (t : ℕ) : Measurable[ℱ (t + 1)] fun ω ↦ w t ω i :=
    (measurable_pi_apply i).comp (h.measurable_noise t)
  have hv (t : ℕ) : Measurable[ℱ (t + 1)] (c t • fun ω ↦ w t ω i) :=
    ((hc t).mono (ℱ.mono t.le_succ)).measurable.smul (hwi t)
  have hv₂ (t : ℕ) : MemLp (c t • fun ω ↦ w t ω i) 2 P :=
    (memLp_top_of_bound ((hc t).mono (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hc0 t ω).le]; exact hc1 t ω)).smul (h.memLp_noise t i)
  have hsq (t : ℕ) : P[(c t • fun ω ↦ w t ω i) ^ 2 | ℱ t] ≤ᵐ[P]
      fun _ ↦ |A| + |B| * ‖ξ‖ ^ 2 := by
    have heq : (c t • fun ω ↦ w t ω i) ^ 2 = c t ^ 2 * fun ω ↦ w t ω i ^ 2 :=
      funext fun ω ↦ mul_pow _ _ 2
    have hint : Integrable (c t ^ 2 * fun ω ↦ w t ω i ^ 2) P := heq ▸ (hv₂ t).integrable_sq
    rw [heq]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hc t).pow 2) hint
      (h.memLp_noise t i).integrable_sq, h.condExp_noise_sq t i] with ω h₁ h₂
    set M := (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖)
    have hM0 : 0 ≤ M := le_sup'_of_le _ (self_mem_range_succ t) (norm_nonneg _)
    -- The running maximum times `‖ξ‖` dominates the past iterates.
    have hM : c t ω * M ≤ ‖ξ‖ :=
      (inv_mul_le_iff₀ (one_pos.trans_le (one_le_runningMax ξ x t ω))).2 <|
        sup'_le _ _ fun s hs ↦ (norm_le_weightedMaxNorm_mul hξ _).trans <|
          mul_le_mul_of_nonneg_right
            (weightedMaxNorm_le_runningMax ξ x (mem_range_succ_iff.1 hs) ω) (norm_nonneg _)
    rw [h₁]
    calc c t ω ^ 2 * P[fun ω ↦ w t ω i ^ 2 | ℱ t] ω
        ≤ c t ω ^ 2 * (|A| + |B| * M ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (sq_nonneg _)
          gcongr <;> exact le_abs_self _
      _ = c t ω ^ 2 * |A| + |B| * (c t ω * M) ^ 2 := by ring
      _ ≤ 1 * |A| + |B| * ‖ξ‖ ^ 2 := by
          have := hc0 t ω
          gcongr
          exact pow_le_one₀ this.le (hc1 t ω)
      _ = |A| + |B| * ‖ξ‖ ^ 2 := by rw [one_mul]
  refine (exists_ae_tendsto_sum_range_mul (fun t ↦ (measurable_pi_apply i).comp (h.adapted_step t))
    hv hv₂ (fun t ↦ MeasureTheory.condExp_smul_eq_zero_of_condExp_eq_zero
      (hc t).aestronglyMeasurable ((hv₂ t).integrable one_le_two)
      ((h.memLp_noise t i).integrable one_le_two) (h.condExp_noise t i)) hsq
    (ae_of_all _ fun _ ↦ bddAbove_singleton.mono Set.range_const_subset)
    (h.step_sq_summable i)).mono fun ω ⟨L, hL⟩ ↦ ⟨L, ?_⟩
  exact hL.congr fun t ↦ sum_congr rfl fun s _ ↦ by
    simp only [c, Function.comp_apply, Pi.smul_apply', smul_eq_mul, div_eq_inv_mul]

/-- **Boundedness of asynchronous stochastic approximation.** Let `F` have at most linear growth
with a factor `β < 1` in the weighted max norm of weights `ξ` with no zero entry:
`weightedMaxNorm ξ (F y) ≤ β * weightedMaxNorm ξ y + D` for every `y`. Then the iterates of the
recursion `TauCeti.IsAsyncSARecursion` of asynchronous stochastic approximation of `F` on a finite
measure space are almost surely bounded. Steps above `1` are allowed at early times, the step sums
need not diverge and the delayed times need not tend to infinity. -/
theorem ae_bddAbove_asyncSA [IsFiniteMeasure P] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {F : (ι → ℝ) → ι → ℝ} {β D : ℝ} (hβ : β < 1)
    (hF : ∀ y, weightedMaxNorm ξ (F y) ≤ β * weightedMaxNorm ξ y + D)
    {x α w : ℕ → Ω → ι → ℝ} {τ : ℕ → Ω → ι → ι → ℕ} {A B : ℝ}
    (h : IsAsyncSARecursion P ℱ F x α w τ A B) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ ‖x t ω‖) := by
  filter_upwards [ae_all_iff.2 (h.exists_ae_tendsto_sum_div_runningMax hξ),
    ae_all_iff.2 h.step_sq_summable] with ω hω hωsq
  have hα1 (i : ι) : ∀ᶠ t in atTop, α t ω i ≤ 1 := by
    simpa only [mul_one, Nat.cofinite_eq_atTop] using
      eventually_mul_le_one_of_summable_sq (hωsq i) 1
  obtain ⟨K, hK⟩ := bddAbove_of_update hξ hβ hF
    (fun t i ↦ h.step_nonneg t ω i) hα1 (fun t i j ↦ h.delay_le t ω i j)
    (runningMax_mono ξ x ω) (fun t ↦ one_pos.trans_le (one_le_runningMax ξ x t ω))
    (fun t ↦ weightedMaxNorm_le_runningMax ξ x le_rfl ω)
    (fun t ↦ (runningMax_add_one ξ x t ω).le) hω (fun t i ↦ h.update t ω i)
  refine ⟨K * ‖ξ‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (norm_le_weightedMaxNorm_mul hξ _).trans <| mul_le_mul_of_nonneg_right
    ((weightedMaxNorm_le_runningMax ξ x le_rfl ω).trans (hK ⟨t, rfl⟩)) (norm_nonneg _)

/-- Almost surely bounded iterates converge. Let `F` contract towards
`xstar` with a factor `β < 1` in the weighted max norm of weights `ξ` with no zero entry:
`weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar)` for every `y`. If the
iterates of an asynchronous stochastic approximation of `F` on a finite measure space are almost
surely bounded, then they converge to `xstar` almost surely. -/
private lemma ae_tendsto_asyncSA_of_ae_bddAbove [IsFiniteMeasure P] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {F : (ι → ℝ) → ι → ℝ} {β : ℝ} (hβ : β < 1) {xstar : ι → ℝ}
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    {x α w : ℕ → Ω → ι → ℝ} {τ : ℕ → Ω → ι → ι → ℕ} {A B : ℝ}
    (h : IsAsyncSA P ℱ F x α w τ A B)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ ‖x t ω‖)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xstar) := by
  -- On bounded paths the variance bounds are bounded in time, so the noise series of every
  -- coordinate converges almost surely.
  have hnoise (i : ι) : ∀ᵐ ω ∂P,
      ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s ω i * w s ω i) atTop (𝓝 L) := by
    refine exists_ae_tendsto_sum_range_mul (ℱ := ℱ)
      (B := fun t ω ↦ A + B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2)
      (fun t ↦ (measurable_pi_apply i).comp (h.adapted_step t))
      (fun t ↦ (measurable_pi_apply i).comp (h.measurable_noise t))
      (fun t ↦ h.memLp_noise t i) (fun t ↦ h.condExp_noise t i) (fun t ↦ h.condExp_noise_sq t i)
      ?_ (h.step_sq_summable i)
    filter_upwards [hbdd] with ω ⟨K, hK⟩
    refine ⟨A + |B| * K ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hs0 : 0 ≤ (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) :=
      le_sup'_of_le _ (self_mem_range_succ t) (norm_nonneg _)
    have hsK : (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ≤ K :=
      sup'_le _ _ fun s _ ↦ hK ⟨s, rfl⟩
    have hB : B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2 ≤
        |B| * K ^ 2 :=
      mul_le_mul (le_abs_self B) (pow_le_pow_left₀ hs0 hsK 2) (sq_nonneg _) (abs_nonneg B)
    dsimp only
    linarith
  filter_upwards [hbdd, ae_all_iff.2 hnoise, ae_all_iff.2 h.step_not_summable,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 (h.delay_tendsto i), ae_all_iff.2 h.step_sq_summable]
    with ω hω hωw hωα hωτ hωsq
  have hα1 (i : ι) : ∀ᶠ t in atTop, α t ω i ≤ 1 := by
    simpa only [mul_one, Nat.cofinite_eq_atTop] using
      eventually_mul_le_one_of_summable_sq (hωsq i) 1
  exact tendsto_of_update hξ hβ hF
    (fun t i ↦ h.step_nonneg t ω i) hα1 hωα hωτ hωw (fun t i ↦ h.update t ω i) hω

/-- **Convergence of asynchronous stochastic approximation.** Let `F` contract towards `xstar` with
a factor `β < 1` in the weighted max norm of weights `ξ` with no zero entry:
`weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar)` for every `y`. Then the
iterates of an asynchronous stochastic approximation of `F` on a finite measure space converge to
`xstar` almost surely. Steps above `1` are allowed at early times. -/
theorem ae_tendsto_asyncSA [IsFiniteMeasure P] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {F : (ι → ℝ) → ι → ℝ} {β : ℝ} (hβ : β < 1) {xstar : ι → ℝ}
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    {x α w : ℕ → Ω → ι → ℝ} {τ : ℕ → Ω → ι → ι → ℕ} {A B : ℝ}
    (h : IsAsyncSA P ℱ F x α w τ A B) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xstar) := by
  refine ae_tendsto_asyncSA_of_ae_bddAbove hξ hβ hF h (ae_bddAbove_asyncSA hξ
    (max_lt hβ zero_lt_one) (D := (max β 0 + 1) * weightedMaxNorm ξ xstar) (fun y ↦ ?_)
    h.toIsAsyncSARecursion)
  have h₁ := weightedMaxNorm_add_le ξ (F y - xstar) xstar
  have h₂ := weightedMaxNorm_add_le ξ y (-xstar)
  rw [sub_add_cancel] at h₁
  rw [weightedMaxNorm_neg, ← sub_eq_add_neg] at h₂
  have h₃ := (hF y).trans (mul_le_mul_of_nonneg_right (le_max_left β 0)
    (weightedMaxNorm_nonneg _ _))
  linarith [mul_le_mul_of_nonneg_left h₂ (le_max_right β 0)]

end TauCeti
