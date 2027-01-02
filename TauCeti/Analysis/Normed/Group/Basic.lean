/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Basic facts about seminormed groups

In a seminormed additive group, the squared norm difference `‖a - b‖²` is at most twice the sum of
the squared norm differences `‖a - c‖²` and `‖b - c‖²` to any third point `c` (in a commutative
seminormed group, these are the corresponding squared distances): the triangle inequality through
`c`, squared with `(x + y) ^ 2 ≤ 2 (x ^ 2 + y ^ 2)`; likewise the squared norm of a sum of three
vectors is at most three times the sum of their squared norms. The extended norm satisfies the
triangle inequality `‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ`, membership in an open ball of extended
radius is an extended-norm bound, and `‖x‖ₑ < ENNReal.ofReal r` exactly when `‖x‖ < r`. For
`g > 0`, a radius `r ≥ 0` is at most `ENNReal.ofReal g / ‖ψ‖ₑ` exactly when `r * ‖ψ‖ ≤ g`, and a
product of extended norms is at most a finite bound exactly when the product of the norms is.
Through the point `b`, a bound `c ‖a - b‖² ≤ r` with `c > 0` bounds `‖a‖²` by
`2 / c * r + 2 ‖b‖²`. The reciprocal transform `(1 + ‖x - a‖²)⁻¹` of the squared norm expression
`‖x - a‖²` is at most `1`. For `r, s ≥ 0`, bounds `‖b‖² ≤ r² T` and `‖a - b‖² ≤ s² T` give
`‖a‖² ≤ (r + s)² T` (`TauCeti.norm_sq_le_of_norm_sq_le_of_norm_sub_sq_le`).

A bound `α ‖u_h - v‖ ≤ c + K ‖u - v‖` with `α > 0` gives a bound on `‖u - u_h‖`
by the triangle inequality (`TauCeti.norm_sub_le_of_mul_norm_sub_le`).
For `x` in a normed group, an inf-sup bound `c ‖x‖ ≤ ‖y‖` with `c > 0` forces `x = 0` when `y = 0`
(`TauCeti.eq_zero_of_mul_norm_le_norm`).

In a normed group, a bound on the norms of a set with two distinct points is positive, since one of
the points is nonzero. A set whose norms have a positive lower bound misses a neighbourhood of `0`.

A map bounded by `M` on a set sends it into the closed ball of radius `2 * M` around any of its
values there.

Near `0`, the product `‖x‖ * R` is eventually less than any positive bound. Eventual bounds
`‖g i‖ < r` for every `r > s` pass to `f` along a filter on which `‖f i - g i‖ → 0`.
If `‖f a b - ξ b‖ + ‖g a b‖ → 0` uniformly in `b`, then `f a b → ξ b` for every `b`.
A continuous map with approximate left inverses on a dense set is bounded below when the
approximate inverses have a common norm bound
(`Continuous.norm_le_mul_norm_of_tendsto_leftInverse`).

A sum `z + a` with `‖a‖ < ‖z‖` is nonzero. A point `x = n • y` has `‖x‖ / n ≤ ‖y‖`.

The sum of the squared norms of a nonzero finite family in a normed group is positive.

The terms of a sequence whose norms decrease strictly are nonzero.

A constant bound on `‖f x‖` over a ball of positive radius about `0` is nonnegative, since the ball
contains `0`.

The points at which a map comes within `ε` of a set form the preimage of the union of the closed
`ε`-balls about its points.

For a point `z` off a finite set `S` in a normed group, every norm difference `‖z - s‖` with
`s ∈ S` exceeds `ε` for all `ε` in a neighbourhood of `0`.

A fixed point `v` of a map `T` with `‖T v‖ ≤ R + γ ‖v‖` and `γ < 1` has norm at most
`R / (1 - γ)`.

Multiplying radii by the norm of an element of norm one preserves every set of radii
(`TauCeti.norm_mul_mem_of_norm_eq_one`).

A **peak** (`TauCeti.IsPeak`) of a bounded function `F : X → E` is a point `x : X` where `‖F x‖`
strictly exceeds half of `⨆ y, ‖F y‖`, so `‖F y‖ ≤ 2 * ‖F x‖` for all `y`. In particular, any
point whose norm is less than half the norm at some test point cannot be a peak, so regional upper
bounds can rule out peaks there and localize where large values occur. Every bounded function taking
a strictly positive norm has a peak (`TauCeti.exists_isPeak_of_norm_pos`), and in particular every
nonzero bounded function into a normed additive group attains a peak (`TauCeti.exists_isPeak`).

## Main declarations

* `TauCeti.norm_sub_sq_le_two_mul` -- the squared triangle inequality through an intermediate
  point.
* `TauCeti.norm_add_add_sq_le_three_mul` -- the squared triangle inequality for three summands.
* `TauCeti.eNorm_sub_le_eNorm_sub_add_eNorm_sub` -- the triangle inequality for the extended norm.
* `TauCeti.mem_eball_iff_eNorm` -- `b ∈ eball a r ↔ ‖b - a‖ₑ < r`.
* `TauCeti.eNorm_lt_ofReal_iff` -- `‖x‖ₑ < ENNReal.ofReal r ↔ ‖x‖ < r`.
* `TauCeti.ofReal_lt_eNorm_iff` -- `ENNReal.ofReal r < ‖x‖ₑ ↔ r < ‖x‖` for `0 ≤ r`.
* `TauCeti.coe_le_ofReal_div_eNorm_iff` -- `r ≤ ENNReal.ofReal g / ‖ψ‖ₑ ↔ r * ‖ψ‖ ≤ g` for
  `g > 0`.
* `TauCeti.eNorm_mul_eNorm_le_coe_iff` -- `‖a‖ₑ * ‖b‖ₑ ≤ C ↔ ‖a‖ * ‖b‖ ≤ C` for `C : ℝ≥0`.
* `TauCeti.norm_sq_le_of_mul_norm_sub_sq_le` -- `c ‖a - b‖² ≤ r` with `c > 0` bounds `‖a‖²` by
  `2 / c * r + 2 ‖b‖²`.
* `TauCeti.inv_one_add_norm_sub_sq_le_one` -- the reciprocal transform `(1 + ‖x - a‖²)⁻¹` is at
  most `1`.
* `Set.Nontrivial.pos_of_forall_norm_le` -- in a normed group, a bound on the norms of a nontrivial
  set is positive.
* `TauCeti.eventually_notMem_of_forall_le_norm` -- a set at positive distance from `0` misses a
  neighbourhood of `0`.
* `TauCeti.exists_eNorm_sub_le_mul_of_reflTransGen` -- constants joined by a chain of related
  indices are uniformly close if constants at related indices are.
* `TauCeti.mapsTo_closedBall_of_forall_norm_le` -- a map bounded by `M` on `s` sends `s` into the
  closed ball of radius `2 * M` around any of its values on `s`.
* `TauCeti.eventually_norm_mul_lt` -- eventually near `0`, `‖x‖ * R < ρ` for any `ρ > 0`.
* `Filter.Tendsto.eventually_norm_lt_of_eventually_norm_lt` -- eventual bounds `‖g i‖ < r` for
  all `r > s` pass to `f` when `‖f i - g i‖ → 0`.
* `TauCeti.tendsto_of_forall_eventually_norm_sub_add_norm_le` -- `f a b → ξ b` for every `b`
  when `‖f a b - ξ b‖ + ‖g a b‖ → 0` uniformly in `b`.
* `TauCeti.add_ne_zero_of_norm_lt` -- `z + a ≠ 0` when `‖a‖ < ‖z‖`.
* `TauCeti.norm_div_le_of_nsmul_eq` -- `‖x‖ / n ≤ ‖y‖` when `n • y = x`.
* `TauCeti.sum_norm_sq_pos` -- `0 < ∑ i, ‖v i‖ ^ 2` for a nonzero finite family `v` in a normed
  group.
* `TauCeti.ne_zero_of_strictAnti_norm_of_not_isMax` -- in a family with strictly decreasing norms,
  only a term at a maximal index can vanish.
* `TauCeti.ne_zero_of_strictAnti_norm` -- the terms of a family with strictly decreasing norms,
  indexed without a maximum, are nonzero.
* `TauCeti.nonneg_of_forall_norm_lt` -- a constant bound on `‖f x‖` over a ball of positive radius
  about `0` is nonnegative.
* `TauCeti.subsingleton_or_nonneg_of_norm_le` -- a bound `‖g v‖ ≤ ε * ‖v‖` for every `v` in a
  normed group has `0 ≤ ε`, unless the domain is a subsingleton.
* `TauCeti.preimage_norm_sq_Icc` -- the squared norm lies in `[a², b²]` exactly when the norm
  lies in `[a, b]`, for nonnegative endpoints.
* `TauCeti.setOf_exists_norm_sub_le_eq_preimage` -- `{t | ∃ s ∈ S, ‖f t - s‖ ≤ ε}` is the
  preimage under `f` of the union of the closed `ε`-balls about the points of `S`.
* `Set.Finite.eventually_not_exists_norm_sub_le` -- a point `z` of a normed group off a finite set
  `S` satisfies `ε < ‖z - s‖` for every `s ∈ S` when `ε` is sufficiently close to `0`.
* `TauCeti.norm_le_div_of_isFixedPt` -- a fixed point `v` of `T` with `‖T v‖ ≤ R + γ ‖v‖` and
  `γ < 1` satisfies `‖v‖ ≤ R / (1 - γ)`.
* `TauCeti.norm_mul_mem_of_norm_eq_one` -- multiplying the elements of a set of radii by `‖u‖ = 1`
  stays in the set.
* `TauCeti.IsPeak`, `TauCeti.isPeak_iff`, `TauCeti.IsPeak.norm_le`, `TauCeti.IsPeak.ne_zero`,
  `TauCeti.IsPeak.of_norm_le`, `TauCeti.exists_isPeak_of_norm_pos`, `TauCeti.exists_isPeak` --
  peaks of bounded norm-valued functions, their basic bounds, and their existence.

## Attribution

`TauCeti.IsPeak`, `TauCeti.IsPeak.norm_le`, `TauCeti.IsPeak.ne_zero`, `TauCeti.IsPeak.of_norm_le`,
`TauCeti.exists_isPeak_of_norm_pos`, and `TauCeti.exists_isPeak` are adapted from
`New.Rows.IsPeak`, `New.Rows.IsPeak.norm_le`, `New.Rows.IsPeak.ne_zero`,
`New.Rows.IsPeak.of_norm_le`, and `New.Rows.exists_isPeak` in
`grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to `[Norm E]` and
(for `IsPeak.ne_zero` / `exists_isPeak`) to arbitrary `[SeminormedAddGroup E]` /
`[NormedAddGroup E]`.
-/

public section

open Metric Filter
open scoped ENNReal NNReal Topology

/-- **A lower bound from approximate left inverses.** Let `T` be continuous and let `R t` be a
family of maps in the other direction with `R t (T x) → x` along a filter, for every `x` in the
dense range of `f`. If the bound `‖R t y‖ ≤ K ‖y‖` for every `y` holds frequently along the filter,
then `‖x‖ ≤ K ‖T x‖` for every `x`. -/
theorem Continuous.norm_le_mul_norm_of_tendsto_leftInverse {E F α β : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {T : E → F} (hT : Continuous T)
    {f : α → E} (hf : DenseRange f) {l : Filter β} {R : β → F → E}
    (hR : ∀ a, Tendsto (fun t ↦ R t (T (f a))) l (𝓝 (f a)))
    {K : ℝ} (hK : ∃ᶠ t in l, ∀ y, ‖R t y‖ ≤ K * ‖y‖) (x : E) :
    ‖x‖ ≤ K * ‖T x‖ :=
  hf.induction_on x (isClosed_le continuous_norm (hT.norm.const_mul K)) fun a ↦
    le_of_tendsto_of_frequently (hR a).norm (hK.mono fun _ ht ↦ ht (T (f a)))

namespace TauCeti

/-- A real norm bound `‖f x‖ ≤ L * ‖x‖` yields a nonnegative real bound `C = max L 0`. -/
theorem exists_nnreal_norm_le_of_norm_le {α β : Type*} [SeminormedAddGroup α] [Norm β]
    {f : α → β} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L * ‖x‖) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨⟨max L 0, le_max_right L 0⟩, fun x ↦
    (hf x).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg x))⟩

/-- A bound `α ‖u_h - v‖ ≤ c + K ‖u - v‖` with `α > 0` gives
`‖u - u_h‖ ≤ (1 + K / α) ‖u - v‖ + c / α` by the triangle inequality. -/
theorem norm_sub_le_of_mul_norm_sub_le {V : Type*} [SeminormedAddGroup V]
    {α c K : ℝ} (hα : 0 < α) {u uh v : V}
    (h : α * ‖uh - v‖ ≤ c + K * ‖u - v‖) :
    ‖u - uh‖ ≤ (1 + K / α) * ‖u - v‖ + c / α := by
  have h' : ‖uh - v‖ ≤ K / α * ‖u - v‖ + c / α := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' hα]
    linarith
  calc ‖u - uh‖ ≤ ‖u - v‖ + ‖uh - v‖ := by
        rw [norm_sub_rev uh]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u - v‖ + (K / α * ‖u - v‖ + c / α) := by gcongr
    _ = (1 + K / α) * ‖u - v‖ + c / α := by ring

/-- For `x` in a normed group, an inf-sup bound `c ‖x‖ ≤ ‖y‖` with `c > 0` forces `x = 0` when
`y = 0`. -/
theorem eq_zero_of_mul_norm_le_norm {E F : Type*} [NormedAddGroup E] [SeminormedAddGroup F]
    {c : ℝ} (hc : 0 < c) {x : E} {y : F} (h : c * ‖x‖ ≤ ‖y‖) (hy : y = 0) : x = 0 :=
  norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [hy] using h) hc)

/-- **Squared triangle inequality.** The squared norm difference `‖a - b‖²` is at most twice the
sum of the squared norm differences `‖a - c‖²` and `‖b - c‖²` through an intermediate point `c`
(in a commutative seminormed group, these are the corresponding squared distances). -/
theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddGroup E] (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le_norm_sub_add_norm_sub a c b).trans_eq (by rw [norm_sub_rev c b])) 2).trans
    add_sq_le

/-- **Squared triangle inequality for three summands.** The squared norm of `a + b + c` is at most
three times the sum of the squared norms of `a`, `b` and `c`. -/
theorem norm_add_add_sq_le_three_mul {E : Type*} [SeminormedAddGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) norm_add₃_le 2).trans <| by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- **Triangle inequality for the extended norm.** `‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ`, the
extended-norm form of `norm_sub_le_norm_sub_add_norm_sub`. -/
theorem eNorm_sub_le_eNorm_sub_add_eNorm_sub {G : Type*} [SeminormedAddGroup G] (u v w : G) :
    ‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ := by
  simpa only [sub_add_sub_cancel] using eNorm_add_le (u - v) (v - w)

/-- A point lies in the open ball `Metric.eball a r` of extended radius exactly when its extended
norm distance to `a` is less than `r`, the extended-radius form of `mem_ball_iff_norm`. -/
theorem mem_eball_iff_eNorm {E : Type*} [SeminormedAddCommGroup E] {a b : E} {r : ℝ≥0∞} :
    b ∈ eball a r ↔ ‖b - a‖ₑ < r := by
  rw [mem_eball, eDist_eq_eNorm_sub]

/-- The extended norm of `x` is below `ENNReal.ofReal r` exactly when its norm is below `r`. -/
@[simp]
theorem eNorm_lt_ofReal_iff {E : Type*} [SeminormedAddGroup E] {x : E} {r : ℝ} :
    ‖x‖ₑ < ENNReal.ofReal r ↔ ‖x‖ < r := by
  simpa using edist_lt_ofReal (x := x) (y := 0)

/-- A nonnegative threshold is below the extended norm exactly when it is below the norm. -/
@[simp]
theorem ofReal_lt_eNorm_iff {E : Type*} [SeminormedAddGroup E] {x : E} {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < ‖x‖ₑ ↔ r < ‖x‖ := by
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr]

/-- For `g > 0`, a radius `r` is at most `ENNReal.ofReal g / ‖ψ‖ₑ` exactly when `r * ‖ψ‖ ≤ g`;
a vector `ψ` of norm zero gives the bound `⊤`. -/
theorem coe_le_ofReal_div_eNorm_iff {E : Type*} [SeminormedAddGroup E] {g : ℝ} (hg : 0 < g)
    (r : ℝ≥0) (ψ : E) :
    (r : ℝ≥0∞) ≤ ENNReal.ofReal g / ‖ψ‖ₑ ↔ r * ‖ψ‖ ≤ g := by
  rw [ENNReal.le_div_iff_mul_le (by simp [hg]) (by simp),
    ENNReal.le_ofReal_iff_toReal_le (by finiteness) hg.le]
  simp

/-- A product of extended norms is at most a finite bound `C` exactly when the product of the
real norms is. -/
theorem eNorm_mul_eNorm_le_coe_iff {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {a : E} {b : F} {C : ℝ≥0} : ‖a‖ₑ * ‖b‖ₑ ≤ C ↔ ‖a‖ * ‖b‖ ≤ C := by
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  norm_cast

/-- If `c ‖a - b‖² ≤ r` with `c > 0`, then `‖a‖² ≤ 2 / c * r + 2 ‖b‖²`: the squared triangle
inequality through `b`. -/
theorem norm_sq_le_of_mul_norm_sub_sq_le {E : Type*} [SeminormedAddGroup E] {a b : E}
    {c r : ℝ} (hc : 0 < c) (h : c * ‖a - b‖ ^ 2 ≤ r) :
    ‖a‖ ^ 2 ≤ 2 / c * r + 2 * ‖b‖ ^ 2 := by
  have hab : ‖a - b‖ ^ 2 ≤ r / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact h
  have htri := (pow_le_pow_left₀ (norm_nonneg a) (norm_le_norm_sub_add a b) 2).trans add_sq_le
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

/-- If `‖b‖² ≤ r² T` and `‖a - b‖² ≤ s² T` with `r, s ≥ 0`, then `‖a‖² ≤ (r + s)² T`: the
triangle inequality through `b`, in squared form with a common scale `T`. Adapted from
https://github.com/TauCetiProject/TauCeti/pull/50830 (sqrt-of-2). -/
theorem norm_sq_le_of_norm_sq_le_of_norm_sub_sq_le {E : Type*} [SeminormedAddGroup E] {a b : E}
    {r s T : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : ‖b‖ ^ 2 ≤ r ^ 2 * T)
    (hab : ‖a - b‖ ^ 2 ≤ s ^ 2 * T) :
    ‖a‖ ^ 2 ≤ (r + s) ^ 2 * T := by
  have hrsT : 0 ≤ r * s * T := by
    rcases eq_or_ne r 0 with rfl | hr₀
    · simp
    · have hT : 0 ≤ T := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) (sq_pos_of_ne_zero hr₀)
      positivity
  have hprod : ‖a - b‖ * ‖b‖ ≤ r * s * T := by
    refine le_of_sq_le_sq ?_ hrsT
    calc (‖a - b‖ * ‖b‖) ^ 2 = ‖a - b‖ ^ 2 * ‖b‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (s ^ 2 * T) * (r ^ 2 * T) := mul_le_mul hab hb (sq_nonneg _) ((sq_nonneg _).trans hab)
      _ = (r * s * T) ^ 2 := by ring
  have htri : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2
  nlinarith

/-- The reciprocal transform `(1 + ‖x - a‖²)⁻¹` of the squared norm expression `‖x - a‖²` is at
most `1`. -/
theorem inv_one_add_norm_sub_sq_le_one {E : Type*} [Sub E] [Norm E] (x a : E) :
    (1 + ‖x - a‖ ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

/-- In a normed group, a bound on the norms of a set with two distinct points is positive. -/
theorem _root_.Set.Nontrivial.pos_of_forall_norm_le {E : Type*} [NormedAddGroup E] {s : Set E}
    (hs : s.Nontrivial) {r : ℝ} (hr : ∀ x ∈ s, ‖x‖ ≤ r) : 0 < r := by
  obtain ⟨x, hxs, hx0⟩ := hs.exists_ne 0
  exact (norm_pos_iff.mpr hx0).trans_le (hr x hxs)

/-- A map bounded by `M` on a set `s` sends `s` into the closed ball of radius `2 * M` around its
value at any point `c ∈ s`. -/
theorem mapsTo_closedBall_of_forall_norm_le {α F : Type*} [SeminormedAddGroup F] {f : α → F}
    {s : Set α} {c : α} {M : ℝ} (hM : ∀ y ∈ s, ‖f y‖ ≤ M) (hc : c ∈ s) :
    Set.MapsTo f s (closedBall (f c) (2 * M)) := fun y hy => by
  rw [mem_closedBall]
  linarith [dist_le_norm_add_norm (f y) (f c), hM y hy, hM c hc]

/-- Eventually near `0`, the norm of `x` times a fixed real `R` is less than any `ρ > 0`. -/
theorem eventually_norm_mul_lt {E : Type*} [SeminormedAddGroup E] (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 (0 : E), ‖x‖ * R < ρ :=
  (tendsto_norm_zero.mul_const R).eventually (gt_mem_nhds (by rwa [zero_mul]))

/-- **Eventual norm bounds survive a vanishing perturbation.** If `‖f i - g i‖ → 0` along `l` and
every `r > s` eventually bounds `‖g i‖`, then every `r > s` eventually bounds `‖f i‖`. The
seminormed group may vary with the index, as for matrices of growing size. -/
theorem _root_.Filter.Tendsto.eventually_norm_lt_of_eventually_norm_lt {ι : Type*}
    {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)] {l : Filter ι} {f g : ∀ i, E i} {s : ℝ}
    (hfg : Tendsto (fun i ↦ ‖f i - g i‖) l (𝓝 0)) (hg : ∀ r > s, ∀ᶠ i in l, ‖g i‖ < r) :
    ∀ r > s, ∀ᶠ i in l, ‖f i‖ < r := by
  intro r hr
  filter_upwards [hg ((r + s) / 2) (by linarith),
    hfg.eventually_lt_const (by linarith : (0 : ℝ) < (r - s) / 2)] with i hgi hfgi
  exact (norm_le_norm_sub_add (f i) (g i)).trans_lt ((add_lt_add hfgi hgi).trans_eq (by ring))

/-- A set whose elements have norms bounded below by some `ε > 0` misses a neighbourhood of `0`. In
particular it does not contain `0`, by `Filter.Eventually.self_of_nhds`. -/
theorem eventually_notMem_of_forall_le_norm {E : Type*} [SeminormedAddGroup E] {U : Set E}
    (hU : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) : ∀ᶠ r in 𝓝 0, r ∉ U := by
  obtain ⟨ε, hε, h⟩ := hU
  exact Metric.eventually_nhds_iff.2
    ⟨ε, hε, fun r hr hrU ↦ (h r hrU).not_gt (by rwa [← dist_zero_right])⟩

/-- If `‖f a b - ξ b‖ + ‖g a b‖` tends to zero along `l` uniformly in `b`, then `f a b` tends to
`ξ b` for every `b`, whatever the error term `g`. -/
theorem tendsto_of_forall_eventually_norm_sub_add_norm_le {α β V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddGroup W] {l : Filter α} {f : α → β → V}
    {g : α → β → W} {ξ : β → V} (h : ∀ ε > 0, ∀ᶠ a in l, ∀ b, ‖f a b - ξ b‖ + ‖g a b‖ ≤ ε)
    (b : β) : Tendsto (fun a ↦ f a b) l (𝓝 (ξ b)) :=
  Metric.tendsto_nhds.2 fun ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun a ha ↦ by
    rw [dist_eq_norm]
    linarith [ha b, norm_nonneg (g a b)]

/-- A sum `z + a` with `‖a‖ < ‖z‖` is nonzero. -/
theorem add_ne_zero_of_norm_lt {E : Type*} [SeminormedAddGroup E] {a z : E} (h : ‖a‖ < ‖z‖) :
    z + a ≠ 0 :=
  fun h' ↦ h.ne' (by rw [eq_neg_of_add_eq_zero_left h', norm_neg])

/-- If `n • y = x`, then `‖x‖ / n ≤ ‖y‖`: a point `y` is at least `1 / n` times as long as its
multiple `n • y`. For `n = 0` both sides degenerate to `0 ≤ ‖y‖`. -/
theorem norm_div_le_of_nsmul_eq {E : Type*} [SeminormedAddGroup E] {n : ℕ} {x y : E}
    (h : n • y = x) : ‖x‖ / n ≤ ‖y‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), mul_comm, ← h]
  exact norm_nsmul_le

/-- The sum `∑ i, ‖v i‖ ^ 2` of the squared norms of a nonzero finite family `v` in a normed group
is positive. -/
theorem sum_norm_sq_pos {ι E : Type*} [Fintype ι] [NormedAddGroup E] {v : ι → E} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ ↦ by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- If the norms of a family `d` decrease strictly, every term `d i` at an index `i` that is not
maximal is nonzero: its norm exceeds the nonnegative norm of a later term. -/
theorem ne_zero_of_strictAnti_norm_of_not_isMax {ι E : Type*} [Preorder ι] [SeminormedAddGroup E]
    {d : ι → E} (hdec : StrictAnti fun i ↦ ‖d i‖) {i : ι} (hi : ¬ IsMax i) : d i ≠ 0 :=
  have ⟨_, hj⟩ := not_isMax_iff.1 hi
  ne_zero_of_norm_ne_zero ((norm_nonneg _).trans_lt (hdec hj)).ne'

/-- If the norms of a family `d` indexed by an order without maximum decrease strictly, every
term of `d` is nonzero. -/
theorem ne_zero_of_strictAnti_norm {ι E : Type*} [Preorder ι] [NoMaxOrder ι]
    [SeminormedAddGroup E] {d : ι → E} (hdec : StrictAnti fun i ↦ ‖d i‖) (i : ι) : d i ≠ 0 :=
  ne_zero_of_strictAnti_norm_of_not_isMax hdec (not_isMax i)

/-- Families of vectors joined by a chain of related indices are uniformly close, if the vectors at
related indices are: if `‖a k j - a k i‖ₑ ≤ D * G k` for related `i j` and all `k`, then the
same holds, with a constant `D'` independent of `k`, for any `j` reachable from `i₀`. -/
theorem exists_eNorm_sub_le_mul_of_reflTransGen {κ F ι : Type*} [SeminormedAddGroup F]
    {R : ι → ι → Prop} {i₀ : ι} {a : κ → ι → F} {G : κ → ℝ≥0∞}
    (hadj : ∀ i j, R i j → ∃ D : ℝ≥0, ∀ k, ‖a k j - a k i‖ₑ ≤ D * G k) {j : ι}
    (hj : Relation.ReflTransGen R i₀ j) :
    ∃ D : ℝ≥0, ∀ k, ‖a k j - a k i₀‖ₑ ≤ D * G k := by
  induction hj with
  | refl => exact ⟨0, fun _ ↦ by simp⟩
  | @tail j l _ hjl ih =>
    obtain ⟨D₁, hD₁⟩ := ih
    obtain ⟨D₂, hD₂⟩ := hadj j l hjl
    refine ⟨D₂ + D₁, fun k ↦ ?_⟩
    calc ‖a k l - a k i₀‖ₑ ≤ ‖a k l - a k j‖ₑ + ‖a k j - a k i₀‖ₑ :=
          eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
      _ ≤ D₂ * G k + D₁ * G k := add_le_add (hD₂ k) (hD₁ k)
      _ = ↑(D₂ + D₁) * G k := by push_cast; ring

/-- A constant bound on `‖f x‖` over a ball of positive radius about `0` is nonnegative, since the
ball contains `0`. -/
theorem nonneg_of_forall_norm_lt {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : E → F} {δ B : ℝ} (hδ : 0 < δ) (hf : ∀ x : E, ‖x‖ < δ → ‖f x‖ ≤ B) :
    0 ≤ B :=
  (norm_nonneg _).trans <| hf 0 (by simpa using hδ)

/-- A bound `‖g v‖ ≤ ε * ‖v‖` for every `v` in a normed group has `0 ≤ ε`, unless the domain is a
subsingleton. -/
theorem subsingleton_or_nonneg_of_norm_le {E F : Type*} [NormedAddGroup E] [SeminormedAddGroup F]
    {g : E → F} {ε : ℝ} (hε : ∀ v, ‖g v‖ ≤ ε * ‖v‖) : Subsingleton E ∨ 0 ≤ ε := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact .inl h
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact .inr (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hε v)) (norm_pos_iff.2 hv))

open Set in
/-- For `0 ≤ a` and `0 ≤ b`, the preimage of `[a², b²]` under `x ↦ ‖x‖²` is the set of
points `x` with `a ≤ ‖x‖ ≤ b`. -/
theorem preimage_norm_sq_Icc {V : Type*} [SeminormedAddGroup V] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun x : V ↦ ‖x‖ ^ 2) ⁻¹' Icc (a ^ 2) (b ^ 2) = {x | ‖x‖ ∈ Icc a b} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, mem_Icc, sq_le_sq₀ ha (norm_nonneg x),
    sq_le_sq₀ (norm_nonneg x) hb]

/-- The set of points at which `f` comes within `ε` of some point of `S` is the preimage under `f`
of the union of the closed `ε`-balls about the points of `S`. -/
theorem setOf_exists_norm_sub_le_eq_preimage {α E : Type*} [SeminormedAddCommGroup E] (f : α → E)
    (S : Set E) (ε : ℝ) :
    {t | ∃ s ∈ S, ‖f t - s‖ ≤ ε} = f ⁻¹' ⋃ s ∈ S, closedBall s ε := by
  ext; simp [dist_eq_norm]

/-- **A point off a finite set keeps positive norm differences from it.** In a normed group, if `z`
is not in the finite set `S`, then for every `ε` sufficiently close to `0` the norm difference
`‖z - s‖` exceeds `ε` for every `s ∈ S` (in a commutative normed group, `z` stays farther than `ε`
from `S`). -/
theorem _root_.Set.Finite.eventually_not_exists_norm_sub_le {E : Type*} [NormedAddGroup E] {z : E}
    {S : Set E} (hS : S.Finite) (hz : z ∉ S) : ∀ᶠ ε in 𝓝 (0 : ℝ), ¬ ∃ s ∈ S, ‖z - s‖ ≤ ε := by
  -- Each of the finitely many norm differences `‖z - s‖` is positive.
  have hlt : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ S, ε < ‖z - s‖ :=
    hS.eventually_all.mpr fun s hs ↦
      eventually_lt_nhds <| norm_sub_pos_iff.mpr fun h : z = s ↦ hz (h ▸ hs)
  filter_upwards [hlt] with ε hε ⟨s, hs, hle⟩
  exact (hε s hs).not_ge hle

/-- A fixed point `v` of a map `T` with `‖T v‖ ≤ R + γ ‖v‖` for some `γ < 1` has norm at most
`R / (1 - γ)`. -/
theorem norm_le_div_of_isFixedPt {E : Type*} [Norm E] {T : E → E} {v : E} {R γ : ℝ}
    (hγ : γ < 1) (hT : ‖T v‖ ≤ R + γ * ‖v‖) (hv : Function.IsFixedPt T v) :
    ‖v‖ ≤ R / (1 - γ) := by
  rw [hv.eq] at hT
  rw [le_div_iff₀ (sub_pos.2 hγ)]
  linarith

/-- Multiplying radii by the norm of an element of norm one preserves every set of radii. This
is the condition under which the substitution `t ↦ u t` maps series converging on `I` to series
converging on `I`. -/
theorem norm_mul_mem_of_norm_eq_one {α : Type*} [Norm α] {u : α} (hu : ‖u‖ = 1) {I : Set ℝ} :
    ∀ ρ ∈ I, ‖u‖ * ρ ∈ I := fun ρ hρ ↦ by rwa [hu, one_mul]

/-- A **peak** of a bounded function `F : X → E` is a point `x : X` where `‖F x‖` exceeds half
of `⨆ y, ‖F y‖`. -/
structure IsPeak {X E : Type*} [Norm E] (F : X → E) (x : X) : Prop where
  /-- The norms `‖F y‖` are bounded above. -/
  bddAbove : BddAbove (Set.range fun y : X ↦ ‖F y‖)
  /-- The norm at `x` strictly exceeds half of the supremum. -/
  half_lt : (⨆ y : X, ‖F y‖) / 2 < ‖F x‖

/-- A point `x` is a peak of `F` if and only if `y ↦ ‖F y‖` is bounded above and
`(⨆ y, ‖F y‖) / 2 < ‖F x‖`. -/
theorem isPeak_iff {X E : Type*} [Norm E] {F : X → E} {x : X} :
    IsPeak F x ↔ BddAbove (Set.range fun y : X ↦ ‖F y‖) ∧ (⨆ y : X, ‖F y‖) / 2 < ‖F x‖ :=
  ⟨fun h ↦ ⟨h.bddAbove, h.half_lt⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsPeak

/-- At a peak `x` of `F`, every value has norm at most `2 * ‖F x‖`. -/
theorem norm_le {X E : Type*} [Norm E] {F : X → E} {x : X} (hx : IsPeak F x) (y : X) :
    ‖F y‖ ≤ 2 * ‖F x‖ := by
  linarith [le_ciSup hx.bddAbove y, hx.half_lt]

/-- A function is nonzero at any peak. -/
@[grind →]
theorem ne_zero {X E : Type*} [SeminormedAddGroup E] {F : X → E} {x : X} (hx : IsPeak F x) :
    F x ≠ 0 :=
  ne_zero_of_norm_ne_zero (by linarith [le_ciSup hx.bddAbove x, hx.half_lt])

/-- Any point where `‖F‖` is at least as large as at a peak is also a peak. -/
theorem of_norm_le {X E : Type*} [Norm E] {F : X → E} {x y : X} (hx : IsPeak F x)
    (hxy : ‖F x‖ ≤ ‖F y‖) : IsPeak F y :=
  ⟨hx.bddAbove, hx.half_lt.trans_le hxy⟩

end IsPeak

/-- Every bounded function `F : X → E` taking a value of strictly positive norm has a peak. -/
theorem exists_isPeak_of_norm_pos {X E : Type*} [Norm E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hpos : ∃ y : X, 0 < ‖F y‖) :
    ∃ x : X, IsPeak F x := by
  obtain ⟨y, hy⟩ := hpos
  have hsup : 0 < ⨆ y : X, ‖F y‖ := hy.trans_le (le_ciSup hbdd y)
  have _ : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (half_lt_self hsup)
  exact ⟨x, hbdd, hx⟩

/-- Every nonzero bounded function `F : X → E` into a normed additive group has a peak. -/
theorem exists_isPeak {X E : Type*} [NormedAddGroup E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x :=
  exists_isPeak_of_norm_pos hbdd <| by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hF₀
    exact ⟨y, norm_pos_iff.mpr hy⟩

end TauCeti
