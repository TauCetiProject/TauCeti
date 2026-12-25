/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Dynamics.Flow.Stable

/-!
# Global strong and weak stable sets of a flow

For a flow `g` of `ℝ` on a pseudometric space, the *strong stable set* `W^s(x)` of a point `x`
consists of the points `y` with `dist (g t y) (g t x) → 0` as `t → ∞`: the two orbits are compared
at equal times. For a real `c`, the set `W^s_{<c}(x)` consists of the points `y` with
`limsup (1/t) log (dist (g t y) (g t x)) < c`, where `log 0 = -∞`. The *weak stable set*
`W^cs(x)` is the union of the images `g v '' W^s(x)` over all times `v`, so its points are
asymptotic to the orbit of `x` up to a constant time shift. The stable set of a set `Λ` consists of
the points `y` with `Metric.infDist (g t y) Λ → 0`. The unstable sets are the stable sets of the
reversed flow `g.reverse`. No hyperbolicity is assumed.

The set `Flow.stableSet g x` of the points whose orbit converges to the point `x` itself is a
different notion: it is empty unless `x` is a rest point, and at a rest point it is both the strong
and the weak stable set of `x`.

These are the flow versions of `TauCeti.stableSet`, `TauCeti.stableSetRateLT` and
`TauCeti.stableSetOfSet`, which are defined for the iterates of a map.

## Main definitions

* `Flow.strongStableSet g x`, `Flow.strongUnstableSet g x`: the strong stable and unstable sets.
* `Flow.strongStableSetRateLT g c x`: the points whose distance to the moving point `g t x` has an
  exponential growth rate below `c`. For `c = 0` it is the exponential strong stable set. The
  unstable version is `g.reverse.strongStableSetRateLT c x`.
* `Flow.weakStableSet g x`, `Flow.weakUnstableSet g x`: the weak stable and unstable sets.
* `Flow.stableSetOfSet g Λ`, `Flow.unstableSetOfSet g Λ`: the stable and unstable sets of a set.

## Main results

* `Flow.mem_strongStableSetRateLT_iff_exists`: `y ∈ W^s_{<c}(x)` exactly when
  `dist (g t y) (g t x) ≤ C * exp (a * t)` for all `t ≥ 0`, for some `C > 0` and `a < c`.
* `Flow.equivalence_mem_strongStableSet`, `Flow.equivalence_mem_strongStableSetRateLT`,
  `Flow.equivalence_mem_weakStableSet`: lying in the same strong stable set, or the same weak stable
  set, is an equivalence relation, so two such sets are equal or disjoint.
* `Flow.image_strongStableSet`, `Flow.image_strongStableSetRateLT`: `g t '' W^s(x) = W^s(g t x)` for
  every real `t`. The weak stable set is invariant under the flow (`Flow.isInvariant_weakStableSet`)
  and the same for all the points of an orbit (`Flow.weakStableSet_apply`).
* `Flow.strongStableSet_reverse` and its variants: reversing the flow exchanges the stable and
  unstable sets.
* `Flow.strongStableSet_timeChange` and its variants: a time change by a factor `a > 0` keeps the
  stable and unstable sets and multiplies the exponential rates by `a`.
* `Flow.strongStableSet_eq_stableSet`, `Flow.weakStableSet_eq_stableSet`: at a rest point these sets
  are `Flow.stableSet g x`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*,
  Invent. Math. 29 (1975), 181–202, §1: the local strong stable and unstable sets, of which the
  sets of this file are the global forms.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- The (global) **strong stable set** `W^s(x)` of a flow: the points `y` whose forward orbit is
asymptotic to that of `x` at equal times, `dist (g t y) (g t x) → 0` as `t → ∞`. -/
def strongStableSet (g : Flow ℝ X) (x : X) : Set X :=
  {y | Tendsto (fun t : ℝ ↦ dist (g t y) (g t x)) atTop (𝓝 0)}

/-- The (global) **strong unstable set** `W^u(x)` of a flow: the points `y` whose backward orbit is
asymptotic to that of `x` at equal times. It is the strong stable set of the reversed flow. -/
def strongUnstableSet (g : Flow ℝ X) (x : X) : Set X :=
  g.reverse.strongStableSet x

/-- The set `W^s_{<c}(x)` of the points `y` for which the distance of the orbits of `y` and `x` at
equal times has an exponential growth rate below `c`:
`limsup (1/t) log (dist (g t y) (g t x)) < c` as the real time `t` tends to `∞`, where
`log 0 = -∞`. For `c = 0` it is the exponential strong stable set of `x`. -/
def strongStableSetRateLT (g : Flow ℝ X) (c : ℝ) (x : X) : Set X :=
  {y | limsup (fun t : ℝ ↦ ENNReal.log (edist (g t y) (g t x)) / (t : EReal)) atTop < c}

/-- The (global) **weak stable set** `W^cs(x)` of a flow: the union over all times `v` of the images
of the strong stable set of `x` under the time-`v` map. -/
def weakStableSet (g : Flow ℝ X) (x : X) : Set X :=
  ⋃ v : ℝ, g v '' g.strongStableSet x

/-- The (global) **weak unstable set** `W^cu(x)` of a flow: the union over all times `v` of the
images of the strong unstable set of `x` under the time-`v` map. It is the weak stable set of the
reversed flow. -/
def weakUnstableSet (g : Flow ℝ X) (x : X) : Set X :=
  g.reverse.weakStableSet x

/-- The stable set `W^s(Λ)` of a set `Λ`: the points `y` whose forward orbit converges to `Λ`,
`Metric.infDist (g t y) Λ → 0` as `t → ∞`. It is meant for a nonempty invariant set `Λ`. -/
def stableSetOfSet (g : Flow ℝ X) (Λ : Set X) : Set X :=
  {y | Tendsto (fun t : ℝ ↦ Metric.infDist (g t y) Λ) atTop (𝓝 0)}

/-- The unstable set `W^u(Λ)` of a set `Λ`: the points `y` whose backward orbit converges to `Λ`.
It is the stable set of `Λ` for the reversed flow. -/
def unstableSetOfSet (g : Flow ℝ X) (Λ : Set X) : Set X :=
  g.reverse.stableSetOfSet Λ

variable {g : Flow ℝ X} {x y z : X} {c c' : ℝ} {Λ : Set X}

theorem mem_strongStableSet_iff :
    y ∈ g.strongStableSet x ↔ Tendsto (fun t : ℝ ↦ dist (g t y) (g t x)) atTop (𝓝 0) := Iff.rfl

theorem mem_strongUnstableSet_iff :
    y ∈ g.strongUnstableSet x ↔
      Tendsto (fun t : ℝ ↦ dist (g (-t) y) (g (-t) x)) atTop (𝓝 0) := by
  simp only [strongUnstableSet, mem_strongStableSet_iff, reverse_apply]

theorem mem_strongStableSetRateLT_iff :
    y ∈ g.strongStableSetRateLT c x ↔
      limsup (fun t : ℝ ↦ ENNReal.log (edist (g t y) (g t x)) / (t : EReal)) atTop < c := Iff.rfl

theorem mem_stableSetOfSet_iff :
    y ∈ g.stableSetOfSet Λ ↔ Tendsto (fun t : ℝ ↦ Metric.infDist (g t y) Λ) atTop (𝓝 0) := Iff.rfl

theorem mem_unstableSetOfSet_iff :
    y ∈ g.unstableSetOfSet Λ ↔
      Tendsto (fun t : ℝ ↦ Metric.infDist (g (-t) y) Λ) atTop (𝓝 0) := by
  simp only [unstableSetOfSet, mem_stableSetOfSet_iff, reverse_apply]

/-! ### Exponential rates -/

/-- At a positive time `t`, the bound `(1/t) log d ≤ a` on a distance `d` says `d ≤ exp (a * t)`. -/
private theorem log_edist_div_le_iff {a t : ℝ} (ht : 0 < t) :
    ENNReal.log (edist x y) / (t : EReal) ≤ a ↔ dist x y ≤ Real.exp (a * t) := by
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 ht) (EReal.coe_ne_top t), ← EReal.coe_mul,
    ← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe, edist_dist, mul_comm t a,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]

/-- A point lies in `W^s_{<c}(x)` exactly when, for some `a < c` and some `C`, its distance to the
moving point `g t x` is at most `C * exp (a * t)` for all large times `t`. -/
theorem mem_strongStableSetRateLT_iff_eventually :
    y ∈ g.strongStableSetRateLT c x ↔
      ∃ a < c, ∃ C : ℝ, ∀ᶠ t in atTop, dist (g t y) (g t x) ≤ C * Real.exp (a * t) := by
  rw [mem_strongStableSetRateLT_iff]
  constructor
  · intro h
    obtain ⟨a, hua, hac⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨a, EReal.coe_lt_coe_iff.1 hac, 1, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hua, eventually_gt_atTop 0] with t hta ht
    rw [one_mul]
    exact (log_edist_div_le_iff ht).1 hta.le
  · rintro ⟨a, hac, C, h⟩
    -- the constant `C` is absorbed by a rate `b` between `a` and `c`
    obtain ⟨b, hab, hbc⟩ := exists_between hac
    refine lt_of_le_of_lt (limsup_le_of_le (a := (b : EReal)) (by isBoundedDefault) ?_)
      (EReal.coe_lt_coe_iff.2 hbc)
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((b - a) * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.2 hab))
    filter_upwards [h, eventually_gt_atTop 0, hlim.eventually_ge_atTop C] with t hta ht htC
    refine (log_edist_div_le_iff ht).2 (hta.trans ?_)
    calc C * Real.exp (a * t) ≤ Real.exp ((b - a) * t) * Real.exp (a * t) := by gcongr
      _ = Real.exp (b * t) := by rw [← Real.exp_add]; ring_nf

/-- A point lies in `W^s_{<c}(x)` exactly when its distance to the moving point `g t x` is at most
`C * exp (a * t)` at all times `t ≥ 0`, for some `C > 0` and some `a < c`. -/
theorem mem_strongStableSetRateLT_iff_exists :
    y ∈ g.strongStableSetRateLT c x ↔
      ∃ a < c, ∃ C > 0, ∀ t : ℝ, 0 ≤ t → dist (g t y) (g t x) ≤ C * Real.exp (a * t) := by
  rw [mem_strongStableSetRateLT_iff_eventually]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun ⟨C, h⟩ ↦ ?_, fun ⟨C, _, h⟩ ↦
    ⟨C, (eventually_ge_atTop 0).mono h⟩⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  -- on the compact interval `[0, T]` the quotient of the two sides is bounded
  have hcont : Continuous fun t : ℝ ↦ dist (g t y) (g t x) * Real.exp (-(a * t)) :=
    ((g.continuous_eval_const y).dist (g.continuous_eval_const x)).mul (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hcont.continuousOn
  refine ⟨max 1 (max C M), by positivity, fun t ht ↦ ?_⟩
  rcases le_total T t with htT | htT
  · refine (hT t htT).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hle : dist (g t y) (g t x) * Real.exp (-(a * t)) ≤ max 1 (max C M) :=
      (hM (mem_image_of_mem _ ⟨ht, htT⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hle

/-- The sets `W^s_{<c}(x)` increase with the rate `c`. -/
theorem strongStableSetRateLT_mono (h : c ≤ c') :
    g.strongStableSetRateLT c x ⊆ g.strongStableSetRateLT c' x :=
  fun _ hy ↦ lt_of_lt_of_le hy (EReal.coe_le_coe_iff.2 h)

/-- For `c ≤ 0` the points of `W^s_{<c}(x)` lie in the strong stable set of `x`. -/
theorem strongStableSetRateLT_subset_strongStableSet (hc : c ≤ 0) :
    g.strongStableSetRateLT c x ⊆ g.strongStableSet x := by
  intro y hy
  obtain ⟨a, hac, C, h⟩ := mem_strongStableSetRateLT_iff_eventually.1 hy
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) h ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (hac.trans_le hc))).const_mul C

/-! ### Strong stable sets are the classes of an equivalence relation -/

@[simp]
theorem mem_strongStableSet_self : x ∈ g.strongStableSet x := by
  simp [mem_strongStableSet_iff]

theorem mem_strongStableSet_comm : y ∈ g.strongStableSet x ↔ x ∈ g.strongStableSet y := by
  simp only [mem_strongStableSet_iff, dist_comm]

/-- Lying in the strong stable set of a point is a transitive relation. -/
theorem mem_strongStableSet_trans (hzy : z ∈ g.strongStableSet y) (hyx : y ∈ g.strongStableSet x) :
    z ∈ g.strongStableSet x :=
  squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _)
    (by simpa using Tendsto.add hzy hyx)

/-- The relation `y ∈ W^s(x)` is an equivalence relation. -/
theorem equivalence_mem_strongStableSet (g : Flow ℝ X) :
    Equivalence fun y x ↦ y ∈ g.strongStableSet x where
  refl _ := mem_strongStableSet_self
  symm := mem_strongStableSet_comm.1
  trans := mem_strongStableSet_trans

/-- The strong stable set of a point of `W^s(x)` is `W^s(x)`. -/
theorem strongStableSet_eq_of_mem (h : y ∈ g.strongStableSet x) :
    g.strongStableSet y = g.strongStableSet x :=
  Subset.antisymm (fun _ hz ↦ mem_strongStableSet_trans hz h)
    fun _ hz ↦ mem_strongStableSet_trans hz (mem_strongStableSet_comm.1 h)

/-- Two strong stable sets are equal or disjoint. -/
theorem strongStableSet_eq_or_disjoint (g : Flow ℝ X) (x y : X) :
    g.strongStableSet x = g.strongStableSet y ∨
      Disjoint (g.strongStableSet x) (g.strongStableSet y) :=
  or_iff_not_imp_right.2 fun h ↦ by
    obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
    exact (strongStableSet_eq_of_mem hzx).symm.trans (strongStableSet_eq_of_mem hzy)

@[simp]
theorem mem_strongStableSetRateLT_self : x ∈ g.strongStableSetRateLT c x :=
  mem_strongStableSetRateLT_iff_eventually.2 ⟨c - 1, sub_one_lt c, 0, by simp⟩

theorem mem_strongStableSetRateLT_comm :
    y ∈ g.strongStableSetRateLT c x ↔ x ∈ g.strongStableSetRateLT c y := by
  simp only [mem_strongStableSetRateLT_iff, edist_comm]

/-- Lying in the set `W^s_{<c}` of a point is a transitive relation. -/
theorem mem_strongStableSetRateLT_trans (hzy : z ∈ g.strongStableSetRateLT c y)
    (hyx : y ∈ g.strongStableSetRateLT c x) : z ∈ g.strongStableSetRateLT c x := by
  obtain ⟨a, ha, C, hC, h⟩ := mem_strongStableSetRateLT_iff_exists.1 hzy
  obtain ⟨b, hb, D, hD, h'⟩ := mem_strongStableSetRateLT_iff_exists.1 hyx
  refine mem_strongStableSetRateLT_iff_exists.2
    ⟨max a b, max_lt ha hb, C + D, by positivity, fun t ht ↦ ?_⟩
  calc dist (g t z) (g t x) ≤ C * Real.exp (a * t) + D * Real.exp (b * t) :=
        (dist_triangle _ (g t y) _).trans (add_le_add (h t ht) (h' t ht))
    _ ≤ C * Real.exp (max a b * t) + D * Real.exp (max a b * t) := by
        gcongr
        · exact le_max_left a b
        · exact le_max_right a b
    _ = (C + D) * Real.exp (max a b * t) := by ring

/-- The relation `y ∈ W^s_{<c}(x)` is an equivalence relation. -/
theorem equivalence_mem_strongStableSetRateLT (g : Flow ℝ X) (c : ℝ) :
    Equivalence fun y x ↦ y ∈ g.strongStableSetRateLT c x where
  refl _ := mem_strongStableSetRateLT_self
  symm := mem_strongStableSetRateLT_comm.1
  trans := mem_strongStableSetRateLT_trans

/-- The set `W^s_{<c}` of a point of `W^s_{<c}(x)` is `W^s_{<c}(x)`. -/
theorem strongStableSetRateLT_eq_of_mem (h : y ∈ g.strongStableSetRateLT c x) :
    g.strongStableSetRateLT c y = g.strongStableSetRateLT c x :=
  Subset.antisymm (fun _ hz ↦ mem_strongStableSetRateLT_trans hz h)
    fun _ hz ↦ mem_strongStableSetRateLT_trans hz (mem_strongStableSetRateLT_comm.1 h)

/-- For a given rate `c`, two sets `W^s_{<c}` are equal or disjoint. -/
theorem strongStableSetRateLT_eq_or_disjoint (g : Flow ℝ X) (c : ℝ) (x y : X) :
    g.strongStableSetRateLT c x = g.strongStableSetRateLT c y ∨
      Disjoint (g.strongStableSetRateLT c x) (g.strongStableSetRateLT c y) :=
  or_iff_not_imp_right.2 fun h ↦ by
    obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
    exact (strongStableSetRateLT_eq_of_mem hzx).symm.trans (strongStableSetRateLT_eq_of_mem hzy)

/-! ### Equivariance of the strong stable sets -/

/-- The point `g s y` lies in the strong stable set of `g s x` exactly when `y` lies in that of
`x`, for every real time `s`. -/
@[simp]
theorem apply_mem_strongStableSet_iff (s : ℝ) :
    g s y ∈ g.strongStableSet (g s x) ↔ y ∈ g.strongStableSet x := by
  simp only [mem_strongStableSet_iff, ← g.map_add]
  have h := tendsto_map'_iff (f := fun t : ℝ ↦ dist (g t y) (g t x))
    (g := fun t : ℝ ↦ t + s) (x := atTop) (y := 𝓝 0)
  rw [map_add_atTop_eq] at h
  exact h.symm

/-- The point `g s y` lies in `W^s_{<c}(g s x)` exactly when `y` lies in `W^s_{<c}(x)`, for every
real time `s`. -/
@[simp]
theorem apply_mem_strongStableSetRateLT_iff (s : ℝ) :
    g s y ∈ g.strongStableSetRateLT c (g s x) ↔ y ∈ g.strongStableSetRateLT c x := by
  have key (s : ℝ) (x y : X) (hy : y ∈ g.strongStableSetRateLT c x) :
      g s y ∈ g.strongStableSetRateLT c (g s x) := by
    obtain ⟨a, ha, C, h⟩ := mem_strongStableSetRateLT_iff_eventually.1 hy
    refine mem_strongStableSetRateLT_iff_eventually.2 ⟨a, ha, C * Real.exp (a * s), ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop s tendsto_id).eventually h] with t ht
    rw [← g.map_add, ← g.map_add]
    refine ht.trans_eq ?_
    rw [id, mul_assoc, ← Real.exp_add]
    ring_nf
  exact ⟨fun h ↦ by simpa only [g.map_neg_apply_map] using key (-s) _ _ h, key s x y⟩

/-- The preimage of the strong stable set of `g s x` under the time-`s` map is that of `x`. -/
@[simp]
theorem preimage_strongStableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s ⁻¹' g.strongStableSet (g s x) = g.strongStableSet x :=
  Set.ext fun _ ↦ apply_mem_strongStableSet_iff s

/-- The preimage of `W^s_{<c}(g s x)` under the time-`s` map is `W^s_{<c}(x)`. -/
@[simp]
theorem preimage_strongStableSetRateLT (g : Flow ℝ X) (c s : ℝ) (x : X) :
    g s ⁻¹' g.strongStableSetRateLT c (g s x) = g.strongStableSetRateLT c x :=
  Set.ext fun _ ↦ apply_mem_strongStableSetRateLT_iff s

/-- The time-`s` map carries the strong stable set of `x` onto that of `g s x`, for every real time
`s`. -/
theorem image_strongStableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s '' g.strongStableSet x = g.strongStableSet (g s x) := by
  rw [← g.preimage_strongStableSet s x,
    image_preimage_eq _ fun y ↦ ⟨g (-s) y, g.map_apply_map_neg s y⟩]

/-- The time-`s` map carries `W^s_{<c}(x)` onto `W^s_{<c}(g s x)`, for every real time `s`. -/
theorem image_strongStableSetRateLT (g : Flow ℝ X) (c s : ℝ) (x : X) :
    g s '' g.strongStableSetRateLT c x = g.strongStableSetRateLT c (g s x) := by
  rw [← g.preimage_strongStableSetRateLT c s x,
    image_preimage_eq _ fun y ↦ ⟨g (-s) y, g.map_apply_map_neg s y⟩]

/-! ### Weak stable sets -/

/-- The weak stable set of `x` is the union of the strong stable sets of the points of the orbit of
`x`. -/
theorem weakStableSet_eq_iUnion (g : Flow ℝ X) (x : X) :
    g.weakStableSet x = ⋃ v : ℝ, g.strongStableSet (g v x) := by
  simp only [weakStableSet, image_strongStableSet]

theorem mem_weakStableSet_iff :
    y ∈ g.weakStableSet x ↔ ∃ v : ℝ, y ∈ g.strongStableSet (g v x) := by
  rw [weakStableSet_eq_iUnion, mem_iUnion]

theorem strongStableSet_subset_weakStableSet (g : Flow ℝ X) (x : X) :
    g.strongStableSet x ⊆ g.weakStableSet x :=
  fun _ hy ↦ mem_weakStableSet_iff.2 ⟨0, by rwa [g.map_zero_apply]⟩

@[simp]
theorem mem_weakStableSet_self : x ∈ g.weakStableSet x :=
  g.strongStableSet_subset_weakStableSet x mem_strongStableSet_self

/-- The orbit of `x` lies in the weak stable set of `x`. -/
theorem orbit_subset_weakStableSet (g : Flow ℝ X) (x : X) : orbit g x ⊆ g.weakStableSet x := by
  rintro _ ⟨v, rfl⟩
  exact mem_weakStableSet_iff.2 ⟨v, mem_strongStableSet_self⟩

/-- The weak stable set is the same for all the points of an orbit. -/
@[simp]
theorem weakStableSet_apply (g : Flow ℝ X) (s : ℝ) (x : X) :
    g.weakStableSet (g s x) = g.weakStableSet x := by
  simp only [weakStableSet_eq_iUnion, ← g.map_add]
  exact (Equiv.addRight s).surjective.iUnion_comp fun v ↦ g.strongStableSet (g v x)

/-- The weak stable set of a point is invariant under the flow. -/
theorem isInvariant_weakStableSet (g : Flow ℝ X) (x : X) : IsInvariant g (g.weakStableSet x) := by
  intro s y hy
  obtain ⟨v, hv⟩ := mem_weakStableSet_iff.1 hy
  exact mem_weakStableSet_iff.2 ⟨s + v, by rwa [g.map_add, apply_mem_strongStableSet_iff]⟩

/-- The point `g s y` lies in the weak stable set of `x` exactly when `y` does. -/
@[simp]
theorem apply_mem_weakStableSet_iff (s : ℝ) : g s y ∈ g.weakStableSet x ↔ y ∈ g.weakStableSet x :=
  (g.isInvariant_weakStableSet x).flow_apply_mem_iff s

/-- Every time map carries the weak stable set of `x` onto itself. -/
@[simp]
theorem image_weakStableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s '' g.weakStableSet x = g.weakStableSet x :=
  (g.isInvariant_iff_image_eq _).1 (g.isInvariant_weakStableSet x) s

/-- The weak stable set of a point of `W^cs(x)` is `W^cs(x)`. -/
theorem weakStableSet_eq_of_mem (h : y ∈ g.weakStableSet x) :
    g.weakStableSet y = g.weakStableSet x := by
  obtain ⟨v, hv⟩ := mem_weakStableSet_iff.1 h
  rw [← g.weakStableSet_apply v x, weakStableSet, weakStableSet, strongStableSet_eq_of_mem hv]

theorem mem_weakStableSet_comm : y ∈ g.weakStableSet x ↔ x ∈ g.weakStableSet y :=
  ⟨fun h ↦ weakStableSet_eq_of_mem h ▸ mem_weakStableSet_self,
    fun h ↦ weakStableSet_eq_of_mem h ▸ mem_weakStableSet_self⟩

/-- Lying in the weak stable set of a point is a transitive relation. -/
theorem mem_weakStableSet_trans (hzy : z ∈ g.weakStableSet y) (hyx : y ∈ g.weakStableSet x) :
    z ∈ g.weakStableSet x :=
  weakStableSet_eq_of_mem hyx ▸ hzy

/-- The relation `y ∈ W^cs(x)` is an equivalence relation. -/
theorem equivalence_mem_weakStableSet (g : Flow ℝ X) :
    Equivalence fun y x ↦ y ∈ g.weakStableSet x where
  refl _ := mem_weakStableSet_self
  symm := mem_weakStableSet_comm.1
  trans := mem_weakStableSet_trans

/-- Two weak stable sets are equal or disjoint. -/
theorem weakStableSet_eq_or_disjoint (g : Flow ℝ X) (x y : X) :
    g.weakStableSet x = g.weakStableSet y ∨ Disjoint (g.weakStableSet x) (g.weakStableSet y) :=
  or_iff_not_imp_right.2 fun h ↦ by
    obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
    exact (weakStableSet_eq_of_mem hzx).symm.trans (weakStableSet_eq_of_mem hzy)

/-! ### The stable set of an invariant set -/

/-- The strong stable set of a point of an invariant set `Λ` lies in the stable set of `Λ`. -/
theorem strongStableSet_subset_stableSetOfSet (hΛ : IsInvariant g Λ) (hx : x ∈ Λ) :
    g.strongStableSet x ⊆ g.stableSetOfSet Λ := fun _ hy ↦
  squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ Metric.infDist_le_dist_of_mem (hΛ t hx)) hy

/-- The weak stable set of a point of an invariant set `Λ` lies in the stable set of `Λ`. -/
theorem weakStableSet_subset_stableSetOfSet (hΛ : IsInvariant g Λ) (hx : x ∈ Λ) :
    g.weakStableSet x ⊆ g.stableSetOfSet Λ := by
  rw [weakStableSet_eq_iUnion]
  exact iUnion_subset fun v ↦ strongStableSet_subset_stableSetOfSet hΛ (hΛ v hx)

/-- The stable set of any set is invariant under the flow. -/
theorem isInvariant_stableSetOfSet (g : Flow ℝ X) (Λ : Set X) :
    IsInvariant g (g.stableSetOfSet Λ) := by
  intro s y hy
  rw [mem_stableSetOfSet_iff] at hy ⊢
  simpa only [Function.comp_def, ← g.map_add, id] using
    hy.comp (tendsto_atTop_add_const_right atTop s tendsto_id)

/-- The point `g s y` lies in the stable set of `Λ` exactly when `y` does. -/
@[simp]
theorem apply_mem_stableSetOfSet_iff (s : ℝ) :
    g s y ∈ g.stableSetOfSet Λ ↔ y ∈ g.stableSetOfSet Λ :=
  (g.isInvariant_stableSetOfSet Λ).flow_apply_mem_iff s

/-! ### Rest points -/

/-- The stable set of a singleton `{x}` consists of the points whose orbit converges to `x`. -/
@[simp]
theorem stableSetOfSet_singleton (g : Flow ℝ X) (x : X) :
    g.stableSetOfSet {x} = g.stableSet x := by
  ext y
  simp only [mem_stableSetOfSet_iff, Metric.infDist_singleton, mem_stableSet]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- At a rest point `x`, the strong stable set consists of the points whose orbit converges to
`x`. -/
theorem strongStableSet_eq_stableSet (hx : ∀ t, g t x = x) :
    g.strongStableSet x = g.stableSet x := by
  ext y
  simp only [mem_strongStableSet_iff, hx, mem_stableSet]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- At a rest point `x`, the weak stable set consists of the points whose orbit converges to `x`. -/
theorem weakStableSet_eq_stableSet (hx : ∀ t, g t x = x) : g.weakStableSet x = g.stableSet x := by
  simp only [weakStableSet_eq_iUnion, hx, iUnion_const, strongStableSet_eq_stableSet hx]

/-! ### Reversing time -/

@[simp]
theorem strongStableSet_reverse (g : Flow ℝ X) (x : X) :
    g.reverse.strongStableSet x = g.strongUnstableSet x := by
  rw [strongUnstableSet]

@[simp]
theorem strongUnstableSet_reverse (g : Flow ℝ X) (x : X) :
    g.reverse.strongUnstableSet x = g.strongStableSet x := by
  rw [strongUnstableSet, reverse_reverse]

@[simp]
theorem weakStableSet_reverse (g : Flow ℝ X) (x : X) :
    g.reverse.weakStableSet x = g.weakUnstableSet x := by
  rw [weakUnstableSet]

@[simp]
theorem weakUnstableSet_reverse (g : Flow ℝ X) (x : X) :
    g.reverse.weakUnstableSet x = g.weakStableSet x := by
  rw [weakUnstableSet, reverse_reverse]

@[simp]
theorem stableSetOfSet_reverse (g : Flow ℝ X) (Λ : Set X) :
    g.reverse.stableSetOfSet Λ = g.unstableSetOfSet Λ := by
  rw [unstableSetOfSet]

@[simp]
theorem unstableSetOfSet_reverse (g : Flow ℝ X) (Λ : Set X) :
    g.reverse.unstableSetOfSet Λ = g.stableSetOfSet Λ := by
  rw [unstableSetOfSet, reverse_reverse]

/-! ### Unstable sets -/

@[simp]
theorem mem_strongUnstableSet_self : x ∈ g.strongUnstableSet x :=
  mem_strongStableSet_self

theorem mem_strongUnstableSet_comm : y ∈ g.strongUnstableSet x ↔ x ∈ g.strongUnstableSet y :=
  mem_strongStableSet_comm

/-- Lying in the strong unstable set of a point is a transitive relation. -/
theorem mem_strongUnstableSet_trans (hzy : z ∈ g.strongUnstableSet y)
    (hyx : y ∈ g.strongUnstableSet x) : z ∈ g.strongUnstableSet x :=
  mem_strongStableSet_trans hzy hyx

/-- The relation `y ∈ W^u(x)` is an equivalence relation. -/
theorem equivalence_mem_strongUnstableSet (g : Flow ℝ X) :
    Equivalence fun y x ↦ y ∈ g.strongUnstableSet x :=
  g.reverse.equivalence_mem_strongStableSet

/-- The strong unstable set of a point of `W^u(x)` is `W^u(x)`. -/
theorem strongUnstableSet_eq_of_mem (h : y ∈ g.strongUnstableSet x) :
    g.strongUnstableSet y = g.strongUnstableSet x :=
  strongStableSet_eq_of_mem h

/-- Two strong unstable sets are equal or disjoint. -/
theorem strongUnstableSet_eq_or_disjoint (g : Flow ℝ X) (x y : X) :
    g.strongUnstableSet x = g.strongUnstableSet y ∨
      Disjoint (g.strongUnstableSet x) (g.strongUnstableSet y) :=
  g.reverse.strongStableSet_eq_or_disjoint x y

/-- The point `g s y` lies in the strong unstable set of `g s x` exactly when `y` lies in that of
`x`, for every real time `s`. -/
@[simp]
theorem apply_mem_strongUnstableSet_iff (s : ℝ) :
    g s y ∈ g.strongUnstableSet (g s x) ↔ y ∈ g.strongUnstableSet x := by
  simpa only [reverse_apply, neg_neg, strongStableSet_reverse] using
    apply_mem_strongStableSet_iff (g := g.reverse) (x := x) (y := y) (-s)

/-- The preimage of the strong unstable set of `g s x` under the time-`s` map is that of `x`. -/
@[simp]
theorem preimage_strongUnstableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s ⁻¹' g.strongUnstableSet (g s x) = g.strongUnstableSet x :=
  Set.ext fun _ ↦ apply_mem_strongUnstableSet_iff s

/-- The time-`s` map carries the strong unstable set of `x` onto that of `g s x`, for every real
time `s`. -/
theorem image_strongUnstableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s '' g.strongUnstableSet x = g.strongUnstableSet (g s x) := by
  rw [← g.preimage_strongUnstableSet s x,
    image_preimage_eq _ fun y ↦ ⟨g (-s) y, g.map_apply_map_neg s y⟩]

theorem mem_weakUnstableSet_iff :
    y ∈ g.weakUnstableSet x ↔ ∃ v : ℝ, y ∈ g.strongUnstableSet (g v x) := by
  simp only [weakUnstableSet, mem_weakStableSet_iff, strongStableSet_reverse, reverse_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨-v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨-v, by rwa [neg_neg]⟩⟩

/-- The weak unstable set of `x` is the union of the strong unstable sets of the points of the orbit
of `x`. -/
theorem weakUnstableSet_eq_iUnion (g : Flow ℝ X) (x : X) :
    g.weakUnstableSet x = ⋃ v : ℝ, g.strongUnstableSet (g v x) := by
  ext y
  rw [mem_weakUnstableSet_iff, mem_iUnion]

theorem strongUnstableSet_subset_weakUnstableSet (g : Flow ℝ X) (x : X) :
    g.strongUnstableSet x ⊆ g.weakUnstableSet x :=
  g.reverse.strongStableSet_subset_weakStableSet x

@[simp]
theorem mem_weakUnstableSet_self : x ∈ g.weakUnstableSet x :=
  mem_weakStableSet_self

theorem mem_weakUnstableSet_comm : y ∈ g.weakUnstableSet x ↔ x ∈ g.weakUnstableSet y :=
  mem_weakStableSet_comm

/-- Lying in the weak unstable set of a point is a transitive relation. -/
theorem mem_weakUnstableSet_trans (hzy : z ∈ g.weakUnstableSet y) (hyx : y ∈ g.weakUnstableSet x) :
    z ∈ g.weakUnstableSet x :=
  mem_weakStableSet_trans hzy hyx

/-- The relation `y ∈ W^cu(x)` is an equivalence relation. -/
theorem equivalence_mem_weakUnstableSet (g : Flow ℝ X) :
    Equivalence fun y x ↦ y ∈ g.weakUnstableSet x :=
  g.reverse.equivalence_mem_weakStableSet

/-- The weak unstable set of a point of `W^cu(x)` is `W^cu(x)`. -/
theorem weakUnstableSet_eq_of_mem (h : y ∈ g.weakUnstableSet x) :
    g.weakUnstableSet y = g.weakUnstableSet x :=
  weakStableSet_eq_of_mem h

/-- Two weak unstable sets are equal or disjoint. -/
theorem weakUnstableSet_eq_or_disjoint (g : Flow ℝ X) (x y : X) :
    g.weakUnstableSet x = g.weakUnstableSet y ∨
      Disjoint (g.weakUnstableSet x) (g.weakUnstableSet y) :=
  g.reverse.weakStableSet_eq_or_disjoint x y

/-- The weak unstable set is the same for all the points of an orbit. -/
@[simp]
theorem weakUnstableSet_apply (g : Flow ℝ X) (s : ℝ) (x : X) :
    g.weakUnstableSet (g s x) = g.weakUnstableSet x := by
  simpa only [reverse_apply, neg_neg, weakStableSet_reverse] using
    g.reverse.weakStableSet_apply (-s) x

/-- The weak unstable set of a point is invariant under the flow. -/
theorem isInvariant_weakUnstableSet (g : Flow ℝ X) (x : X) :
    IsInvariant g (g.weakUnstableSet x) := by
  simpa only [reverse_reverse, weakStableSet_reverse] using
    (g.reverse.isInvariant_weakStableSet x).flow_reverse

/-- The point `g s y` lies in the weak unstable set of `x` exactly when `y` does. -/
@[simp]
theorem apply_mem_weakUnstableSet_iff (s : ℝ) :
    g s y ∈ g.weakUnstableSet x ↔ y ∈ g.weakUnstableSet x :=
  (g.isInvariant_weakUnstableSet x).flow_apply_mem_iff s

/-- Every time map carries the weak unstable set of `x` onto itself. -/
@[simp]
theorem image_weakUnstableSet (g : Flow ℝ X) (s : ℝ) (x : X) :
    g s '' g.weakUnstableSet x = g.weakUnstableSet x :=
  (g.isInvariant_iff_image_eq _).1 (g.isInvariant_weakUnstableSet x) s

/-- The strong unstable set of a point of an invariant set `Λ` lies in the unstable set of `Λ`. -/
theorem strongUnstableSet_subset_unstableSetOfSet (hΛ : IsInvariant g Λ) (hx : x ∈ Λ) :
    g.strongUnstableSet x ⊆ g.unstableSetOfSet Λ :=
  strongStableSet_subset_stableSetOfSet hΛ.flow_reverse hx

/-- The weak unstable set of a point of an invariant set `Λ` lies in the unstable set of `Λ`. -/
theorem weakUnstableSet_subset_unstableSetOfSet (hΛ : IsInvariant g Λ) (hx : x ∈ Λ) :
    g.weakUnstableSet x ⊆ g.unstableSetOfSet Λ :=
  weakStableSet_subset_stableSetOfSet hΛ.flow_reverse hx

/-- The unstable set of any set is invariant under the flow. -/
theorem isInvariant_unstableSetOfSet (g : Flow ℝ X) (Λ : Set X) :
    IsInvariant g (g.unstableSetOfSet Λ) := by
  simpa only [reverse_reverse, stableSetOfSet_reverse] using
    (g.reverse.isInvariant_stableSetOfSet Λ).flow_reverse

/-- The point `g s y` lies in the unstable set of `Λ` exactly when `y` does. -/
@[simp]
theorem apply_mem_unstableSetOfSet_iff (s : ℝ) :
    g s y ∈ g.unstableSetOfSet Λ ↔ y ∈ g.unstableSetOfSet Λ :=
  (g.isInvariant_unstableSetOfSet Λ).flow_apply_mem_iff s

/-- The unstable set of a singleton `{x}` consists of the points whose backward orbit converges to
`x`. -/
@[simp]
theorem unstableSetOfSet_singleton (g : Flow ℝ X) (x : X) :
    g.unstableSetOfSet {x} = g.unstableSet x := by
  rw [unstableSetOfSet, stableSetOfSet_singleton, stableSet_reverse]

/-- At a rest point `x`, the strong unstable set consists of the points whose backward orbit
converges to `x`. -/
theorem strongUnstableSet_eq_unstableSet (hx : ∀ t, g t x = x) :
    g.strongUnstableSet x = g.unstableSet x := by
  rw [strongUnstableSet, strongStableSet_eq_stableSet fun t ↦ hx (-t), stableSet_reverse]

/-- At a rest point `x`, the weak unstable set consists of the points whose backward orbit converges
to `x`. -/
theorem weakUnstableSet_eq_unstableSet (hx : ∀ t, g t x = x) :
    g.weakUnstableSet x = g.unstableSet x := by
  rw [weakUnstableSet, weakStableSet_eq_stableSet fun t ↦ hx (-t), stableSet_reverse]

/-! ### Time changes -/

/-- The strong stable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem strongStableSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (x : X) :
    (g.timeChange a).strongStableSet x = g.strongStableSet x := by
  ext y
  simp only [mem_strongStableSet_iff, timeChange_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop ha)⟩
  simpa [Function.comp_def, mul_div_cancel₀ _ ha.ne'] using h.comp (tendsto_id.atTop_div_const ha)

/-- A time change by `a > 0` multiplies the exponential rates by `a`. -/
theorem strongStableSetRateLT_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (c : ℝ) (x : X) :
    (g.timeChange a).strongStableSetRateLT (a * c) x = g.strongStableSetRateLT c x := by
  ext y
  simp only [mem_strongStableSetRateLT_iff_eventually, timeChange_apply]
  constructor
  · rintro ⟨b, hb, C, h⟩
    refine ⟨b / a, (div_lt_iff₀' ha).2 hb, C, ?_⟩
    filter_upwards [(tendsto_id.atTop_div_const ha).eventually h] with t ht
    rwa [id, mul_div_cancel₀ t ha.ne', ← mul_div_assoc, ← div_mul_eq_mul_div] at ht
  · rintro ⟨b, hb, C, h⟩
    refine ⟨a * b, mul_lt_mul_of_pos_left hb ha, C, ?_⟩
    filter_upwards [(tendsto_id.const_mul_atTop ha).eventually h] with t ht
    rwa [id, mul_left_comm, ← mul_assoc] at ht

/-- The weak stable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem weakStableSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (x : X) :
    (g.timeChange a).weakStableSet x = g.weakStableSet x := by
  simp only [weakStableSet_eq_iUnion, strongStableSet_timeChange g ha, timeChange_apply]
  exact (mul_left_surjective₀ ha.ne').iUnion_comp fun v ↦ g.strongStableSet (g v x)

/-- The stable set of `Λ` for a time change by `a > 0` is that for the flow. -/
@[simp]
theorem stableSetOfSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (Λ : Set X) :
    (g.timeChange a).stableSetOfSet Λ = g.stableSetOfSet Λ := by
  ext y
  simp only [mem_stableSetOfSet_iff, timeChange_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop ha)⟩
  simpa [Function.comp_def, mul_div_cancel₀ _ ha.ne'] using h.comp (tendsto_id.atTop_div_const ha)

/-- The strong unstable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem strongUnstableSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (x : X) :
    (g.timeChange a).strongUnstableSet x = g.strongUnstableSet x := by
  rw [strongUnstableSet, reverse_timeChange, strongStableSet_timeChange _ ha,
    strongStableSet_reverse]

/-- The weak unstable sets of a time change by `a > 0` are those of the flow. -/
@[simp]
theorem weakUnstableSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (x : X) :
    (g.timeChange a).weakUnstableSet x = g.weakUnstableSet x := by
  rw [weakUnstableSet, reverse_timeChange, weakStableSet_timeChange _ ha, weakStableSet_reverse]

/-- The unstable set of `Λ` for a time change by `a > 0` is that for the flow. -/
@[simp]
theorem unstableSetOfSet_timeChange (g : Flow ℝ X) {a : ℝ} (ha : 0 < a) (Λ : Set X) :
    (g.timeChange a).unstableSetOfSet Λ = g.unstableSetOfSet Λ := by
  rw [unstableSetOfSet, reverse_timeChange, stableSetOfSet_timeChange _ ha, stableSetOfSet_reverse]

end Flow
