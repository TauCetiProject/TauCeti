/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Order.LeftRightLim

/-!
# The disjoint normal form of a simple process

A simple process `V : SimpleProcess E 𝓕` is a presentation, whose intervals may overlap. Between
two consecutive endpoints of its intervals its process is constant, and this file reads the
elementary integral off that process.

If no endpoint of `V` lies in the open interval `(u', u)`, then `V` is constant on `(u', u]`, its
value there is known at time `u'`, and the elementary integral has increment
`(V ●[B] X) u - (V ●[B] X) u' = B (V u) (X u - X u')`. Along a grid `⊥ = τ 0 ≤ ⋯ ≤ τ n = t` with
no endpoint of `V` strictly between two consecutive points, this gives
`(V ●[B] X) t = ∑_{k < n} B (V (τ (k + 1))) (X (τ (k + 1)) - X (τ k))`:
a discrete martingale transform with the predictable heights `V (τ (k + 1))`. Hence the elementary
integral depends only on the process of `V`, and not on its presentation.

The *disjoint normal form* `V.normalForm` is the presentation of the same process with height
`V u` on `(u', u]` for each pair `u' < u` of consecutive endpoints of `V`. Its intervals are
pairwise disjoint and its heights are values of the process of `V`.

## Main definitions

* `TauCeti.SimpleProcess.endpoints V`: the finite set of endpoints of the intervals of `V`.
* `TauCeti.SimpleProcess.normalForm V`: the disjoint normal form of `V`.

## Main statements

* `TauCeti.SimpleProcess.apply_eq_of_mem_Ioc`,
  `TauCeti.SimpleProcess.stronglyMeasurable_apply_of_notMem_Ioo`: between two consecutive
  endpoints, the process is constant and known at the left endpoint.
* `TauCeti.SimpleProcess.integral_apply_sub_integral_apply`,
  `TauCeti.SimpleProcess.integral_apply_eq_sum`: the elementary integral along a grid.
* `TauCeti.SimpleProcess.exists_monotone_integral_apply_eq_sum`: the elementary integral at a given
  time as a sum of predictable heights paired with increments along a monotone sequence of times.
* `TauCeti.SimpleProcess.tendsto_coe_Iio_atTop_integral`: if the path of `X` has the left value `l`
  at `s`, that is the limit `l` along `atTop` on `Iio s`, the left value of `V ●[B] X` at `s` is
  `(V ●[B] X) s - B (V s) (X s - l)`. This has content at the times isolated on the left.
* `TauCeti.SimpleProcess.integral_apply_congr_left`, `TauCeti.SimpleProcess.integral_congr_coe`:
  the elementary integral depends only on the process.
* `TauCeti.SimpleProcess.integral_piecewise_apply`: the elementary integral of the pasting of two
  simple processes along an event.
* `TauCeti.SimpleProcess.coe_normalForm`, `TauCeti.SimpleProcess.integral_normalForm`,
  `TauCeti.SimpleProcess.pairwiseDisjoint_normalForm`: the normal form has the same process and the
  same elementary integrals, and pairwise disjoint intervals.
* `TauCeti.SimpleProcess.exists_coe_eq_comp`: the image of a simple process by a continuous function
  `g` with `g 0 = 0` which is bounded on bounded sets, for instance `‖V‖ ^ 2`, is a simple process.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.SimpleProcess

/-! ### The endpoints of the intervals -/

section Endpoints

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

open scoped Classical in
/-- The finite set of the left and right endpoints of the intervals of a simple process. -/
def endpoints (V : SimpleProcess E 𝓕) : Finset ι :=
  V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd

/-- The endpoints of a simple process are those of the intervals of its support. -/
@[simp, grind =]
theorem mem_endpoints {V : SimpleProcess E 𝓕} {u : ι} :
    u ∈ V.endpoints ↔ ∃ p ∈ V.value.support, u = p.1 ∨ u = p.2 := by
  simp only [endpoints, Finset.mem_union, Finset.mem_image, ← exists_or, ← and_or_left,
    eq_comm (a := u)]

theorem endpoints_def [DecidableEq ι] (V : SimpleProcess E 𝓕) :
    V.endpoints = V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd := by
  rw [endpoints]
  congr!

@[grind →]
theorem fst_mem_endpoints {V : SimpleProcess E 𝓕} {p : ι × ι} (hp : p ∈ V.value.support) :
    p.1 ∈ V.endpoints :=
  mem_endpoints.2 ⟨p, hp, .inl rfl⟩

@[grind →]
theorem snd_mem_endpoints {V : SimpleProcess E 𝓕} {p : ι × ι} (hp : p ∈ V.value.support) :
    p.2 ∈ V.endpoints :=
  mem_endpoints.2 ⟨p, hp, .inr rfl⟩

@[simp]
theorem endpoints_zero : (0 : SimpleProcess E 𝓕).endpoints = ∅ := by
  simp [endpoints]

/-- A simple process has no endpoint exactly when it has no interval. -/
@[simp]
theorem endpoints_eq_empty {V : SimpleProcess E 𝓕} : V.endpoints = ∅ ↔ V.value = 0 := by
  simp [endpoints, Finset.union_eq_empty]

@[simp]
theorem endpoints_neg (V : SimpleProcess E 𝓕) : (-V).endpoints = V.endpoints := by
  simp [endpoints]

theorem endpoints_add_subset [DecidableEq ι] (V W : SimpleProcess E 𝓕) :
    (V + W).endpoints ⊆ V.endpoints ∪ W.endpoints := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := mem_endpoints.1 hu
  rw [value_add] at hp
  exact Finset.mem_union.2 ((Finset.mem_union.1 (Finsupp.support_add hp)).imp
    (fun hp ↦ mem_endpoints.2 ⟨p, hp, hu⟩) fun hp ↦ mem_endpoints.2 ⟨p, hp, hu⟩)

theorem endpoints_sub_subset [DecidableEq ι] (V W : SimpleProcess E 𝓕) :
    (V - W).endpoints ⊆ V.endpoints ∪ W.endpoints := by
  rw [sub_eq_add_neg, ← endpoints_neg W]
  exact endpoints_add_subset V (-W)

theorem endpoints_smul_subset (c : ℝ) (V : SimpleProcess E 𝓕) :
    (c • V).endpoints ⊆ V.endpoints := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := mem_endpoints.1 hu
  exact mem_endpoints.2 ⟨p, Finsupp.support_smul hp, hu⟩

/-- Multiplying a simple process by a nonzero scalar does not change its endpoints. -/
theorem endpoints_smul {c : ℝ} (hc : c ≠ 0) (V : SimpleProcess E 𝓕) :
    (c • V).endpoints = V.endpoints := by
  simp [endpoints, Finsupp.support_smul_eq hc]

/-- After the last endpoint, a simple process vanishes. -/
theorem apply_eq_zero_of_forall_lt (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥)
    (h : ∀ e ∈ V.endpoints, e < t) : V t = 0 :=
  V.apply_eq_zero_of_forall_snd_lt ht fun _ hp ↦ h _ (snd_mem_endpoints hp)

/-- Up to the first endpoint, a simple process vanishes, except possibly at `⊥`. -/
theorem apply_eq_zero_of_forall_ge (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥)
    (h : ∀ e ∈ V.endpoints, t ≤ e) : V t = 0 := by
  ext ω
  rw [apply_of_ne_bot _ ht]
  exact Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
    (fun hpt : t ∈ Set.Ioc p.1 p.2 ↦ (h _ (fst_mem_endpoints hp)).not_gt hpt.1) _

end Endpoints

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 𝓖 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-! ### Between two consecutive endpoints -/

/-- If no endpoint of `V` lies in `(u', u)`, an interval of `V` contains a given point of
`(u', u]` exactly when it contains `(u', u]`. -/
private theorem mem_Ioc_iff_of_forall_notMem_Ioo {V : SimpleProcess E 𝓕} {u' u t : ι}
    (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) (ht : t ∈ Set.Ioc u' u) {p : ι × ι}
    (hp : p ∈ V.value.support) : t ∈ Set.Ioc p.1 p.2 ↔ p.1 ≤ u' ∧ u ≤ p.2 := by
  have h₁ := h _ (fst_mem_endpoints hp)
  have h₂ := h _ (snd_mem_endpoints hp)
  simp only [Set.mem_Ioo, not_and, not_lt] at h₁ h₂
  constructor
  · rintro ⟨hpt, htp⟩
    exact ⟨le_of_not_gt fun hlt ↦ (h₁ hlt).not_gt (hpt.trans_le ht.2), h₂ (ht.1.trans_le htp)⟩
  · exact fun hp ↦ ⟨hp.1.trans_lt ht.1, ht.2.trans hp.2⟩

/-- On `(u', u]`, a simple process with no endpoint in `(u', u)` is the sum of the heights of its
intervals that contain `(u', u]`. -/
private theorem apply_eq_sum_filter {V : SimpleProcess E 𝓕} {u' u t : ι}
    (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) (ht : t ∈ Set.Ioc u' u) :
    V t = ∑ p ∈ V.value.support with p.1 ≤ u' ∧ u ≤ p.2, V.value p := by
  ext ω
  rw [apply_of_ne_bot _ (bot_le.trans_lt ht.1).ne', Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Set.indicator_apply]
  exact if_congr (mem_Ioc_iff_of_forall_notMem_Ioo h ht hp) rfl rfl

/-- If no endpoint of `V` lies in the open interval `(u', u)`, then the process of `V` is constant
on `(u', u]`. -/
theorem apply_eq_of_mem_Ioc (V : SimpleProcess E 𝓕) {u' u t : ι}
    (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) (ht : t ∈ Set.Ioc u' u) : V t = V u := by
  rw [apply_eq_sum_filter h ht, apply_eq_sum_filter h (Set.right_mem_Ioc.2 (ht.1.trans_le ht.2))]

/-- If no endpoint of `V` lies in the open interval `(u', u)`, then the value of `V` at `u` is
known at time `u'`. -/
theorem stronglyMeasurable_apply_of_notMem_Ioo (V : SimpleProcess E 𝓕) {u' u : ι}
    (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) : StronglyMeasurable[𝓕 u'] (V u) := by
  rcases le_or_gt u u' with hu | hu
  · -- the intervals that contain `u` start before `u ≤ u'`
    rcases eq_or_ne u ⊥ with rfl | hu₀
    · rw [funext V.apply_bot]
      exact V.stronglyMeasurable_valueBot.mono (𝓕.mono bot_le)
    rw [funext (V.apply_of_ne_bot hu₀)]
    refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_
    by_cases hp : u ∈ Set.Ioc p.1 p.2
    · simpa only [Set.indicator_of_mem hp] using
        (V.stronglyMeasurable_value p).mono (𝓕.mono (hp.1.le.trans hu))
    · simpa only [Set.indicator_of_notMem hp] using stronglyMeasurable_const
  rw [apply_eq_sum_filter h (Set.right_mem_Ioc.2 hu)]
  exact Finset.stronglyMeasurable_sum _ fun p hp ↦
    (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1)

/-! ### The elementary integral along a grid -/

/-- If no endpoint of `V` lies in the open interval `(u', u)`, the increment of the elementary
integral over `(u', u]` is `B (V u) (X u - X u')`. -/
theorem integral_apply_sub_integral_apply (V : SimpleProcess E 𝓕) (X : ι → Ω → F) {u' u : ι}
    (hu : u' ≤ u) (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) (ω : Ω) :
    (V ●[B] X) u ω - (V ●[B] X) u' ω = B (V u ω) (X u ω - X u' ω) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [apply_eq_sum_filter h (Set.right_mem_Ioc.2 hu), Finset.sum_apply, map_sum,
    sum_apply, Finset.sum_filter, integral_apply, integral_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h₁ := h _ (fst_mem_endpoints hp)
  have h₂ := h _ (snd_mem_endpoints hp)
  have hp12 := V.le_of_mem_support_value p hp
  simp only [Set.mem_Ioo, not_and, not_lt] at h₁ h₂
  rw [← map_sub]
  split_ifs with hpu
  · -- the interval contains `(u', u]`
    simp only [min_eq_right hpu.2, min_eq_left (hpu.1.trans hu.le),
      min_eq_right (hu.le.trans hpu.2), min_eq_left hpu.1, sub_sub_sub_cancel_right]
  · rcases le_or_gt p.1 u' with hp₁ | hp₁
    · -- the interval ends before `u'`
      have hp₂ : p.2 ≤ u' := le_of_not_gt fun hlt ↦ hpu ⟨hp₁, h₂ hlt⟩
      simp only [min_eq_left (hp₂.trans hu.le), min_eq_left (hp₁.trans hu.le), min_eq_left hp₂,
        min_eq_left hp₁, sub_self, map_zero]
    · -- the interval starts after `u`
      have hu₁ : u ≤ p.1 := h₁ hp₁
      simp only [min_eq_right (hu₁.trans hp12), min_eq_right hu₁, min_eq_right (hp₁.le.trans hp12),
        min_eq_right hp₁.le, sub_self, map_zero]

/-- Along a nondecreasing grid with no endpoint of `V` strictly between two consecutive points,
the increment of the elementary integral is the discrete transform
`∑_{k < n} B (V (τ (k + 1))) (X (τ (k + 1)) - X (τ k))`. -/
theorem integral_apply_sub_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) {τ : ℕ → ι} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (h : ∀ k < n, ∀ e ∈ V.endpoints, e ∉ Set.Ioo (τ k) (τ (k + 1))) (ω : Ω) :
    (V ●[B] X) (τ n) ω - (V ●[B] X) (τ 0) ω =
      ∑ k ∈ Finset.range n, B (V (τ (k + 1)) ω) (X (τ (k + 1)) ω - X (τ k) ω) := by
  rw [← Finset.sum_range_sub (fun k ↦ (V ●[B] X) (τ k) ω)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact V.integral_apply_sub_integral_apply X (hτ hk.le hk k.le_succ) (h k hk) ω

/-- Along a nondecreasing grid starting at `⊥`, with no endpoint of `V` strictly between two
consecutive points, the elementary integral is the discrete transform
`∑_{k < n} B (V (τ (k + 1))) (X (τ (k + 1)) - X (τ k))`. -/
theorem integral_apply_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) {τ : ℕ → ι} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (hτ0 : τ 0 = ⊥)
    (h : ∀ k < n, ∀ e ∈ V.endpoints, e ∉ Set.Ioo (τ k) (τ (k + 1))) (ω : Ω) :
    (V ●[B] X) (τ n) ω =
      ∑ k ∈ Finset.range n, B (V (τ (k + 1)) ω) (X (τ (k + 1)) ω - X (τ k) ω) := by
  rw [← V.integral_apply_sub_eq_sum X hτ h, hτ0, integral_bot, Pi.zero_apply, sub_zero]

/-- **The elementary integral along a sampling sequence.** For a simple process `V` and a time `t`
there is a monotone sequence of times `τ` which increases strictly from `⊥` to `t` up to some index
`n`, such that for every `k < n` the time `τ (k + 1)` lies in `(⊥, t]`, the value `V (τ (k + 1))` is
known at time `τ k` and, for every process `X`,
`(V ●[B] X) t = ∑ k ∈ range n, B (V (τ (k + 1))) (X (τ (k + 1)) - X (τ k))`. This presents the
elementary integral at time `t` as a discrete transform along the filtration sampled at `τ`. -/
theorem exists_monotone_integral_apply_eq_sum (V : SimpleProcess E 𝓕) (t : ι) :
    ∃ (τ : ℕ → ι) (n : ℕ), Monotone τ ∧ StrictMonoOn τ (Set.Iic n) ∧ τ 0 = ⊥ ∧ τ n = t ∧
      (∀ k < n, τ (k + 1) ∈ Set.Ioc ⊥ t) ∧
      (∀ k < n, StronglyMeasurable[𝓕 (τ k)] (V (τ (k + 1)))) ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (ω : Ω),
        (V ●[B] X) t ω =
          ∑ k ∈ Finset.range n, B (V (τ (k + 1)) ω) (X (τ (k + 1)) ω - X (τ k) ω) := by
  obtain ⟨n, τ, hτ, hτ0, hτn, havoid⟩ :=
    V.endpoints.exists_strictMonoOn_Iic_forall_notMem_Ioo (bot_le (a := t))
  -- freeze the grid after `n`
  have hmin (k : ℕ) (hk : k ≤ n) : τ (min k n) = τ k := by rw [min_eq_left hk]
  have hmem (k : ℕ) (hk : k < n) : τ (min (k + 1) n) ∈ Set.Ioc ⊥ t := by
    rw [hmin (k + 1) hk, ← hτ0, ← hτn]
    exact ⟨hτ (Set.mem_Iic.2 n.zero_le) (Set.mem_Iic.2 hk) k.succ_pos,
      hτ.monotoneOn (Set.mem_Iic.2 hk) Set.self_mem_Iic hk⟩
  refine ⟨fun k ↦ τ (min k n), n, hτ.monotoneOn.comp_inf_right,
    hτ.congr fun k hk ↦ (hmin k hk).symm, by simp [hτ0], by simp [hτn], hmem, fun k hk ↦ ?_,
    fun B X ω ↦ ?_⟩
  · have h := V.stronglyMeasurable_apply_of_notMem_Ioo (havoid k hk)
    rwa [← hmin k hk.le, ← hmin (k + 1) hk] at h
  · rw [← hτn, V.integral_apply_eq_sum X hτ.monotoneOn hτ0 havoid]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    simp only [hmin k hk.le, hmin (k + 1) hk]

/-! ### Left values of the elementary integral -/

/-- **Left values of the elementary integral.** If the path of `X` at `ω` has the left value `l` at
`s`, its limit along `atTop` on `Iio s`, then the path of `V ●[B] X` has the left value
`(V ●[B] X) s ω - B (V s ω) (X s ω - l)`. This is `TauCeti.SimpleProcess.tendsto_nhdsLT_integral`
when `s` is not isolated on the left; when `s` has a predecessor, the left values are the values
there, so on `ℕ` this is the formula for the increments. -/
theorem tendsto_coe_Iio_atTop_integral [TopologicalSpace ι] [OrderTopology ι]
    (V : SimpleProcess E 𝓕) {X : ι → Ω → F} {s : ι} {ω : Ω} {l : F}
    (hX : Tendsto (fun x : Set.Iio s ↦ X x ω) atTop (𝓝 l)) :
    Tendsto (fun x : Set.Iio s ↦ (V ●[B] X) x ω) atTop
      (𝓝 ((V ●[B] X) s ω - B (V s ω) (X s ω - l))) := by
  by_cases hs : Order.IsSuccPrelimit s
  · exact (tendsto_comp_coe_Iio_atTop hs).2
      (V.tendsto_nhdsLT_integral ((tendsto_comp_coe_Iio_atTop hs).1 hX))
  obtain ⟨u, hu⟩ := Order.not_isSuccPrelimit_iff.1 hs
  have : Nonempty (Set.Iio s) := ⟨⟨u, hu.lt⟩⟩
  obtain rfl : l = X u ω := tendsto_nhds_unique hX (hu.tendsto_coe_Iio_atTop (X · ω))
  -- no endpoint of `V` lies in `Ioo u s`, which is empty
  rw [← V.integral_apply_sub_integral_apply X hu.le (fun _ _ he ↦ hu.2 he.1 he.2), sub_sub_cancel]
  exact hu.tendsto_coe_Iio_atTop ((V ●[B] X) · ω)

/-! ### The elementary integral depends only on the process -/

/-- `(V ●[B] X) t ω` depends only on the path of the process of `V` at `ω` on `(⊥, t]`. The two
simple processes may have different presentations, and may be adapted to different filtrations. -/
theorem integral_apply_congr_left {V : SimpleProcess E 𝓕} {W : SimpleProcess E 𝓖} {t : ι} {ω : Ω}
    (h : ∀ s ∈ Set.Ioc ⊥ t, V s ω = W s ω) (X : ι → Ω → F) :
    (V ●[B] X) t ω = (W ●[B] X) t ω := by
  -- Compare the two integrals along a common grid.
  obtain ⟨n, τ, hτ, hτ0, rfl, havoid⟩ :=
    (V.endpoints ∪ W.endpoints).exists_strictMonoOn_Iic_forall_notMem_Ioo (bot_le (a := t))
  rw [V.integral_apply_eq_sum X hτ.monotoneOn hτ0
      fun k hk e he ↦ havoid k hk e (Finset.mem_union_left _ he),
    W.integral_apply_eq_sum X hτ.monotoneOn hτ0
      fun k hk e he ↦ havoid k hk e (Finset.mem_union_right _ he)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k < n := Finset.mem_range.1 hk
  rw [h _ ⟨hτ0 ▸ hτ n.zero_le hk k.succ_pos, hτ.monotoneOn hk Set.self_mem_Iic hk⟩]

/-- **The elementary integral depends only on the process**: two simple processes, possibly
adapted to different filtrations, that define the same process have the same elementary integrals.
-/
theorem integral_congr_coe {V : SimpleProcess E 𝓕} {W : SimpleProcess E 𝓖} (h : ⇑V = ⇑W)
    (X : ι → Ω → F) : (V ●[B] X) = (W ●[B] X) := by
  ext t ω
  exact integral_apply_congr_left (fun s _ ↦ by rw [h]) X

/-- The elementary integral of the pasting of `V` and `W` along an event is that of `V` on the event
and that of `W` outside of it. -/
@[simp]
theorem integral_piecewise_apply {s : ι} {S : Set Ω} [∀ ω, Decidable (ω ∈ S)]
    (hS : MeasurableSet[𝓕 s] S) {V W : SimpleProcess E 𝓕}
    (hV : ∀ p ∈ V.value.support, s ≤ p.1) (hW : ∀ p ∈ W.value.support, s ≤ p.1)
    (X : ι → Ω → F) (t : ι) :
    (piecewise hS V W hV hW ●[B] X) t = S.piecewise ((V ●[B] X) t) ((W ●[B] X) t) := by
  ext ω
  by_cases hω : ω ∈ S
  · simpa [hω] using integral_apply_congr_left
      (fun u hu ↦ by simp [piecewise_apply_of_ne_bot hS hV hW hu.1.ne', hω]) X
  · simpa [hω] using integral_apply_congr_left
      (fun u hu ↦ by simp [piecewise_apply_of_ne_bot hS hV hW hu.1.ne', hω]) X

/-! ### The disjoint normal form -/

/-- `(u', u]` is a cell of `V`: `u' < u` are consecutive endpoints of `V`. -/
private def IsCell (V : SimpleProcess E 𝓕) (p : ι × ι) : Prop :=
  p.1 ∈ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧ ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2

private theorem IsCell.disjoint_of_ne {V : SimpleProcess E 𝓕} {p q : ι × ι} (hp : V.IsCell p)
    (hq : V.IsCell q) (hpq : p ≠ q) : Disjoint (Set.Ioc p.1 p.2) (Set.Ioc q.1 q.2) := by
  -- Two cells with a common point start at the same time, and end at the same time.
  have key {p q : ι × ι} (hp : V.IsCell p) (hq : V.IsCell q) {t : ι} (htp : t ∈ Set.Ioc p.1 p.2)
      (htq : t ∈ Set.Ioc q.1 q.2) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
    constructor
    · exact le_of_not_gt fun hlt ↦ hq.2.2.2 _ hp.1 ⟨hlt, htp.1.trans_le htq.2⟩
    · exact le_of_not_gt fun hlt ↦ hp.2.2.2 _ hq.2.1 ⟨htp.1.trans_le htq.2, hlt⟩
  refine Set.disjoint_left.2 fun t htp htq ↦ hpq ?_
  have h₁ := key hp hq htp htq
  have h₂ := key hq hp htq htp
  exact Prod.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

private theorem exists_isCell {V : SimpleProcess E 𝓕} {s t u : ι} (hs : s ∈ V.endpoints)
    (hst : s < t) (hu : u ∈ V.endpoints) (htu : t ≤ u) :
    ∃ p, V.IsCell p ∧ t ∈ Set.Ioc p.1 p.2 := by
  -- The cell runs from the last endpoint before `t` to the first endpoint at or after `t`.
  obtain ⟨l, hl, hlt, hlmax⟩ := Finset.exists_next_left ⟨s, hs, hst⟩
  obtain ⟨r, hr, hlr, hrmin⟩ := Finset.exists_next_right ⟨u, hu, hlt.trans_le htu⟩
  exact ⟨(l, r), ⟨hl, hr, hlr, fun e he h ↦ (hrmin e he h.1).not_gt h.2⟩, hlt,
    le_of_not_gt fun h ↦ (hlmax r hr h).not_gt hlr⟩

open scoped Classical in
/-- The **disjoint normal form** of a simple process `V`: the value of `V` at `⊥`, and the height
`V u` on `(u', u]` for each pair `u' < u` of consecutive endpoints of the intervals of `V`. It has
the same process as `V` (`coe_normalForm`) and pairwise disjoint intervals
(`pairwiseDisjoint_normalForm`). -/
def normalForm (V : SimpleProcess E 𝓕) : SimpleProcess E 𝓕 where
  valueBot := V.valueBot
  value := Finsupp.onFinset (V.endpoints ×ˢ V.endpoints)
    (fun p ↦ if V.IsCell p then V p.2 else 0) fun p hp ↦ by
      have hp : V.IsCell p := by_contra fun h ↦ hp (ite_eq_right h)
      exact Finset.mem_product.2 ⟨hp.1, hp.2.1⟩
  le_of_mem_support_value p hp := by
    rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hp
    have hp : V.IsCell p := by_contra fun h ↦ hp (ite_eq_right h)
    exact hp.2.2.1.le
  stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot
  stronglyMeasurable_value' p _ := by
    rw [Finsupp.onFinset_apply]
    split_ifs with hp
    · exact V.stronglyMeasurable_apply_of_notMem_Ioo hp.2.2.2
    · exact stronglyMeasurable_zero
  bounded_valueBot := V.bounded_valueBot
  bounded_value := by
    obtain ⟨C, hC⟩ := V.exists_norm_coe_le
    refine ⟨max 0 C, fun p _ ω ↦ ?_⟩
    rw [Finsupp.onFinset_apply]
    split_ifs
    · exact (hC p.2 ω).trans (le_max_right _ _)
    · simp

@[simp] theorem valueBot_normalForm (V : SimpleProcess E 𝓕) :
    V.normalForm.valueBot = V.valueBot := (rfl)

/-- The heights of the normal form: `V u` on `(u', u]` when `u' < u` are consecutive endpoints of
`V`, and `0` on every other interval. -/
theorem value_normalForm_apply (V : SimpleProcess E 𝓕) (p : ι × ι)
    [Decidable (p.1 ∈ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
      ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2)] :
    V.normalForm.value p =
      if p.1 ∈ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
        ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2 then V p.2 else 0 := by
  classical
  rw [normalForm, Finsupp.onFinset_apply]
  exact if_congr Iff.rfl rfl rfl

/-- The intervals of the normal form are the `(u', u]`, for `u' < u` consecutive endpoints of `V`,
on which the process of `V` is not zero. -/
@[grind =]
theorem mem_support_value_normalForm {V : SimpleProcess E 𝓕} {p : ι × ι} :
    p ∈ V.normalForm.value.support ↔ p.1 ∈ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
      (∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2) ∧ V p.2 ≠ 0 := by
  classical
  rw [Finsupp.mem_support_iff, value_normalForm_apply, ite_ne_right_iff]
  simp only [and_assoc]

private theorem isCell_of_mem_support {V : SimpleProcess E 𝓕} {p : ι × ι}
    (hp : p ∈ V.normalForm.value.support) : V.IsCell p :=
  have h := mem_support_value_normalForm.1 hp
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The height of the normal form on each of its intervals `(u', u]` is the value of the process
at `u`. -/
theorem value_normalForm_of_mem_support {V : SimpleProcess E 𝓕} {p : ι × ι}
    (hp : p ∈ V.normalForm.value.support) : V.normalForm.value p = V p.2 := by
  classical
  rw [value_normalForm_apply]
  exact ite_eq_left (isCell_of_mem_support hp)

/-- The intervals of the normal form are nonempty. -/
theorem lt_of_mem_support_normalForm {V : SimpleProcess E 𝓕} {p : ι × ι}
    (hp : p ∈ V.normalForm.value.support) : p.1 < p.2 :=
  (isCell_of_mem_support hp).2.2.1

/-- The endpoints of the normal form are among the endpoints of the simple process. -/
theorem endpoints_normalForm_subset (V : SimpleProcess E 𝓕) :
    V.normalForm.endpoints ⊆ V.endpoints := by
  intro u hu
  obtain ⟨p, hp, rfl | rfl⟩ := mem_endpoints.1 hu
  · exact (isCell_of_mem_support hp).1
  · exact (isCell_of_mem_support hp).2.1

/-- The intervals of the normal form are pairwise disjoint. -/
theorem pairwiseDisjoint_normalForm (V : SimpleProcess E 𝓕) :
    (V.normalForm.value.support : Set (ι × ι)).PairwiseDisjoint fun p ↦ Set.Ioc p.1 p.2 :=
  fun _ hp _ hq hpq ↦ (isCell_of_mem_support hp).disjoint_of_ne (isCell_of_mem_support hq) hpq

/-- A simple process and its normal form define the same process. -/
@[simp]
theorem coe_normalForm (V : SimpleProcess E 𝓕) : ⇑V.normalForm = ⇑V := by
  ext t ω
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  by_cases h : (∃ s ∈ V.endpoints, s < t) ∧ ∃ u ∈ V.endpoints, t ≤ u
  · -- `t` lies in exactly one cell `(p.1, p.2]`, and `V` is constant there
    obtain ⟨⟨s, hs, hst⟩, u, hu, htu⟩ := h
    obtain ⟨p, hp, htp⟩ := exists_isCell hs hst hu htu
    have hval : V.normalForm.value p = V p.2 := by
      classical
      rw [value_normalForm_apply]
      exact ite_eq_left hp
    rw [apply_of_ne_bot _ ht, Finset.sum_eq_single p, Set.indicator_of_mem htp, hval,
      V.apply_eq_of_mem_Ioc hp.2.2.2 htp]
    · exact fun q hq hqp ↦ Set.indicator_of_notMem (fun htq ↦ Set.disjoint_left.1
        ((isCell_of_mem_support hq).disjoint_of_ne hp hqp) htq htp) _
    · intro hp'
      simp [Finsupp.notMem_support_iff.1 hp']
  · -- `t` is not between two endpoints, and both processes vanish at `t`
    rcases not_and_or.1 h with h | h <;> push Not at h
    · rw [V.apply_eq_zero_of_forall_ge ht h, V.normalForm.apply_eq_zero_of_forall_ge ht
        fun e he ↦ h e (V.endpoints_normalForm_subset he)]
    · rw [V.apply_eq_zero_of_forall_lt ht h, V.normalForm.apply_eq_zero_of_forall_lt ht
        fun e he ↦ h e (V.endpoints_normalForm_subset he)]

/-- A simple process and its normal form have the same elementary integrals. -/
@[simp]
theorem integral_normalForm (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V.normalForm ●[B] X) = (V ●[B] X) :=
  integral_congr_coe V.coe_normalForm X

@[simp]
theorem normalForm_zero : (0 : SimpleProcess E 𝓕).normalForm = 0 := by
  classical
  ext1
  · simp
  · ext1 p
    simp [value_normalForm_apply]

@[simp]
theorem normalForm_neg (V : SimpleProcess E 𝓕) : (-V).normalForm = -V.normalForm := by
  classical
  ext1
  · simp
  · ext1 p
    rw [value_neg, neg_apply, value_normalForm_apply, value_normalForm_apply]
    simp only [endpoints_neg, coe_neg, Pi.neg_apply]
    split_ifs <;> simp

@[simp]
theorem normalForm_smul (c : ℝ) (V : SimpleProcess E 𝓕) :
    (c • V).normalForm = c • V.normalForm := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  ext1
  · simp
  · ext1 p
    rw [value_smul, smul_apply, value_normalForm_apply, value_normalForm_apply]
    simp only [endpoints_smul hc, coe_smul, Pi.smul_apply]
    split_ifs <;> simp

/-- Taking the normal form is idempotent. -/
@[simp]
theorem normalForm_normalForm (V : SimpleProcess E 𝓕) :
    V.normalForm.normalForm = V.normalForm := by
  have key (p : ι × ι) :
      p ∈ V.normalForm.normalForm.value.support ↔ p ∈ V.normalForm.value.support := by
    have hsub := V.endpoints_normalForm_subset
    constructor <;> intro h
    · obtain ⟨h₁, h₂, hlt, havoid, hne⟩ := mem_support_value_normalForm.1 h
      rw [coe_normalForm] at hne
      -- The cell of `V` that ends at `p.2` is in the support, so it starts at or before `p.1`.
      obtain ⟨q, hq, hpq⟩ := exists_isCell (hsub h₁) hlt (hsub h₂) le_rfl
      have hq₂ : q.2 = p.2 :=
        (le_of_not_gt fun hlt' ↦ hq.2.2.2 _ (hsub h₂) ⟨hpq.1, hlt'⟩).antisymm hpq.2
      have hqs : q ∈ V.normalForm.value.support := mem_support_value_normalForm.2
        ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hq₂ ▸ hne⟩
      have hq₁ : q.1 ≤ p.1 :=
        le_of_not_gt fun hlt' ↦ havoid _ (fst_mem_endpoints hqs) ⟨hlt', hpq.1⟩
      exact mem_support_value_normalForm.2 ⟨hsub h₁, hsub h₂, hlt,
        fun e he hep ↦ hq.2.2.2 e he ⟨hq₁.trans_lt hep.1, hq₂ ▸ hep.2⟩, hne⟩
    · obtain ⟨-, -, hlt, havoid, hne⟩ := mem_support_value_normalForm.1 h
      exact mem_support_value_normalForm.2 ⟨fst_mem_endpoints h, snd_mem_endpoints h, hlt,
        fun e he ↦ havoid e (hsub he), by rwa [coe_normalForm]⟩
  ext1
  · simp
  · ext1 p
    by_cases hp : p ∈ V.normalForm.value.support
    · rw [value_normalForm_of_mem_support ((key p).2 hp), value_normalForm_of_mem_support hp,
        coe_normalForm]
    · rw [Finsupp.notMem_support_iff.1 hp, Finsupp.notMem_support_iff.1 (mt (key p).1 hp)]

/-! ### Composition with a function -/

/-- If `g` is continuous, vanishes at `0` and is bounded on bounded sets, then `g ∘ V` is the
process of a simple process. For a linear map `g`, `TauCeti.SimpleProcess.map` does not need the
normal form. -/
theorem exists_coe_eq_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : SimpleProcess E 𝓕) {g : E → F} (hg : Continuous g) (hg0 : g 0 = 0)
    (hg_bdd : ∀ C : ℝ, ∃ D : ℝ, ∀ x, ‖x‖ ≤ C → ‖g x‖ ≤ D) :
    ∃ W : SimpleProcess F 𝓕, ∀ t ω, W t ω = g (V t ω) := by
  classical
  set N := V.normalForm with hN
  have hcomp : (fun h : Ω → E ↦ g ∘ h) 0 = 0 := funext fun _ ↦ hg0
  let W : SimpleProcess F 𝓕 :=
    { valueBot := g ∘ N.valueBot
      value := N.value.mapRange (fun h ↦ g ∘ h) hcomp
      le_of_mem_support_value := fun p hp ↦
        N.le_of_mem_support_value p (Finsupp.support_mapRange hp)
      stronglyMeasurable_valueBot := hg.comp_stronglyMeasurable N.stronglyMeasurable_valueBot
      stronglyMeasurable_value' := fun p _ ↦
        hg.comp_stronglyMeasurable (N.stronglyMeasurable_value p)
      bounded_valueBot := by
        obtain ⟨C, hC⟩ := N.bounded_valueBot
        exact (hg_bdd C).imp fun D hD ω ↦ hD _ (hC ω)
      bounded_value := by
        obtain ⟨C, hC⟩ := N.exists_norm_value_le
        exact (hg_bdd C).imp fun D hD p _ ω ↦ hD _ (hC p ω) }
  refine ⟨W, fun t ω ↦ ?_⟩
  rw [← V.coe_normalForm, ← hN]
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp [W]
  have hW : W t ω = ∑ p ∈ N.value.support,
      (Set.Ioc p.1 p.2).indicator (fun _ ↦ g (N.value p ω)) t := by
    rw [apply_of_ne_bot _ ht]
    exact Finsupp.sum_mapRange_index (hf := hcomp)
      (h := fun (p : ι × ι) (h : Ω → F) ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ h ω) t)
      fun _ ↦ by simp
  -- the intervals of the normal form are pairwise disjoint
  have hd : Pairwise (Function.onFun Disjoint
      fun p : N.value.support ↦ Set.Ioc (p : ι × ι).1 (p : ι × ι).2) :=
    (Finset.pairwise_subtype_iff_pairwise_finset' Disjoint fun p : ι × ι ↦ Set.Ioc p.1 p.2).2
      V.pairwiseDisjoint_normalForm
  rw [hW, apply_of_ne_bot _ ht, ← Finset.sum_coe_sort N.value.support,
    ← Finset.sum_coe_sort N.value.support]
  exact (Finset.comp_sum_indicator hd (fun p ↦ N.value p ω) hg0 t).symm

end TauCeti.SimpleProcess
