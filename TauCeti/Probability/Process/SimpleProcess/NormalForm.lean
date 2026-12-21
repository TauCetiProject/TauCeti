/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Data.Finset.Grid
import TauCeti.Data.Finsupp.Single
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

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
`V u` on `(u', u]` for each pair `u' < u` of consecutive points among `⊥` and the endpoints of
`V`. Its intervals are pairwise disjoint and its heights are values of the process of `V`.

## Main definitions

* `TauCeti.SimpleProcess.endpoints V`: the finite set of endpoints of the intervals of `V`.
* `TauCeti.SimpleProcess.normalForm V`: the disjoint normal form of `V`.

## Main statements

* `TauCeti.SimpleProcess.apply_eq_of_mem_Ioc`,
  `TauCeti.SimpleProcess.stronglyMeasurable_apply_of_notMem_Ioo`: between two consecutive
  endpoints, the process is constant and known at the left endpoint.
* `TauCeti.SimpleProcess.integral_apply_sub_integral_apply`,
  `TauCeti.SimpleProcess.integral_apply_eq_sum`: the elementary integral along a grid.
* `TauCeti.SimpleProcess.integral_apply_congr_left`, `TauCeti.SimpleProcess.integral_congr_coe`:
  the elementary integral depends only on the process.
* `TauCeti.SimpleProcess.coe_normalForm`, `TauCeti.SimpleProcess.integral_normalForm`,
  `TauCeti.SimpleProcess.pairwiseDisjoint_normalForm`: the normal form has the same process and the
  same elementary integrals, and pairwise disjoint intervals.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 𝓖 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-! ### The endpoints of the intervals -/

/-- The finite set of the left and right endpoints of the intervals of a simple process. -/
def endpoints (V : SimpleProcess E 𝓕) : Finset ι :=
  V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd

/-- The endpoints of a simple process are those of the intervals of its support. -/
theorem mem_endpoints {V : SimpleProcess E 𝓕} {u : ι} :
    u ∈ V.endpoints ↔ ∃ p ∈ V.value.support, u = p.1 ∨ u = p.2 := by
  simp only [endpoints, Finset.mem_union, Finset.mem_image, ← exists_or, ← and_or_left,
    eq_comm (a := u)]

theorem fst_mem_endpoints {V : SimpleProcess E 𝓕} {p : ι × ι} (hp : p ∈ V.value.support) :
    p.1 ∈ V.endpoints :=
  mem_endpoints.2 ⟨p, hp, .inl rfl⟩

theorem snd_mem_endpoints {V : SimpleProcess E 𝓕} {p : ι × ι} (hp : p ∈ V.value.support) :
    p.2 ∈ V.endpoints :=
  mem_endpoints.2 ⟨p, hp, .inr rfl⟩

/-- The endpoints of the simple process `ofGridSeq τ n a` are points of the grid. -/
theorem endpoints_ofGridSeq_subset {τ : ℕ → ι} {n : ℕ} {a : ℕ → Ω → E}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[𝓕 (τ j)] (a j))
    (hb : ∀ j < n, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    (ofGridSeq τ n a hτ ha hb).endpoints ⊆ (Finset.range (n + 1)).image τ := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := mem_endpoints.1 hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _
    (value_ofGridSeq hτ ha hb ▸ hp))
  have hj : j < n := Finset.mem_range.1 hj
  rcases hu with rfl | rfl
  · exact Finset.mem_image_of_mem τ (Finset.mem_range.2 (by omega))
  · exact Finset.mem_image_of_mem τ (Finset.mem_range.2 (by omega))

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
    (hu : u' < u) (h : ∀ e ∈ V.endpoints, e ∉ Set.Ioo u' u) : StronglyMeasurable[𝓕 u'] (V u) := by
  rw [apply_eq_sum_filter h (Set.right_mem_Ioc.2 hu)]
  exact Finset.stronglyMeasurable_sum _ fun p hp ↦
    (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1)

/-- After the last endpoint, a simple process vanishes. -/
theorem apply_eq_zero_of_forall_lt (V : SimpleProcess E 𝓕) {t : ι} (ht : t ≠ ⊥)
    (h : ∀ e ∈ V.endpoints, e < t) : V t = 0 := by
  ext ω
  rw [apply_of_ne_bot _ ht]
  exact Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
    (fun hpt : t ∈ Set.Ioc p.1 p.2 ↦ (h _ (snd_mem_endpoints hp)).not_ge hpt.2) _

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
    rw [min_eq_right hpu.2, min_eq_left (hpu.1.trans hu.le), min_eq_right (hu.le.trans hpu.2),
      min_eq_left hpu.1, sub_sub_sub_cancel_right]
  · rcases le_or_gt p.1 u' with hp₁ | hp₁
    · -- the interval ends before `u'`
      have hp₂ : p.2 ≤ u' := le_of_not_gt fun hlt ↦ hpu ⟨hp₁, h₂ hlt⟩
      rw [min_eq_left (hp₂.trans hu.le), min_eq_left (hp₁.trans hu.le), min_eq_left hp₂,
        min_eq_left hp₁, sub_self, map_zero]
    · -- the interval starts after `u`
      have hu₁ : u ≤ p.1 := h₁ hp₁
      rw [min_eq_right (hu₁.trans hp12), min_eq_right hu₁, min_eq_right (hp₁.le.trans hp12),
        min_eq_right hp₁.le, sub_self, sub_self, sub_self, map_zero]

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

/-! ### The disjoint normal form -/

/-- `(u', u]` is a cell of `V`: `u' < u` are consecutive among `⊥` and the endpoints of `V`. -/
private def IsCell (V : SimpleProcess E 𝓕) (p : ι × ι) : Prop :=
  p.1 ∈ insert ⊥ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
    ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2

private theorem IsCell.disjoint_of_ne {V : SimpleProcess E 𝓕} {p q : ι × ι} (hp : V.IsCell p)
    (hq : V.IsCell q) (hpq : p ≠ q) : Disjoint (Set.Ioc p.1 p.2) (Set.Ioc q.1 q.2) := by
  -- Two cells with a common point start at the same time, and end at the same time.
  have key {p q : ι × ι} (hp : V.IsCell p) (hq : V.IsCell q) {t : ι} (htp : t ∈ Set.Ioc p.1 p.2)
      (htq : t ∈ Set.Ioc q.1 q.2) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
    constructor
    · rcases Finset.mem_insert.1 hp.1 with h | h
      · exact h ▸ bot_le
      · exact le_of_not_gt fun hlt ↦ hq.2.2.2 _ h ⟨hlt, htp.1.trans_le htq.2⟩
    · exact le_of_not_gt fun hlt ↦ hp.2.2.2 _ hq.2.1 ⟨htp.1.trans_le htq.2, hlt⟩
  refine Set.disjoint_left.2 fun t htp htq ↦ hpq ?_
  have h₁ := key hp hq htp htq
  have h₂ := key hq hp htq htp
  exact Prod.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

private theorem exists_isCell {V : SimpleProcess E 𝓕} {t u : ι} (ht : t ≠ ⊥)
    (hu : u ∈ V.endpoints) (htu : t ≤ u) : ∃ p, V.IsCell p ∧ t ∈ Set.Ioc p.1 p.2 := by
  -- The cell runs from the last point before `t` to the first endpoint at or after `t`.
  have hl : ((insert ⊥ V.endpoints).filter (· < t)).Nonempty :=
    ⟨⊥, by simpa using bot_lt_iff_ne_bot.2 ht⟩
  have hr : (V.endpoints.filter (t ≤ ·)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, htu⟩⟩
  obtain ⟨hl₁, hl₂⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hl)
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hr)
  refine ⟨(_, _), ⟨hl₁, hr₁, hl₂.trans_le hr₂, fun e he hlt ↦ ?_⟩, hl₂, hr₂⟩
  rcases lt_or_ge e t with het | het
  · exact hlt.1.not_ge
      (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem he, het⟩))
  · exact hlt.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨he, het⟩))

open scoped Classical in
/-- The **disjoint normal form** of a simple process `V`: the value of `V` at `⊥`, and the height
`V u` on `(u', u]` for each pair `u' < u` of consecutive points among `⊥` and the endpoints of the
intervals of `V`. It has the same process as `V` (`coe_normalForm`) and pairwise disjoint
intervals (`pairwiseDisjoint_normalForm`). -/
def normalForm (V : SimpleProcess E 𝓕) : SimpleProcess E 𝓕 where
  valueBot := V.valueBot
  value := Finsupp.onFinset (insert ⊥ V.endpoints ×ˢ V.endpoints)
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
    · exact V.stronglyMeasurable_apply_of_notMem_Ioo hp.2.2.1 hp.2.2.2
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

/-- The heights of the normal form: `V u` on `(u', u]` when `u' < u` are consecutive points among
`⊥` and the endpoints of `V`, and `0` on every other interval. -/
theorem value_normalForm_apply (V : SimpleProcess E 𝓕) (p : ι × ι)
    [Decidable (p.1 ∈ insert ⊥ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
      ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2)] :
    V.normalForm.value p =
      if p.1 ∈ insert ⊥ V.endpoints ∧ p.2 ∈ V.endpoints ∧ p.1 < p.2 ∧
        ∀ e ∈ V.endpoints, e ∉ Set.Ioo p.1 p.2 then V p.2 else 0 := by
  classical
  rw [normalForm, Finsupp.onFinset_apply]
  exact if_congr Iff.rfl rfl rfl

private theorem isCell_of_mem_support {V : SimpleProcess E 𝓕} {p : ι × ι}
    (hp : p ∈ V.normalForm.value.support) : V.IsCell p := by
  classical
  rw [Finsupp.mem_support_iff, value_normalForm_apply] at hp
  exact by_contra fun h ↦ hp (ite_eq_right h)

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

/-- The endpoints of the normal form are among `⊥` and the endpoints of the simple process. -/
theorem endpoints_normalForm_subset (V : SimpleProcess E 𝓕) :
    V.normalForm.endpoints ⊆ insert ⊥ V.endpoints := by
  intro u hu
  obtain ⟨p, hp, rfl | rfl⟩ := mem_endpoints.1 hu
  · exact (isCell_of_mem_support hp).1
  · exact Finset.mem_insert_of_mem (isCell_of_mem_support hp).2.1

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
  rw [apply_of_ne_bot _ ht]
  by_cases h : ∃ u ∈ V.endpoints, t ≤ u
  · -- `t` lies in exactly one cell `(p.1, p.2]`, and `V` is constant there
    obtain ⟨u, hu, htu⟩ := h
    obtain ⟨p, hp, htp⟩ := exists_isCell ht hu htu
    have hval : V.normalForm.value p = V p.2 := by
      classical
      rw [value_normalForm_apply]
      exact ite_eq_left hp
    rw [Finset.sum_eq_single p, Set.indicator_of_mem htp, hval,
      V.apply_eq_of_mem_Ioc hp.2.2.2 htp]
    · exact fun q hq hqp ↦ Set.indicator_of_notMem (fun htq ↦ Set.disjoint_left.1
        ((isCell_of_mem_support hq).disjoint_of_ne hp hqp) htq htp) _
    · intro hp'
      simp [Finsupp.notMem_support_iff.1 hp']
  · -- `t` is after the last endpoint
    push Not at h
    rw [V.apply_eq_zero_of_forall_lt ht h, Pi.zero_apply]
    exact Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
      (fun htp : t ∈ Set.Ioc p.1 p.2 ↦ (h _ (isCell_of_mem_support hp).2.1).not_ge htp.2) _

/-- A simple process and its normal form have the same elementary integrals. -/
@[simp]
theorem integral_normalForm (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    (V.normalForm ●[B] X) = (V ●[B] X) :=
  integral_congr_coe V.coe_normalForm X

end TauCeti.SimpleProcess
