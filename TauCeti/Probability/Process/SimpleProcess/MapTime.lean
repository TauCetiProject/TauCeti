/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic

/-!
# Moving the endpoints of a simple process

Let `V` be a simple process and `φ : ι → ι` a monotone map of the time index. Moving the endpoints
of the intervals of `V` along `φ` gives the simple process `V.mapTime φ hφ`, in which the interval
`(s, t]` of `V` contributes the height `V.value (s, t)` to the interval `(φ s, φ t]`. The heights of
intervals with the same image are added, and may cancel. The height `V.value (s, t)` is
`𝓕 s`-measurable, so the interval `(s, t]` is only kept if `s ≤ φ s`. Nothing is lost if `φ` moves
every time to the right, except possibly those after which it is constant:
`∀ s t, φ s < φ t → s ≤ φ s`.
This allows the maps which first stop the time at some `T`, and then move it to the right in
`[⊥, T]`: they satisfy the condition by `Monotone.le_apply_of_apply_lt_apply`.

The intervals of `V` may overlap, so the size of the process `V` is not visible on its heights.
The main result is that, under the condition above, moving the endpoints does not increase it: at
each time, the process of `V.mapTime φ hφ` is either the process of `V` at some time, or zero.

## Main definitions

* `TauCeti.SimpleProcess.mapTime V φ hφ`: the simple process `V` with its endpoints moved along
  the monotone map `φ`.

## Main statements

The following hold if `s ≤ φ s` whenever `φ s < φ t` for some `t`.

* `TauCeti.SimpleProcess.exists_mapTime_apply_eq_or_eq_zero`: at each time, `V.mapTime φ hφ` is
  equal to `V` at some time, or is zero.
* `TauCeti.SimpleProcess.norm_mapTime_apply_le`: a bound on the process `V` is a bound on
  `V.mapTime φ hφ`.
* `TauCeti.SimpleProcess.integral_mapTime_apply`: the elementary integral of `V.mapTime φ hφ`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace SimpleProcess

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- The heights of `V.mapTime φ hφ`, as sums over the intervals `(s, t]` of `V` with `s ≤ φ s`. -/
private theorem mapDomain_filter_value_apply (V : SimpleProcess E 𝓕) (φ : ι → ι) (q : ι × ι) :
    (V.value.filter fun p ↦ p.1 ≤ φ p.1).mapDomain (Prod.map φ φ) q =
      ∑ p ∈ V.value.support with p.1 ≤ φ p.1, if Prod.map φ φ p = q then V.value p else 0 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_filter_index, Finsupp.support_filter]
  simp only [Finsupp.single_apply, eq_comm]

/-- **Moving the endpoints of a simple process** along a monotone map `φ` of the time index: the
height of `V` on `(s, t]` contributes to the height on `(φ s, φ t]`. Since it is only known at time
`s`, it is discarded unless `s ≤ φ s`. The contributions of intervals with the same image are added.
The value at `⊥` is unchanged. -/
def mapTime (V : SimpleProcess E 𝓕) (φ : ι → ι) (hφ : Monotone φ) : SimpleProcess E 𝓕 where
  valueBot := V.valueBot
  value := (V.value.filter fun p ↦ p.1 ≤ φ p.1).mapDomain (Prod.map φ φ)
  le_of_mem_support_value q hq := by
    classical
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    rw [Finsupp.support_filter, Finset.mem_filter] at hp
    exact hφ (V.le_of_mem_support_value p hp.1)
  stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot
  stronglyMeasurable_value' q _ := by
    rw [mapDomain_filter_value_apply]
    refine Finset.stronglyMeasurable_sum _ fun p hp ↦ ?_
    split_ifs with h
    · subst h
      exact (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2)
    · exact stronglyMeasurable_const
  bounded_valueBot := V.bounded_valueBot
  bounded_value := by
    obtain ⟨C, hC⟩ := V.exists_norm_value_le
    refine ⟨∑ p ∈ V.value.support with p.1 ≤ φ p.1, C, fun q _ ω ↦ ?_⟩
    rw [mapDomain_filter_value_apply, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun p _ ↦ ?_
    split_ifs
    · exact hC p ω
    · simpa using (norm_nonneg _).trans (hC p ω)

variable {φ : ι → ι}

@[simp] theorem valueBot_mapTime (V : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (V.mapTime φ hφ).valueBot = V.valueBot := (rfl)

@[simp] theorem value_mapTime (V : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (V.mapTime φ hφ).value =
      (V.value.filter fun p ↦ p.1 ≤ φ p.1).mapDomain (Prod.map φ φ) := (rfl)

/-- The intervals of `V.mapTime φ hφ` are images of intervals of `V`. -/
theorem exists_of_mem_support_value_mapTime {V : SimpleProcess E 𝓕} {hφ : Monotone φ} {q : ι × ι}
    (hq : q ∈ (V.mapTime φ hφ).value.support) : ∃ p ∈ V.value.support, (φ p.1, φ p.2) = q := by
  classical
  rw [value_mapTime] at hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact ⟨p, hp.1, rfl⟩

/-- If `s ≤ φ s` whenever `φ s < φ t`, a sum over the intervals of `V.mapTime φ hφ` is a sum over
the intervals of `V`, for a summand which is additive in the height and vanishes on empty
intervals. -/
theorem sum_value_mapTime {M : Type*} [AddCommMonoid M] (V : SimpleProcess E 𝓕) (hφ : Monotone φ)
    (hφ_le : ∀ ⦃s t⦄, φ s < φ t → s ≤ φ s) {g : ι × ι → (Ω → E) → M} (h_zero : ∀ p, g p 0 = 0)
    (h_add : ∀ p v w, g p (v + w) = g p v + g p w) (h_self : ∀ s v, g (s, s) v = 0) :
    (V.mapTime φ hφ).value.sum g = ∑ p ∈ V.value.support, g (φ p.1, φ p.2) (V.value p) := by
  classical
  rw [value_mapTime, Finsupp.sum_mapDomain_index h_zero h_add, Finsupp.sum_filter_index,
    Finsupp.support_filter, Finset.sum_filter_of_ne]
  · rfl
  intro p hp hne
  refine hφ_le (t := p.2) ((hφ (V.le_of_mem_support_value p hp)).lt_of_ne fun h ↦ hne ?_)
  rw [Prod.map_apply', ← h]
  exact h_self _ _

/-! ### Linearity -/

@[simp]
theorem mapTime_zero (hφ : Monotone φ) : (0 : SimpleProcess E 𝓕).mapTime φ hφ = 0 := by
  ext1
  · simp
  · rw [value_mapTime, value_zero, Finsupp.filter_zero, Finsupp.mapDomain_zero]

@[simp]
theorem mapTime_add (V W : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (V + W).mapTime φ hφ = V.mapTime φ hφ + W.mapTime φ hφ := by
  ext1 <;> simp [Finsupp.filter_add, Finsupp.mapDomain_add]

@[simp]
theorem mapTime_smul (c : ℝ) (V : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (c • V).mapTime φ hφ = c • V.mapTime φ hφ := by
  ext1 <;> simp [Finsupp.filter_smul, Finsupp.mapDomain_smul]

@[simp]
theorem mapTime_neg (V : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (-V).mapTime φ hφ = -V.mapTime φ hφ := by
  rw [eq_neg_iff_add_eq_zero, ← mapTime_add, neg_add_cancel, mapTime_zero]

@[simp]
theorem mapTime_sub (V W : SimpleProcess E 𝓕) (hφ : Monotone φ) :
    (V - W).mapTime φ hφ = V.mapTime φ hφ - W.mapTime φ hφ := by
  rw [sub_eq_add_neg, mapTime_add, mapTime_neg, sub_eq_add_neg]

/-- Moving the endpoints along the identity does nothing. -/
@[simp]
theorem mapTime_id (V : SimpleProcess E 𝓕) : V.mapTime id monotone_id = V := by
  ext1
  · simp
  · rw [value_mapTime, Prod.map_id, Finsupp.mapDomain_id, Finsupp.filter_eq_self_iff]
    exact fun p _ ↦ le_rfl

/-! ### The process and the integral -/

/-- The process of `V.mapTime φ hφ`, away from `⊥`, if `s ≤ φ s` whenever `φ s < φ t`. -/
theorem mapTime_apply_of_ne_bot (V : SimpleProcess E 𝓕) (hφ : Monotone φ)
    (hφ_le : ∀ ⦃s t⦄, φ s < φ t → s ≤ φ s) {u : ι} (hu : u ≠ ⊥) (ω : Ω) :
    V.mapTime φ hφ u ω = ∑ p ∈ V.value.support,
      (Set.Ioc (φ p.1) (φ p.2)).indicator (fun _ ↦ V.value p ω) u := by
  rw [apply_of_ne_bot _ hu]
  exact V.sum_value_mapTime hφ hφ_le
    (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) u) (by simp)
    (fun p v w ↦ congrFun (Set.indicator_add _ _ _) _) (by simp)

/-- **Moving the endpoints does not create new values** if `s ≤ φ s` whenever `φ s < φ t`: at each
time `u`, the process of `V.mapTime φ hφ` is equal to the process of `V` at some time `t`, the same
for all `ω`, or it is zero. -/
theorem exists_mapTime_apply_eq_or_eq_zero (V : SimpleProcess E 𝓕) (hφ : Monotone φ)
    (hφ_le : ∀ ⦃s t⦄, φ s < φ t → s ≤ φ s) (u : ι) :
    (∃ t, V.mapTime φ hφ u = V t) ∨ V.mapTime φ hφ u = 0 := by
  classical
  rcases eq_or_ne u ⊥ with rfl | hu
  · exact .inl ⟨⊥, by ext ω; simp⟩
  -- the endpoints of `V` which are moved to `u` or after
  set S : Finset ι :=
    (V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd).filter fun e ↦ u ≤ φ e
  have hS₁ {p : ι × ι} (hp : p ∈ V.value.support) (h : u ≤ φ p.1) : p.1 ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), h⟩
  have hS₂ {p : ι × ι} (hp : p ∈ V.value.support) (h : u ≤ φ p.2) : p.2 ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), h⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine .inr (funext fun ω ↦ ?_)
    rw [V.mapTime_apply_of_ne_bot hφ hφ_le hu, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    simpa [hS] using hS₂ hp h.2
  set t : ι := S.min' hS
  have ht : u ≤ φ t := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hmem {p : ι × ι} (hp : p ∈ V.value.support) :
      u ∈ Set.Ioc (φ p.1) (φ p.2) ↔ t ∈ Set.Ioc p.1 p.2 := by
    refine and_congr ?_ ⟨fun h ↦ S.min'_le _ (hS₂ hp h), fun h ↦ ht.trans (hφ h)⟩
    rw [← not_le, ← not_le, not_iff_not]
    exact ⟨fun h ↦ S.min'_le _ (hS₁ hp h), fun h ↦ ht.trans (hφ h)⟩
  rcases eq_or_ne t ⊥ with ht_bot | ht_bot
  · refine .inr (funext fun ω ↦ ?_)
    rw [V.mapTime_apply_of_ne_bot hφ hφ_le hu, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    exact not_lt_bot (ht_bot ▸ ((hmem hp).1 h).1)
  · refine .inl ⟨t, funext fun ω ↦ ?_⟩
    rw [V.mapTime_apply_of_ne_bot hφ hφ_le hu, V.apply_of_ne_bot ht_bot]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Set.indicator_apply, hmem hp]

/-- If `s ≤ φ s` whenever `φ s < φ t`, moving the endpoints of a simple process along `φ` does not
increase the supremum of its norm. -/
theorem norm_mapTime_apply_le (V : SimpleProcess E 𝓕) (hφ : Monotone φ)
    (hφ_le : ∀ ⦃s t⦄, φ s < φ t → s ≤ φ s) {ω : Ω} {C : ℝ} (hV : ∀ t, ‖V t ω‖ ≤ C) (u : ι) :
    ‖V.mapTime φ hφ u ω‖ ≤ C := by
  obtain ⟨t, ht⟩ | h := V.exists_mapTime_apply_eq_or_eq_zero hφ hφ_le u
  · exact ht ▸ hV t
  · simpa [h] using (norm_nonneg _).trans (hV ⊥)

/-- If `s ≤ φ s` whenever `φ s < φ t`, the elementary integral of `V.mapTime φ hφ` pairs the heights
of `V` on the intervals `(s, t]` with the increments of the integrator over the moved intervals
`(φ s, φ t]`. -/
theorem integral_mapTime_apply {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕) (hφ : Monotone φ)
    (hφ_le : ∀ ⦃s t⦄, φ s < φ t → s ≤ φ s) (X : ι → Ω → F) (u : ι) (ω : Ω) :
    (V.mapTime φ hφ ●[B] X) u ω = ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min (φ p.2) u) ω - X (min (φ p.1) u) ω) := by
  rw [integral_apply]
  exact V.sum_value_mapTime hφ hφ_le
    (g := fun p v ↦ B (v ω) (X (min p.2 u) ω - X (min p.1 u) ω)) (by simp) (by simp) (by simp)

end SimpleProcess

end TauCeti
