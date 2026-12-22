/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Order.Filter.AtTopBot

/-!
# Boxes and resonance sets of a family of functions

For a family `F(t, ·)` of functions of a complex variable, indexed by a time `t > 0`, the zeros of
`F(t, ·)` near a real point `s` at the scale `1 / t` are its *resonances* near `s`. This file
defines the boxes in which they are counted and the sets of times at which they occur.

* `TauCeti.resonanceBox s C` is the closed square `Q(s, C) = {z | |Re z - s| ≤ C, |Im z| ≤ C}`.
* `TauCeti.resonanceTimes F s C` is the set `T₀(s, C)` of times `t > 0` at which `F(t, ·)` has a
  zero in `Q(s, C(t) / t)`.
* `TauCeti.lowResonanceTimes F s C` is the set `T₁(s, C)` of times `t > 0` at which every zero of
  `F(t, ·)` in `Q(s, C(t) / t)` has imaginary part less than `-1 / t`.

The size `C` is a function of the time; a constant size is `fun _ ↦ C`. For the Hermite–Biehler
functions of a Dirac system these sets are used in
`TauCeti.Analysis.ODE.DiracSystem.Resonance.Basic`.

## Main results

* `TauCeti.resonanceTimes_mono`, `TauCeti.lowResonanceTimes_anti`: `T₀(s, C)` increases and
  `T₁(s, C)` decreases with `C`.
* `TauCeti.Ioi_diff_resonanceTimes_subset_lowResonanceTimes`: a time outside `T₀(s, C)` belongs to
  `T₁(s, C)`; for `C ≤ 1` the converse holds
  (`TauCeti.lowResonanceTimes_eq_Ioi_diff_of_le_one`).
* `TauCeti.bddAbove_resonanceTimes_of_forall_eq_zero`: if for large `t` the zeros of `F(t, ·)` are
  among those of a fixed function which is continuous and nonzero at `s`, then `T₀(s, C)` is
  bounded for every constant `C`.
* `TauCeti.exists_tendsto_atTop_forall_notMem_resonanceTimes`: if `T₀(s, C)` is bounded for every
  constant `C > 0`, for each family of a finite collection, then there is one function
  `C(t) → ∞` such that no large time belongs to any of the sets `T₀(s, C)`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286.
-/

public section

open Set Filter Topology Complex

namespace TauCeti

/-! ### Boxes -/

/-- The box `Q(s, C) = {z | |Re z - s| ≤ C, |Im z| ≤ C}`: the closed square with centre `s ∈ ℝ`
and half-side `C`. -/
def resonanceBox (s C : ℝ) : Set ℂ := {z | |z.re - s| ≤ C ∧ |z.im| ≤ C}

variable {s C D : ℝ} {z : ℂ}

/-- Membership in the box `Q(s, C)`. -/
@[simp]
theorem mem_resonanceBox : z ∈ resonanceBox s C ↔ |z.re - s| ≤ C ∧ |z.im| ≤ C := Iff.rfl

/-- The box as a product of intervals. -/
theorem resonanceBox_eq_reProdIm (s C : ℝ) :
    resonanceBox s C = Icc (s - C) (s + C) ×ℂ Icc (-C) C := by
  ext z
  simp only [mem_resonanceBox, mem_reProdIm, mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Boxes with the same centre increase with their size. -/
theorem resonanceBox_mono (s : ℝ) : Monotone (resonanceBox s) := fun _ _ h _ hz ↦
  ⟨hz.1.trans h, hz.2.trans h⟩

/-- A box of negative size is empty. -/
theorem resonanceBox_eq_empty_of_neg (hC : C < 0) : resonanceBox s C = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ (hz.1.trans_lt hC).not_ge (abs_nonneg _)

/-- A box is compact. -/
theorem isCompact_resonanceBox (s C : ℝ) : IsCompact (resonanceBox s C) := by
  rw [resonanceBox_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

/-- The centre lies in the box. -/
theorem ofReal_mem_resonanceBox (hC : 0 ≤ C) : (s : ℂ) ∈ resonanceBox s C := by
  simp [hC]

/-- A box centred at a real point of `Q(s, C)` lies in the box about `s` whose size is the sum of
the two sizes. -/
theorem resonanceBox_subset_resonanceBox_add {p : ℝ} (hp : |p - s| ≤ C) :
    resonanceBox p D ⊆ resonanceBox s (C + D) := fun z hz ↦ by
  refine ⟨?_, hz.2.trans (le_add_of_nonneg_left ((abs_nonneg _).trans hp))⟩
  calc |z.re - s| = |(z.re - p) + (p - s)| := by ring_nf
    _ ≤ |z.re - p| + |p - s| := abs_add_le _ _
    _ ≤ C + D := by linarith [hz.1]

/-- The points of `Q(s, C)` lie at distance at most `2 C` from `s`. -/
theorem resonanceBox_subset_closedBall (s C : ℝ) :
    resonanceBox s C ⊆ Metric.closedBall (s : ℂ) (2 * C) := fun z hz ↦ by
  rw [Metric.mem_closedBall, dist_eq]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simpa [two_mul] using add_le_add hz.1 hz.2

/-- The boxes `Q(s, C / t)` shrink to `s` as `t → ∞`: they are eventually contained in every
neighbourhood of `s`. -/
theorem eventually_resonanceBox_div_subset {U : Set ℂ} (hU : U ∈ 𝓝 (s : ℂ)) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, resonanceBox s (C / t) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have h : Tendsto (fun t : ℝ ↦ 2 * (C / t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop (tendsto_id (α := ℝ))).const_mul 2
  filter_upwards [h.eventually_le_const hε] with t ht
  exact ((resonanceBox_subset_closedBall s _).trans (Metric.closedBall_subset_closedBall ht)).trans
    hεU

/-! ### Resonance sets -/

/-- The set `T₀(s, C)` of times `t > 0` at which `F(t, ·)` has a zero in the box
`Q(s, C(t) / t)`. -/
def resonanceTimes (F : ℝ → ℂ → ℂ) (s : ℝ) (C : ℝ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ z ∈ resonanceBox s (C t / t), F t z = 0}

/-- The set `T₁(s, C)` of times `t > 0` at which every zero of `F(t, ·)` in the box
`Q(s, C(t) / t)` has imaginary part less than `-1 / t`. -/
def lowResonanceTimes (F : ℝ → ℂ → ℂ) (s : ℝ) (C : ℝ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∀ z ∈ resonanceBox s (C t / t), F t z = 0 → z.im < -1 / t}

variable {F G : ℝ → ℂ → ℂ} {t : ℝ} {c c' : ℝ → ℝ}

/-- Membership in `T₀(s, C)`. -/
@[simp]
theorem mem_resonanceTimes :
    t ∈ resonanceTimes F s c ↔ 0 < t ∧ ∃ z ∈ resonanceBox s (c t / t), F t z = 0 := Iff.rfl

/-- Membership in `T₁(s, C)`. -/
@[simp]
theorem mem_lowResonanceTimes :
    t ∈ lowResonanceTimes F s c ↔
      0 < t ∧ ∀ z ∈ resonanceBox s (c t / t), F t z = 0 → z.im < -1 / t := Iff.rfl

/-- `T₀(s, C)` consists of positive times. -/
theorem resonanceTimes_subset_Ioi (F : ℝ → ℂ → ℂ) (s : ℝ) (c : ℝ → ℝ) :
    resonanceTimes F s c ⊆ Ioi 0 := fun _ h ↦ h.1

/-- `T₁(s, C)` consists of positive times. -/
theorem lowResonanceTimes_subset_Ioi (F : ℝ → ℂ → ℂ) (s : ℝ) (c : ℝ → ℝ) :
    lowResonanceTimes F s c ⊆ Ioi 0 := fun _ h ↦ h.1

/-- `T₀(s, C)` increases with `C`. -/
theorem resonanceTimes_mono (h : ∀ t, 0 < t → c t ≤ c' t) :
    resonanceTimes F s c ⊆ resonanceTimes F s c' := by
  rintro t ⟨ht, z, hz, hF⟩
  exact ⟨ht, z, resonanceBox_mono s (by gcongr; exact h t ht) hz, hF⟩

/-- `T₁(s, C)` decreases as `C` increases. -/
theorem lowResonanceTimes_anti (h : ∀ t, 0 < t → c t ≤ c' t) :
    lowResonanceTimes F s c' ⊆ lowResonanceTimes F s c := by
  rintro t ⟨ht, hF⟩
  exact ⟨ht, fun z hz ↦ hF z (resonanceBox_mono s (by gcongr; exact h t ht) hz)⟩

/-- `(0, ∞) ∖ T₀(s, C) ⊆ T₁(s, C)`: at a time without zeros in the box, the condition on the zeros
is empty. -/
theorem Ioi_diff_resonanceTimes_subset_lowResonanceTimes (F : ℝ → ℂ → ℂ) (s : ℝ) (c : ℝ → ℝ) :
    Ioi 0 \ resonanceTimes F s c ⊆ lowResonanceTimes F s c :=
  fun _ ⟨ht, h⟩ ↦ ⟨ht, fun z hz hF ↦ (h ⟨ht, z, hz, hF⟩).elim⟩

/-- For sizes at most `1` the box does not reach below the height `-1 / t`, so `T₁(s, C)` is the
complement of `T₀(s, C)` in `(0, ∞)`. -/
theorem lowResonanceTimes_eq_Ioi_diff_of_le_one (h : ∀ t, 0 < t → c t ≤ 1) :
    lowResonanceTimes F s c = Ioi 0 \ resonanceTimes F s c := by
  refine Subset.antisymm ?_ (Ioi_diff_resonanceTimes_subset_lowResonanceTimes F s c)
  rintro t ⟨ht, hF⟩
  refine ⟨ht, fun ⟨_, z, hz, hz0⟩ ↦ (hF z hz hz0).not_ge ?_⟩
  rw [neg_div]
  exact (neg_le_neg (div_le_div_of_nonneg_right (h t ht) ht.le)).trans (abs_le.1 hz.2).1

/-- A time `t` belongs to both `T₀(s, C)` and `T₁(s, C)` only if `C(t) > 1`. -/
theorem one_lt_of_mem_resonanceTimes_of_mem_lowResonanceTimes (h₀ : t ∈ resonanceTimes F s c)
    (h₁ : t ∈ lowResonanceTimes F s c) : 1 < c t := by
  obtain ⟨ht, z, hz, hF⟩ := h₀
  have h := (neg_le_of_abs_le hz.2).trans_lt (h₁.2 z hz hF)
  rw [neg_div, neg_lt_neg_iff] at h
  exact (div_lt_div_iff_of_pos_right ht).1 h

/-- `T₀(s, C)` depends only on the zeros of `F(t, ·)` for `t > 0`. -/
theorem resonanceTimes_congr (h : ∀ t, 0 < t → ∀ z, F t z = 0 ↔ G t z = 0) :
    resonanceTimes F s c = resonanceTimes G s c := by
  ext t
  exact and_congr_right fun ht ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ h t ht z

/-- `T₁(s, C)` depends only on the zeros of `F(t, ·)` for `t > 0`. -/
theorem lowResonanceTimes_congr (h : ∀ t, 0 < t → ∀ z, F t z = 0 ↔ G t z = 0) :
    lowResonanceTimes F s c = lowResonanceTimes G s c := by
  ext t
  exact and_congr_right fun ht ↦ forall₂_congr fun z _ ↦ imp_congr_left (h t ht z)

/-- A family without zeros has `T₀(s, C) = ∅`. -/
theorem resonanceTimes_eq_empty (h : ∀ t, 0 < t → ∀ z, F t z ≠ 0) :
    resonanceTimes F s c = ∅ :=
  eq_empty_of_forall_notMem fun t ⟨ht, z, _, hz⟩ ↦ h t ht z hz

/-- A family without zeros has `T₁(s, C) = (0, ∞)`. -/
theorem lowResonanceTimes_eq_Ioi (h : ∀ t, 0 < t → ∀ z, F t z ≠ 0) :
    lowResonanceTimes F s c = Ioi 0 :=
  (lowResonanceTimes_subset_Ioi F s c).antisymm fun t ht ↦ ⟨ht, fun z _ hz ↦ (h t ht z hz).elim⟩

/-- A zero in the box with imaginary part at least `-1 / t` puts `t` in `T₀(s, C)` and outside
`T₁(s, C)`. -/
theorem mem_resonanceTimes_diff_lowResonanceTimes (ht : 0 < t) (hz : z ∈ resonanceBox s (c t / t))
    (hF : F t z = 0) (him : -1 / t ≤ z.im) :
    t ∈ resonanceTimes F s c \ lowResonanceTimes F s c :=
  ⟨⟨ht, z, hz, hF⟩, fun h ↦ (h.2 z hz hF).not_ge him⟩

/-! ### Bounded resonance sets -/

/-- `T₀(s, C)` is bounded above exactly when, for all large `t`, the function `F(t, ·)` has no zero
in `Q(s, C(t) / t)`. -/
theorem bddAbove_resonanceTimes_iff :
    BddAbove (resonanceTimes F s c) ↔
      ∀ᶠ t in atTop, ∀ z ∈ resonanceBox s (c t / t), F t z ≠ 0 := by
  constructor
  · rintro ⟨T, hT⟩
    filter_upwards [eventually_gt_atTop T, eventually_gt_atTop 0] with t htT ht z hz hF
    exact htT.not_ge (hT ⟨ht, z, hz, hF⟩)
  · intro h
    obtain ⟨T, hT⟩ := eventually_atTop.1 h
    exact ⟨T, fun t ⟨_, z, hz, hF⟩ ↦ le_of_not_ge fun htT ↦ hT t htT z hz hF⟩

/-- If, for all large `t`, every zero of `F(t, ·)` is a zero of a fixed function `H` which is
continuous and nonzero at `s`, then `T₀(s, C)` is bounded for every constant `C`: the boxes
`Q(s, C / t)` shrink to `s`. -/
theorem bddAbove_resonanceTimes_of_forall_eq_zero {H : ℂ → ℂ} (hH : ContinuousAt H s)
    (hs : H s ≠ 0) (hF : ∀ᶠ t in atTop, ∀ z, F t z = 0 → H z = 0) (C : ℝ) :
    BddAbove (resonanceTimes F s fun _ ↦ C) := by
  rw [bddAbove_resonanceTimes_iff]
  filter_upwards [hF, eventually_resonanceBox_div_subset (hH.eventually_ne hs) C]
    with t ht hsub z hz h0
  exact hsub hz (ht z h0)

/-- If, for each of finitely many families `F i`, the set `T₀(s, C)` is bounded for every constant
`C > 0`, then there is one function `C(t) → ∞` such that no large time `t` belongs to any of the
sets `T₀(s, C(t))`: no `F i t` has a zero in `Q(s, C(t) / t)`. -/
theorem exists_tendsto_atTop_forall_notMem_resonanceTimes {ι : Type*} [Finite ι]
    {F : ι → ℝ → ℂ → ℂ}
    (h : ∀ i, ∀ C : ℝ, 0 < C → BddAbove (resonanceTimes (F i) s fun _ ↦ C)) :
    ∃ c : ℝ → ℝ, Tendsto c atTop atTop ∧ ∀ᶠ t in atTop, ∀ i, t ∉ resonanceTimes (F i) s c := by
  obtain ⟨κ, hκ, hκF⟩ := exists_tendsto_atTop_of_forall_eventually
    (P := fun k n ↦ ∀ t : ℝ, (n : ℝ) ≤ t → ∀ i, ∀ z ∈ resonanceBox s (k / t), F i t z ≠ 0) <| by
    intro k
    have hk : ∀ᶠ t : ℝ in atTop, ∀ i, ∀ z ∈ resonanceBox s (k / t), F i t z ≠ 0 := by
      refine eventually_all.2 fun i ↦ ?_
      filter_upwards [bddAbove_resonanceTimes_iff.1 (h i (k + 1) (by positivity)),
        eventually_gt_atTop 0] with t ht ht0 z hz
      exact ht z (resonanceBox_mono s (by gcongr; linarith) hz)
    obtain ⟨T, hT⟩ := eventually_atTop.1 hk
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn t hnt
    exact hT t (hn.trans hnt)
  refine ⟨fun t ↦ κ ⌊t⌋₊, tendsto_natCast_atTop_atTop.comp (hκ.comp tendsto_nat_floor_atTop), ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hκF, eventually_ge_atTop 0]
    with t ht ht0 i ⟨_, z, hz, hF⟩
  exact ht t (Nat.floor_le ht0) i z hz hF

end TauCeti
