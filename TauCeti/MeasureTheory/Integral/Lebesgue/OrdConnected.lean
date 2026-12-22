/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Lebesgue integrals over intervals of the real line

The Lebesgue integral over an interval `J ⊆ ℝ`, that is, an order-connected set, is the supremum
of the integrals over the closed subintervals of `J`: `J` is the directed union of the countably
many closed intervals whose endpoints lie in `J` and are rational or endpoints of `J`. In
particular, a common bound for the integrals over the closed subintervals bounds the integral over
`J`, for any measure and without any measurability assumption on `J` or on the integrand.

The integrals over two adjacent closed intervals, or over a finite chain of them, add up to the
integral over their union if the common endpoints are not atoms.

## Main statements

* `Set.OrdConnected.setLIntegral_le`: `∫_J h ≤ c` when `∫_{[s, t]} h ≤ c` for all
  `s ≤ t` in `J`.
* `TauCeti.setLIntegral_Icc_add_setLIntegral_Icc`: `∫_{[a, b]} g + ∫_{[b, c]} g = ∫_{[a, c]} g`
  for `a ≤ b ≤ c` in a linear order, if `μ {b} = 0`.
* `TauCeti.sum_range_setLIntegral_Icc`: `∑_{j < n} ∫_{[t j, t (j + 1)]} g = ∫_{[t 0, t n]} g` for
  a monotone sequence `t` of non-atoms.
* `TauCeti.sum_range_setLIntegral_Icc_natCast_mul`: the same for the uniform grid `t j = j k`
  of a measure on `ℝ` vanishing on singletons.
-/

public section

open MeasureTheory Set

open scoped ENNReal

namespace Set.OrdConnected

/-- The integral of `h` over an interval `J ⊆ ℝ` is at most any common bound for its integrals over
the closed subintervals of `J`. -/
theorem setLIntegral_le {μ : Measure ℝ} {h : ℝ → ℝ≥0∞} {J : Set ℝ}
    (hJ : J.OrdConnected) {c : ℝ≥0∞}
    (hc : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∫⁻ x in Icc s t, h x ∂μ ≤ c) :
    ∫⁻ x in J, h x ∂μ ≤ c := by
  -- The points of `J` that are rational or one of the at most two endpoints of `J`.
  set S : Set ℝ := J ∩ (range ((↑) : ℚ → ℝ) ∪
    ({s ∈ J | ∀ x ∈ J, s ≤ x} ∪ {s ∈ J | ∀ x ∈ J, x ≤ s}))
  set U : Set ℝ := ⋃ q ∈ S ×ˢ S, Icc q.1 q.2
  have hS : S.Countable := by
    refine (countable_range _).union (Countable.union ?_ ?_) |>.mono inter_subset_right
    · exact Set.Subsingleton.countable fun s hs s' hs' => le_antisymm (hs.2 s' hs'.1) (hs'.2 s hs.1)
    · exact Set.Subsingleton.countable fun s hs s' hs' => le_antisymm (hs'.2 s hs.1) (hs.2 s' hs'.1)
  -- An endpoint of `J` is the interval `[s, s]`; every other point of `J` lies between two
  -- rational points of `J`.
  have hJU : J ⊆ U := by
    intro s hs
    by_cases h₁ : ∀ x ∈ J, s ≤ x
    · exact mem_biUnion (x := (s, s)) ⟨⟨hs, Or.inr (Or.inl ⟨hs, h₁⟩)⟩,
        ⟨hs, Or.inr (Or.inl ⟨hs, h₁⟩)⟩⟩ ⟨le_rfl, le_rfl⟩
    by_cases h₂ : ∀ x ∈ J, x ≤ s
    · exact mem_biUnion (x := (s, s)) ⟨⟨hs, Or.inr (Or.inr ⟨hs, h₂⟩)⟩,
        ⟨hs, Or.inr (Or.inr ⟨hs, h₂⟩)⟩⟩ ⟨le_rfl, le_rfl⟩
    push Not at h₁ h₂
    obtain ⟨x₁, hx₁, hx₁s⟩ := h₁
    obtain ⟨x₂, hx₂, hsx₂⟩ := h₂
    obtain ⟨q₁, hq₁, hq₁s⟩ := exists_rat_btwn hx₁s
    obtain ⟨q₂, hq₂, hq₂s⟩ := exists_rat_btwn hsx₂
    exact mem_biUnion (x := ((q₁ : ℝ), (q₂ : ℝ)))
      ⟨⟨hJ.out hx₁ hs ⟨hq₁.le, hq₁s.le⟩, Or.inl ⟨q₁, rfl⟩⟩,
        ⟨hJ.out hs hx₂ ⟨hq₂.le, hq₂s.le⟩, Or.inl ⟨q₂, rfl⟩⟩⟩ ⟨hq₁s.le, hq₂.le⟩
  have hD : (S ×ˢ S).Countable := hS.prod hS
  have hU : MeasurableSet U := MeasurableSet.biUnion hD fun _ _ => measurableSet_Icc
  calc ∫⁻ x in J, h x ∂μ ≤ ∫⁻ x in U, h x ∂μ := lintegral_mono_set hJU
    _ = μ.withDensity h U := (withDensity_apply _ hU).symm
    _ = ⨆ q ∈ S ×ˢ S, μ.withDensity h (Icc q.1 q.2) := by
        refine measure_biUnion_eq_iSup hD fun q hq q' hq' => ⟨(min q.1 q'.1, max q.2 q'.2),
          ⟨?_, ?_⟩, ?_, ?_⟩
        · rcases min_choice q.1 q'.1 with h | h <;> rw [h]
          exacts [hq.1, hq'.1]
        · rcases max_choice q.2 q'.2 with h | h <;> rw [h]
          exacts [hq.2, hq'.2]
        · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
        · exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
    _ ≤ c := by
        refine iSup₂_le fun q hq => ?_
        rw [withDensity_apply _ measurableSet_Icc]
        rcases le_or_gt q.1 q.2 with hle | hlt
        · exact hc _ hq.1.1 _ hq.2.1 hle
        · simp [Icc_eq_empty_of_lt hlt]

end Set.OrdConnected

namespace TauCeti

/-- Lower integrals over adjacent closed intervals `[a, b]` and `[b, c]` add up, if the common
endpoint `b` is not an atom of `μ`. -/
theorem setLIntegral_Icc_add_setLIntegral_Icc {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) (hb : μ {b} = 0) :
    (∫⁻ x in Icc a b, g x ∂μ) + ∫⁻ x in Icc b c, g x ∂μ = ∫⁻ x in Icc a c, g x ∂μ := by
  have h : ∫⁻ x in Icc b c, g x ∂μ = ∫⁻ x in Ioc b c, g x ∂μ :=
    setLIntegral_congr (Ioc_ae_eq_Icc' hb).symm
  have hd : Disjoint (Icc a b) (Ioc b c) :=
    Set.disjoint_left.2 fun x (h1 : x ∈ Icc a b) (h2 : x ∈ Ioc b c) ↦ (not_lt.2 h1.2) h2.1
  rw [h, ← lintegral_union measurableSet_Ioc hd, Icc_union_Ioc_eq_Icc hab hbc]

/-- Lower integrals over the consecutive closed intervals `[t j, t (j + 1)]`, `j < n`, of a
monotone sequence `t` add up to the lower integral over `[t 0, t n]`, if no `t j` is an atom of
`μ`. -/
theorem sum_range_setLIntegral_Icc {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} {t : ℕ → α} (ht : Monotone t) (hμ : ∀ j, μ {t j} = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ x in Icc (t j) (t (j + 1)), g x ∂μ =
      ∫⁻ x in Icc (t 0) (t n), g x ∂μ := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Icc_self, setLIntegral_measure_zero _ _ (hμ 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      setLIntegral_Icc_add_setLIntegral_Icc (ht n.zero_le) (ht n.le_succ) (hμ n)]

/-- Lower integrals over the steps `[j k, (j + 1) k]`, `j < n`, of a uniform grid of step `k`
add up to the lower integral over `[0, n k]`, for a measure on `ℝ` vanishing on singletons. (For
`k < 0` all these intervals but `[0, 0]` are empty.) -/
theorem sum_range_setLIntegral_Icc_natCast_mul {μ : Measure ℝ} [NullSingletonClass μ]
    {g : ℝ → ℝ≥0∞} {k : ℝ} (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ x in Icc (j * k) ((j + 1) * k), g x ∂μ =
      ∫⁻ x in Icc 0 (n * k), g x ∂μ := by
  rcases le_or_gt 0 k with hk | hk
  · simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] using
      sum_range_setLIntegral_Icc (μ := μ) (g := g) (t := fun j : ℕ ↦ (j : ℝ) * k)
        (fun i j hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hk)
        (fun _ ↦ measure_singleton _) n
  · have h (j : ℕ) : Icc ((j : ℝ) * k) ((j + 1) * k) = ∅ := Icc_eq_empty_of_lt (by linarith)
    rcases n with _ | n
    · simp
    · rw [Icc_eq_empty_of_lt (by push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
      simp [h]

end TauCeti
