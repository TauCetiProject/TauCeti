/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Algebra.Group.Pointwise.Set.Intersection

/-!
# Covering by translates in a group

An `IsDoublingFamily` consists of compact sets of positive measure. If the right translates
of `F k` by `x` and of `F j` by `y` intersect, then `x * y⁻¹ ∈ (F k)⁻¹ * F j`.
For the Vitali covering argument, it suffices to bound the measure of the union of
these products for `k ≤ j`. For nested windows, the union reduces to `(F j)⁻¹ * F j`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace TauCeti.MeasureTheory

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]

/-- Compact windows of positive measure with a uniform bound on the volume of
all earlier inverse windows times the current window, including its own inverse. -/
structure IsDoublingFamily [Mul H] [Inv H] (m : Measure H) (F : ℕ → Set H) (D : ℝ≥0∞) :
    Prop where
  isCompact : ∀ n, IsCompact (F n)
  measure_pos : ∀ n, 0 < m (F n)
  measure_biUnion_inv_mul_le : ∀ j, m (⋃ k ≤ j, (F k)⁻¹ * F j) ≤ D * m (F j)

namespace IsDoublingFamily

variable {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞}

/-- For nested windows, the bound on a single inverse product suffices. -/
theorem of_monotone [Mul H] [Inv H] (hmono : Monotone F) (hc : ∀ n, IsCompact (F n))
    (hp : ∀ n, 0 < m (F n)) (hm : ∀ j, m ((F j)⁻¹ * F j) ≤ D * m (F j)) :
    IsDoublingFamily m F D := by
  refine ⟨hc, hp, fun j ↦ le_trans (measure_mono ?_) (hm j)⟩
  exact iUnion₂_subset fun k hk ↦
    Set.mul_subset_mul (preimage_mono (f := Inv.inv) (hmono hk)) Subset.rfl

private theorem radius_le {n k : ℕ} (h : (3 : ℝ) ^ n ≤ 2 * 3 ^ k) : n ≤ k := by
  by_contra! h'
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hh := pow_le_pow_right₀ h3 (Nat.succ_le_of_lt h')
  rw [pow_succ] at hh
  have hp : 0 < (3 : ℝ) ^ k := by positivity
  linarith

variable [Group H] [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  [SFinite m] [m.IsMulRightInvariant]

/-- A finite Vitali bound. Each center has a translate inside the test set A
on which the integral of f is at least r times the volume of the window.
Then r times the measure of S is at most D times the integral of f over A. -/
theorem maximal_ineq_translate_of_le (h : IsDoublingFamily m F D)
    {A S : Set H} {N : ℕ} {r : ℝ≥0∞} (f : H → ℝ≥0∞)
    (hs : ∀ x ∈ S, ∃ n, n ≤ N ∧ (· * x) '' F n ⊆ A ∧
      r * m (F n) ≤ ∫⁻ u in (· * x) '' F n, f u ∂m) :
    r * m S ≤ D * ∫⁻ u in A, f u ∂m := by
  let B : H × ℕ → Set H := fun p ↦ (· * p.1) '' F p.2
  let E : H × ℕ → Set H := fun p ↦ (· * p.1) '' (⋃ k ≤ p.2, (F k)⁻¹ * F p.2)
  let t : Set (H × ℕ) :=
    {p | p.2 ≤ N ∧ B p ⊆ A ∧ r * m (F p.2) ≤ ∫⁻ u in B p, f u ∂m}
  obtain ⟨s, hst, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B t
    (fun p ↦ (3 : ℝ) ^ p.2) 2 (by norm_num) (fun _ _ ↦ by positivity) (3 ^ N)
    (fun _ hp ↦ pow_le_pow_right₀ (by norm_num) hp.1)
    (fun p _ ↦ (nonempty_of_measure_ne_zero (h.measure_pos p.2).ne').image _)
  have hB (p : s) : MeasurableSet (B p) :=
    ((h.isCompact p.val.2).image (continuous_mul_const _)).measurableSet
  have : Countable s := by
    rw [← countable_univ_iff]
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := m) hB hd.subtype).mono ?_
    intro p _
    simpa only [Set.mem_ofPred_eq, B, image_mul_right, measure_preimage_mul_right] using
      h.measure_pos p.val.2
  have hcover : S ⊆ ⋃ p : s, E p := by
    intro x hx
    obtain ⟨n, hn, hh⟩ := hs x hx
    obtain ⟨p, hp, hi, hle⟩ := hc (x, n) ⟨hn, hh⟩
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, x * p.1⁻¹, ?_, inv_mul_cancel_right x p.1⟩
    exact mem_iUnion₂.mpr ⟨n, radius_le hle, Set.mul_inv_mem_inv_mul_of_inter_nonempty hi⟩
  calc
    r * m S ≤ r * ∑' p : s, m (E p) := by
      gcongr r * ?_
      exact (measure_mono hcover).trans (measure_iUnion_le _)
    _ = ∑' p : s, r * m (E p) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : s, D * ∫⁻ u in B p, f u ∂m := by
      apply tsum_le_tsum
      intro p
      obtain ⟨_, _, hle⟩ := hst p.property
      simp only [E, image_mul_right, measure_preimage_mul_right]
      calc
        _ ≤ r * (D * m (F p.val.2)) := by
          gcongr
          exact h.measure_biUnion_inv_mul_le p.val.2
        _ = D * (r * m (F p.val.2)) := mul_left_comm ..
        _ ≤ _ := by gcongr
    _ = D * ∫⁻ u in ⋃ p : s, B p, f u ∂m := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion hB hd.subtype]
    _ ≤ D * ∫⁻ u in A, f u ∂m := by
      gcongr D * ?_
      exact lintegral_mono_set (iUnion_subset fun p ↦ (hst p.property).2.1)

end IsDoublingFamily

end TauCeti.MeasureTheory
