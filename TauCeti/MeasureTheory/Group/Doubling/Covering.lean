/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Algebra.Group.Pointwise.Set.Intersection

/-!
# Covering by translates in a group

`DoublingFamily` consists of increasing symmetric compact neighborhoods of the identity
at positive indices. The measure of each square is at most a fixed finite multiple of
the measure of the neighborhood. The center of a
smaller translate that meets a larger translate belongs to the square
of the larger neighborhood about its center. This gives a covering estimate for right
translates and a bound on the union of products with earlier windows.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]

/-- An increasing family of symmetric compact neighborhoods with a uniform doubling bound.
All assumptions on `F`, including monotonicity, apply only to positive indices. -/
structure DoublingFamily (m : Measure H) (F : ℕ → Set H) (D : ℝ≥0∞) : Prop where
  mono : MonotoneOn F (Ioi 0)
  compact : ∀ n, 0 < n → IsCompact (F n)
  nhds : ∀ n, 0 < n → F n ∈ 𝓝 1
  symm : ∀ n, 0 < n → ∀ x ∈ F n, x⁻¹ ∈ F n
  bound : ∀ n, 0 < n → m (F n * F n) ≤ D * m (F n)
  finite : D ≠ ∞

namespace DoublingFamily

variable [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)

private theorem radius_le {n k : ℕ} (h : (3 : ℝ) ^ n ≤ 2 * 3 ^ k) : n ≤ k := by
  by_contra! h'
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hh := pow_le_pow_right₀ h3 (Nat.succ_le_of_lt h')
  rw [pow_succ] at hh
  have hp : 0 < (3 : ℝ) ^ k := by positivity
  linarith

include h

omit [BorelSpace H] [T2Space H] in
private theorem interior_translate {n : ℕ} (hn : 0 < n) (x : H) :
    (interior ((· * x) '' F n)).Nonempty := by
  rw [image_mul_right]
  exact ⟨x, mem_interior_iff_mem_nhds.mpr
    ((continuous_mul_const x⁻¹).continuousAt (by simpa using h.nhds n hn))⟩

omit [BorelSpace H] [T2Space H] in
/-- The first positive index supplies a compact neighborhood of the identity. -/
theorem locallyCompactSpace : LocallyCompactSpace H :=
  (h.compact 1 (by decide)).locallyCompactSpace_of_mem_nhds_of_group (h.nhds 1 (by decide))

omit [IsTopologicalGroup H] [T2Space H] [BorelSpace H] in
/-- A doubling family satisfies the tempering bound on the positive indices with
the same constant. -/
theorem measure_biUnion_inv_mul_le {j : ℕ} (hj : 0 < j) :
    m (⋃ k ∈ Ioo 0 j, (F k)⁻¹ * F j) ≤ D * m (F j) := by
  refine (measure_mono ?_).trans (h.bound j hj)
  refine iUnion₂_subset fun k hk ↦ Set.mul_subset_mul ?_ Subset.rfl
  intro x hx
  have hkj := h.mono hk.1 hj hk.2.le
  exact hkj (by simpa using h.symm k hk.1 x⁻¹ hx)

variable [SigmaCompactSpace H] [m.IsMulRightInvariant]

/-- Maximal inequality for translates with bounded index. Every center
in `S` has a translate that contains at least the fraction `r` of its
volume in the target set `A`. Then `r * m S ≤ D * m A`. -/
theorem maximal_ineq_translate_of_le {A S : Set H} (hA : MeasurableSet A) {N : ℕ} {r : ℝ≥0∞}
    (hs : ∀ x ∈ S, ∃ n, 0 < n ∧ n ≤ N ∧ r * m (F n) ≤ m (((· * x) '' F n) ∩ A)) :
    r * m S ≤ D * m A := by
  let B : H × ℕ → Set H := fun p ↦ (· * p.1) '' F p.2
  let E : H × ℕ → Set H := fun p ↦ (· * p.1) '' (F p.2 * F p.2)
  let t : Set (H × ℕ) := {p | 0 < p.2 ∧ p.2 ≤ N ∧ r * m (F p.2) ≤ m (B p ∩ A)}
  obtain ⟨s, hst, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B t
    (fun p ↦ (3 : ℝ) ^ p.2) 2 (by norm_num) (fun _ _ ↦ by positivity) (3 ^ N)
    (fun _ hp ↦ pow_le_pow_right₀ (by norm_num) hp.2.1)
    (fun p hp ↦ (h.interior_translate hp.1 p.1).mono interior_subset)
  have := h.locallyCompactSpace
  -- Haar measure counts the disjoint translates even if the given measure vanishes.
  have : Countable s := by
    rw [← countable_univ_iff]
    have hm (p : s) : MeasurableSet (B p) :=
      ((h.compact _ (hst p.property).1).image (continuous_mul_const _)).measurableSet
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := Measure.haar) hm hd.subtype).mono ?_
    exact fun p _ ↦ Measure.measure_pos_of_nonempty_interior _
      (h.interior_translate (hst p.property).1 p.val.1)
  have hcover : S ⊆ ⋃ p : s, E p := by
    intro x hx
    obtain ⟨n, hn, hn', hh⟩ := hs x hx
    obtain ⟨p, hp, hi, hle⟩ := hc (x, n) ⟨hn, hn', hh⟩
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, x * p.1⁻¹, ?_, inv_mul_cancel_right x p.1⟩
    refine Set.mul_subset_mul ?_ Subset.rfl (Set.mul_inv_mem_inv_mul_of_inter_nonempty hi)
    intro u hu
    exact h.mono hn (hst hp).1 (radius_le hle) (by simpa using h.symm _ hn u⁻¹ hu)
  have hdis : Pairwise (Function.onFun Disjoint fun p : s ↦ B p ∩ A) :=
    (hd.mono (g := fun p ↦ B p ∩ A) (fun _ ↦ inter_subset_left)).subtype
  have hm (p : s) : MeasurableSet (B p ∩ A) :=
    ((h.compact _ (hst p.property).1).image (continuous_mul_const _)).measurableSet.inter hA
  calc
    r * m S ≤ r * ∑' p : s, m (E p) :=
      mul_le_mul_right ((measure_mono hcover).trans (measure_iUnion_le _)) _
    _ = ∑' p : s, r * m (E p) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : s, D * m (B p ∩ A) := by
      apply tsum_le_tsum
      intro p
      obtain ⟨hpos, _, hle⟩ := hst p.property
      simp only [E, image_mul_right, measure_preimage_mul_right]
      exact (mul_le_mul_right (h.bound _ hpos) r).trans
        (by rw [mul_left_comm]; exact mul_le_mul_right hle _)
    _ = D * m (⋃ p : s, B p ∩ A) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdis hm]
    _ ≤ D * m A := mul_le_mul_right (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)) _

end DoublingFamily

end MeasureTheory
