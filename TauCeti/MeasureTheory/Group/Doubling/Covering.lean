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

`IsDoublingFamily` consists of increasing symmetric compact neighborhoods of the identity.
The measure of each square is at most a fixed multiple of
the measure of the neighborhood. We use the Vitali covering argument for right translates.
If a smaller translate meets a larger one, the center of the smaller translate lies
in the translate of the square of the larger neighborhood.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7,
  Basic Lemma 7.5, pp. 372–376.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace TauCeti.MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]

/-- An increasing family of symmetric compact neighborhoods with a uniform doubling bound. -/
structure IsDoublingFamily (m : Measure H) (F : ℕ → Set H) (D : ℝ≥0∞) : Prop where
  mono : Monotone F
  isCompact : ∀ n, IsCompact (F n)
  mem_nhds_one : ∀ n, F n ∈ 𝓝 1
  inv_mem : ∀ n, ∀ x ∈ F n, x⁻¹ ∈ F n
  measure_mul_self_le : ∀ n, m (F n * F n) ≤ D * m (F n)

namespace IsDoublingFamily

variable [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞} (h : IsDoublingFamily m F D)

private theorem radius_le {n k : ℕ} (h : (3 : ℝ) ^ n ≤ 2 * 3 ^ k) : n ≤ k := by
  by_contra! h'
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hh := pow_le_pow_right₀ h3 (Nat.succ_le_of_lt h')
  rw [pow_succ] at hh
  have hp : 0 < (3 : ℝ) ^ k := by positivity
  linarith

include h

omit [BorelSpace H] [T2Space H] in
private theorem interior_translate {n : ℕ} (x : H) :
    (interior ((· * x) '' F n)).Nonempty := by
  rw [image_mul_right]
  exact ⟨x, mem_interior_iff_mem_nhds.mpr
    ((continuous_mul_const x⁻¹).continuousAt (by simpa using h.mem_nhds_one n))⟩

omit [BorelSpace H] [T2Space H] in
/-- A topological group with a doubling family is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace H :=
  (h.isCompact 0).locallyCompactSpace_of_mem_nhds_of_group (h.mem_nhds_one 0)

variable [SigmaCompactSpace H] [m.IsMulRightInvariant]

/-- A finite Vitali bound. Each center has a translate inside the test set A
on which the integral of f is at least r times the volume of the window.
Then r times the measure of S is at most D times the integral of f over A. -/
theorem maximal_ineq_translate_of_le {A S : Set H} {N : ℕ} {r : ℝ≥0∞} (f : H → ℝ≥0∞)
    (hs : ∀ x ∈ S, ∃ n, n ≤ N ∧ (· * x) '' F n ⊆ A ∧
      r * m (F n) ≤ ∫⁻ u in (· * x) '' F n, f u ∂m) :
    r * m S ≤ D * ∫⁻ u in A, f u ∂m := by
  let B : H × ℕ → Set H := fun p ↦ (· * p.1) '' F p.2
  let E : H × ℕ → Set H := fun p ↦ (· * p.1) '' (F p.2 * F p.2)
  let t : Set (H × ℕ) :=
    {p | p.2 ≤ N ∧ B p ⊆ A ∧ r * m (F p.2) ≤ ∫⁻ u in B p, f u ∂m}
  obtain ⟨s, hst, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B t
    (fun p ↦ (3 : ℝ) ^ p.2) 2 (by norm_num) (fun _ _ ↦ by positivity) (3 ^ N)
    (fun _ hp ↦ pow_le_pow_right₀ (by norm_num) hp.1)
    (fun p _ ↦ (h.interior_translate (n := p.2) p.1).mono interior_subset)
  have := h.locallyCompactSpace
  have hB (p : s) : MeasurableSet (B p) :=
    ((h.isCompact p.val.2).image (continuous_mul_const _)).measurableSet
  -- Haar measure counts the disjoint translates even if the given measure vanishes.
  have : Countable s := by
    rw [← countable_univ_iff]
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := Measure.haar) hB hd.subtype).mono ?_
    exact fun p _ ↦ Measure.measure_pos_of_nonempty_interior _
      (h.interior_translate (n := p.val.2) p.val.1)
  have hcover : S ⊆ ⋃ p : s, E p := by
    intro x hx
    obtain ⟨n, hn, hh⟩ := hs x hx
    obtain ⟨p, hp, hi, hle⟩ := hc (x, n) ⟨hn, hh⟩
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, x * p.1⁻¹, ?_, inv_mul_cancel_right x p.1⟩
    refine Set.mul_subset_mul ?_ Subset.rfl (Set.mul_inv_mem_inv_mul_of_inter_nonempty hi)
    intro u hu
    exact h.mono (radius_le hle) (by simpa using h.inv_mem n u⁻¹ (Set.mem_inv.mp hu))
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
        _ ≤ r * (D * m (F p.val.2)) := by gcongr; exact h.measure_mul_self_le p.val.2
        _ = D * (r * m (F p.val.2)) := mul_left_comm ..
        _ ≤ _ := by gcongr
    _ = D * ∫⁻ u in ⋃ p : s, B p, f u ∂m := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion hB hd.subtype]
    _ ≤ D * ∫⁻ u in A, f u ∂m := by
      gcongr D * ?_
      exact lintegral_mono_set (iUnion_subset fun p ↦ (hst p.property).2.1)

end IsDoublingFamily

end TauCeti.MeasureTheory
