/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Group.Action

/-!
# Covering by translates in a group

For an increasing family of symmetric neighborhoods, the center of a
smaller translate that meets a larger translate belongs to the square
of the larger neighborhood about its center. A doubling estimate then
gives a maximal inequality for right translates.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise ENNReal Topology

namespace MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]

/-- The assumptions concern the indices starting at one. -/
structure DoublingFamily (m : Measure H) (F : ℕ → Set H) (D : ℝ≥0∞) : Prop where
  mono : Monotone F
  compact : ∀ n, 0 < n → IsCompact (F n)
  nhds : ∀ n, 0 < n → F n ∈ 𝓝 1
  symm : ∀ n, 0 < n → ∀ x ∈ F n, x⁻¹ ∈ F n
  bound : ∀ n, 0 < n → m (F n * F n) ≤ D * m (F n)
  finite : D ≠ ∞

namespace DoublingFamily

variable [IsTopologicalGroup H] [T2Space H] [BorelSpace H]
  {m : Measure H} {F : ℕ → Set H} {D : ℝ≥0∞} (h : DoublingFamily m F D)

omit [TopologicalSpace H] [MeasurableSpace H] [IsTopologicalGroup H] [T2Space H]
  [BorelSpace H] in
private theorem center_mem_of_meet {S T : Set H} {x y : H} (h : ∀ u ∈ S, u⁻¹ ∈ T)
    (hi : ((· * x) '' S ∩ (· * y) '' T).Nonempty) : x ∈ (· * y) '' (T * T) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩ := hi
  change v * y = u * x at he
  refine ⟨u⁻¹ * v, mul_mem_mul (h _ hu) hv, ?_⟩
  simp only [mul_assoc, he, inv_mul_cancel_left]

private theorem radius_le {n k : ℕ} (h : (3 : ℝ) ^ n ≤ 2 * 3 ^ k) : n ≤ k := by
  by_contra! h'
  have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (show k + 1 ≤ n from h')
  rw [pow_succ] at hh
  linarith [show 0 < (3 : ℝ) ^ k by positivity]

include h

omit [BorelSpace H] [T2Space H] in
private theorem interior_translate {n : ℕ} (hn : 0 < n) (x : H) :
    (interior ((· * x) '' F n)).Nonempty := by
  rw [image_mul_right]
  exact ⟨x, mem_interior_iff_mem_nhds.mpr
    ((continuous_mul_const x⁻¹).continuousAt (by simpa using h.nhds n hn))⟩

variable [TopologicalSpace.SeparableSpace H] [m.IsMulRightInvariant]

/-- Maximal inequality for translates with bounded index. Every center
in `S` has a translate that contains at least the fraction `r` of its
volume in the target set `A`. -/
theorem covering_bound {A S : Set H} (hA : MeasurableSet A) {N : ℕ} {r : ℝ≥0∞}
    (hs : ∀ x ∈ S, ∃ n, 0 < n ∧ n ≤ N ∧ r * m (F n) ≤ m (((· * x) '' F n) ∩ A)) :
    r * m S ≤ D * m A := by
  let B : H × ℕ → Set H := fun p ↦ (· * p.1) '' F p.2
  let E : H × ℕ → Set H := fun p ↦ (· * p.1) '' (F p.2 * F p.2)
  let t : Set (H × ℕ) := {p | 0 < p.2 ∧ p.2 ≤ N ∧ r * m (F p.2) ≤ m (B p ∩ A)}
  obtain ⟨s, hst, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B t
    (fun p ↦ (3 : ℝ) ^ p.2) 2 (by norm_num) (fun _ _ ↦ by positivity) (3 ^ N)
    (fun _ hp ↦ pow_le_pow_right₀ (by norm_num) hp.2.1)
    (fun p hp ↦ (h.interior_translate hp.1 p.1).mono interior_subset)
  have : Countable s := (hd.countable_of_nonempty_interior
    fun p hp ↦ h.interior_translate (hst hp).1 p.1).to_subtype
  have hcover : S ⊆ ⋃ p : s, E p := by
    intro x hx
    obtain ⟨n, hn, hn', hh⟩ := hs x hx
    obtain ⟨p, hp, hi, hle⟩ := hc (x, n) ⟨hn, hn', hh⟩
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, center_mem_of_meet ?_ hi⟩
    exact fun u hu ↦ h.mono (radius_le hle) (h.symm _ hn u hu)
  have hdis : Pairwise (Function.onFun Disjoint fun p : s ↦ B p ∩ A) := by
    intro p q hpq
    exact (hd p.property q.property (fun he ↦ hpq (Subtype.ext he))).mono
      inter_subset_left inter_subset_left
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
