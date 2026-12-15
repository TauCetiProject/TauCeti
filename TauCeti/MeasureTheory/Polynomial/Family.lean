/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.Sublevel
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# A uniform estimate for families of polynomial paths

Assume any two paths are proportional if they are small at the same time.
If no path stays small for an entire interval, the union of their smaller
sublevel sets occupies at most a prescribed fraction of the interval.

The estimate for a single polynomial uses the interpolation argument of Kleinbock
and Margulis, *Flows on homogeneous spaces and Diophantine approximation on
manifolds* (1998), Proposition 3.2. Section 4 gives a related covering argument
for partially ordered families. Here we give a direct proof for paths that are
proportional when small.

Approximate the set from inside by a compact set and take a Lebesgue number for
the open sublevel cover. At each bisection every path still reaches the threshold
on each half. This follows by interpolation at separated samples and a common
witness from proportionality. Intervals shorter than the Lebesgue number miss
the compact set.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Polynomial

variable {ι J : Type*} [Fintype ι] {d : ℕ} {a b r ρ δ ε : ℝ}
  {Q : J → ℝ → ι → ℝ}
/-- When two paths are small at a common time, one is a fixed multiple
of the other for all time. -/
def ProportionalWhenSmall (Q : J → ℝ → ι → ℝ) (ρ : ℝ) : Prop :=
  ∀ i j t, ‖Q i t‖ < ρ → ‖Q j t‖ < ρ → ∃ c : ℝ, ∀ u, Q j u = c • Q i u

/-- The smallness condition gives a common scalar for all times. -/
theorem proportionalWhenSmall_iff {Q : J → ℝ → ι → ℝ} : ProportionalWhenSmall Q ρ ↔
    (∀ i j t, ‖Q i t‖ < ρ → ‖Q j t‖ < ρ → ∃ c : ℝ, ∀ u, Q j u = c • Q i u) := Iff.rfl

private theorem common_witness_of_le
    (h : ProportionalWhenSmall Q ρ) (hδ : δ ≤ ρ) {S : Finset ℝ} (hne : S.Nonempty)
    {i : J} (hi : ∀ t ∈ S, ‖Q i t‖ < ρ) (hS : ∀ t ∈ S, ∃ j, ‖Q j t‖ < δ) :
    ∃ j, ∀ t ∈ S, ‖Q j t‖ ≤ δ := by
  choose j hj using fun t : S ↦ hS t t.property
  choose c hc using fun t : S ↦
    proportionalWhenSmall_iff.mp h i (j t) t (hi t t.property) ((hj t).trans_le hδ)
  obtain ⟨u, _, hu⟩ := S.attach.exists_min_image (fun t ↦ ‖c t‖) hne.attach
  refine ⟨j u, fun t ht ↦ ?_⟩
  let v : S := ⟨t, ht⟩
  have hv : ‖Q (j v) t‖ < δ := hj v
  rw [hc v t, norm_smul] at hv
  rw [hc u t, norm_smul]
  exact (mul_le_mul_of_nonneg_right (hu v (Finset.mem_attach ..)) (norm_nonneg _)).trans hv.le

/-- If one path stays below `ρ` on `S` and each sample has a path below `δ`,
one path is bounded by `δ` throughout `S`. -/
theorem ProportionalWhenSmall.exists_common_witness
    (h : ProportionalWhenSmall Q ρ) {S : Finset ℝ}
    {i : J} (hi : ∀ t ∈ S, ‖Q i t‖ < ρ) (hS : ∀ t ∈ S, ∃ j, ‖Q j t‖ < δ) :
    ∃ j, ∀ t ∈ S, ‖Q j t‖ ≤ δ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨i, by simp⟩
  by_cases hδ : δ ≤ ρ
  · exact common_witness_of_le h hδ hne hi hS
  exact ⟨i, fun t ht ↦ (hi t ht).le.trans (not_le.mp hδ).le⟩

/-- For paths of degree at most `d` that are proportional when small, assume
each path reaches `ρ` on the interval. For some `δ ∈ (0, ρ)` depending
only on `d`, `ε` and `ρ`, the times in `[a, b]` when some `Q i` has norm below `δ`
have volume at most `ε * (b - a)`. -/
theorem exists_family_sublevel_bound (d : ℕ)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioo 0 ρ, ∀ {ι : Type*} [Fintype ι] {J : Type*}
       (Q : J → ℝ → ι → ℝ), (∀ i, IsPolynomialPath d (Q i)) →
      ProportionalWhenSmall Q ρ → ∀ {a b : ℝ},
      (∀ i, ∃ t ∈ Icc a b, ρ ≤ ‖Q i t‖) →
      volume {t ∈ Icc a b | ∃ i, ‖Q i t‖ < δ} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨r, hr, hhalf⟩ := exists_half_interval_scale d hρ
  obtain ⟨δ, hδ, hsample⟩ := exists_interpolation_scale d hε hr.1
  have hd := hδ.2.trans hr.2
  refine ⟨δ, ⟨hδ.1, hd⟩, ?_⟩
  intro ι _ J Q hQ hprop a b hbig
  let V (i : J) := {t | ‖Q i t‖ < δ}
  have hopen (i : J) : IsOpen (V i) :=
    isOpen_lt (hQ i).continuous.norm continuous_const
  have hm : MeasurableSet {t ∈ Icc a b | ∃ i, ‖Q i t‖ < δ} := by
    have he : {t ∈ Icc a b | ∃ i, ‖Q i t‖ < δ} = Icc a b ∩ ⋃ i, V i := by
      ext t
      simp [V]
    rw [he]
    exact measurableSet_Icc.inter (isOpen_iUnion hopen).measurableSet
  by_contra! hv
  obtain ⟨K, hK, hkc, hvol⟩ := hm.exists_lt_isCompact hv
  obtain ⟨η, hη, hηK⟩ := lebesgue_number_lemma_of_metric hkc hopen
    (fun t ht ↦ mem_iUnion.mpr (hK ht).2)
  let P (c e : ℝ) := ∀ i, ∃ t ∈ Icc c e, r ≤ ‖Q i t‖
  have hp : P a b := fun i ↦ (hbig i).imp fun t ht ↦ ⟨ht.1, hr.2.le.trans ht.2⟩
  apply hvol.not_ge
  have hKI : K ⊆ Icc a b := fun _ ht ↦ (hK ht).1
  rw [← inter_eq_self_of_subset_left hKI]
  refine volume_inter_Icc_le_of_bisection K P hη ?_ ?_ hp
  · intro c e _ hce hlen
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht, ht'⟩
    obtain ⟨i, hi⟩ := hηK t ht
    obtain ⟨u, hu, hu'⟩ := hce i
    have hdist := Metric.mem_ball.mpr ((Real.dist_le_of_mem_Icc hu ht').trans_lt hlen)
    have hsmall : ‖Q i u‖ < δ := by simpa [V] using hi hdist
    exact hu'.not_gt (hsmall.trans hδ.2)
  intro c e hce hp' hv'
  obtain ⟨S, _, hs, hS⟩ := hsample (K ∩ Icc c e) inter_subset_right hv'
  have hreach (i : J) : ∃ t ∈ Icc c e, ρ ≤ ‖Q i t‖ := by
    by_contra! hsmall
    obtain ⟨j, hj⟩ := hprop.exists_common_witness
      (fun t ht ↦ hsmall t (hs t ht).2) (fun t ht ↦ (hK (hs t ht).1).2)
    obtain ⟨t, ht, ht'⟩ := hp' j
    exact ht'.not_gt (hS _ (hQ j) hj t ht)
  exact ⟨fun i ↦ hhalf hce (Icc_subset_Icc le_rfl (by linarith))
      (by linarith) _ (hQ i) (hreach i),
    fun i ↦ hhalf hce (Icc_subset_Icc (by linarith) le_rfl) (by linarith) _ (hQ i) (hreach i)⟩

end TauCeti.Polynomial
