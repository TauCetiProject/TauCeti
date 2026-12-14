/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.Sublevel
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Polynomial

/-!
# A uniform estimate for families of polynomial paths

Assume any two paths are proportional if they are small at the same time.
If no path stays small for an entire interval, the union of their smaller
sublevel sets occupies at most a prescribed fraction of the interval.

We bisect the interval until some path is small on a half. Interpolation
controls that path on both halves. Proportionality then permits the use
of one path at all the sample points. Compact approximation gives a
finite bound on the number of bisections even for an infinite family.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Polynomial

variable {ι J : Type*} [Fintype ι] {d : ℕ} {a b r ρ δ ε : ℝ}
  {Q : J → ℝ → ι → ℝ}

omit [Fintype ι] in
theorem IsPolynomialPath.continuous {f : ℝ → ι → ℝ} (h : IsPolynomialPath d f) :
    Continuous f := by
  apply continuous_pi
  intro i
  obtain ⟨p, _, he⟩ := h i
  exact (_root_.funext he : (fun t ↦ p.eval t) = fun t ↦ f t i) ▸ p.continuous

/-- A bisection argument for a set `K`. For each admissible interval, either
the estimate holds or both halves are admissible. Sufficiently short
admissible intervals miss `K`. -/
theorem _root_.MeasureTheory.volume_inter_Icc_le_of_bisection (K : Set ℝ) (P : ℝ → ℝ → Prop)
    {η : ℝ} (hη : 0 < η)
    (hshort : ∀ a b, a < b → P a b → b - a < η → K ∩ Icc a b = ∅)
    (hstep : ∀ a b, a < b → P a b →
      ENNReal.ofReal (ε * (b - a)) < volume (K ∩ Icc a b) →
      P a ((a + b) / 2) ∧ P ((a + b) / 2) b)
    (hp : P a b) :
    volume (K ∩ Icc a b) ≤ ENNReal.ofReal (ε * (b - a)) := by
  by_cases hab : a < b
  swap
  · refine (measure_mono inter_subset_right).trans ?_
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hab))]
    exact bot_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  have hlen := (div_lt_iff₀ hη).mp hn
  clear hn
  induction n generalizing a b with
  | zero => simp at hlen; linarith
  | succ n ih =>
    by_cases hs : b - a < η
    · rw [hshort a b hab hp hs, measure_empty]
      exact zero_le
    have hn : 1 ≤ (n : ℝ) := by
      have hn : 0 < n := by
        by_contra! hn
        have := Nat.eq_zero_of_le_zero hn
        exact hs (by simpa [this] using hlen)
      exact_mod_cast hn
    rw [Nat.cast_succ, add_mul, one_mul] at hlen
    have hη' : η ≤ n * η := le_mul_of_one_le_left hη.le hn
    let c := (a + b) / 2
    have hac : a < c := by unfold c; linarith
    have hcb : c < b := by unfold c; linarith
    by_contra! hv
    obtain ⟨hl, hr⟩ := hstep a b hab hp hv
    have h₁ := ih hl hac (by linarith)
    have h₂ := ih hr hcb (by linarith)
    apply hv.not_ge
    rw [← Icc_union_Icc_eq_Icc hac.le hcb.le, inter_union_distrib_left]
    apply ((measure_union_le _ _).trans (add_le_add h₁ h₂)).trans
    rcases le_total 0 ε with hε | hε
    · rw [← ENNReal.ofReal_add (mul_nonneg hε (sub_nonneg.mpr hac.le))
        (mul_nonneg hε (sub_nonneg.mpr hcb.le)), ← mul_add, sub_add_sub_cancel']
    · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hε (sub_nonneg.mpr hac.le)),
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hε (sub_nonneg.mpr hcb.le)),
        zero_add]
      exact bot_le

/-- When two paths are small at a common time, one is a fixed multiple
of the other for all time. -/
@[expose] def ProportionalWhenSmall (Q : J → ℝ → ι → ℝ) (ρ : ℝ) : Prop :=
  ∀ i j t, ‖Q i t‖ < ρ → ‖Q j t‖ < ρ → ∃ c : ℝ, ∀ u, Q j u = c • Q i u

private theorem common_witness_of_le
    (h : ProportionalWhenSmall Q ρ) (hδ : δ ≤ ρ) {S : Finset ℝ} (hne : S.Nonempty)
    {i : J} (hi : ∀ t ∈ S, ‖Q i t‖ < ρ) (hS : ∀ t ∈ S, ∃ j, ‖Q j t‖ < δ) :
    ∃ j, ∀ t ∈ S, ‖Q j t‖ ≤ δ := by
  choose j hj using fun t : S ↦ hS t t.property
  choose c hc using fun t : S ↦ h i (j t) t (hi t t.property) ((hj t).trans_le hδ)
  obtain ⟨u, _, hu⟩ := S.attach.exists_min_image (fun t ↦ ‖c t‖) hne.attach
  refine ⟨j u, fun t ht ↦ ?_⟩
  let v : S := ⟨t, ht⟩
  have hv : ‖Q (j v) t‖ < δ := hj v
  rw [hc v t, norm_smul] at hv
  rw [hc u t, norm_smul]
  exact (mul_le_mul_of_nonneg_right (hu v (Finset.mem_attach ..)) (norm_nonneg _)).trans hv.le

/-- If one path is small on the whole interval, a single witness suffices
at every point of a finite sample of smaller values. -/
theorem ProportionalWhenSmall.exists_common_witness
    (h : ProportionalWhenSmall Q ρ) {S : Finset ℝ}
    {i : J} (hi : ∀ t ∈ S, ‖Q i t‖ < ρ) (hS : ∀ t ∈ S, ∃ j, ‖Q j t‖ < δ) :
    ∃ j, ∀ t ∈ S, ‖Q j t‖ ≤ δ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨i, by simp⟩
  by_cases hδ : δ ≤ ρ
  · exact common_witness_of_le h hδ hne hi hS
  exact ⟨i, fun t ht ↦ (hi t ht).le.trans (not_le.mp hδ).le⟩

/-- If a path reaches a prescribed size on an interval, it reaches a smaller
size on every subinterval of half the length. -/
theorem exists_half_interval_scale (ι : Type*) [Fintype ι] (d : ℕ) (hρ : 0 < ρ) :
    ∃ r ∈ Ioo 0 ρ, ∀ {a b c e : ℝ}, a < b → Icc c e ⊆ Icc a b → (b - a) / 2 ≤ e - c →
      ∀ f : ℝ → ι → ℝ, IsPolynomialPath d f → (∃ t ∈ Icc a b, ρ ≤ ‖f t‖) →
        ∃ t ∈ Icc c e, r ≤ ‖f t‖ := by
  obtain ⟨r, hr, h⟩ :=
    exists_polynomial_sublevel_bound ι d (show (0 : ℝ) < 1 / 4 by norm_num) hρ
  refine ⟨r, hr, ?_⟩
  intro a b c e hab hsub hlen f hf hbig
  by_contra! hsmall
  have hv : volume (Icc c e) ≤ ENNReal.ofReal (1 / 4 * (b - a)) :=
    (measure_mono (show Icc c e ⊆ {t ∈ Icc a b | ‖f t‖ < r} from
      fun t ht ↦ ⟨hsub ht, hsmall t ht⟩)).trans (h f hf hbig)
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hv
  linarith

/-- A family of paths that are proportional when small has a uniform sublevel
estimate. The scale is independent of the number of paths and the interval. -/
theorem exists_family_sublevel_bound (ι : Type*) [Fintype ι] (d : ℕ)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioo 0 ρ, ∀ {J : Type*} (Q : J → ℝ → ι → ℝ), (∀ i, IsPolynomialPath d (Q i)) →
      ProportionalWhenSmall Q ρ → ∀ {a b : ℝ},
      (∀ i, ∃ t ∈ Icc a b, ρ ≤ ‖Q i t‖) →
      volume {t ∈ Icc a b | ∃ i, ‖Q i t‖ < δ} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨r, hr, hhalf⟩ := exists_half_interval_scale ι d hρ
  obtain ⟨δ, hδ, hsample⟩ := exists_interpolation_scale ι d hε hr.1
  have hd := hδ.2.trans hr.2
  refine ⟨δ, ⟨hδ.1, hd⟩, ?_⟩
  intro J Q hQ hprop a b hbig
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
  rw [← inter_eq_self_of_subset_left (show K ⊆ Icc a b from fun _ ht ↦ (hK ht).1)]
  refine volume_inter_Icc_le_of_bisection K P hη ?_ ?_ hp
  · intro c e _ hce hlen
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht, ht'⟩
    obtain ⟨i, hi⟩ := hηK t ht
    obtain ⟨u, hu, hu'⟩ := hce i
    have hdist : u ∈ Metric.ball t η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨(sub_le_sub hu.2 ht'.1).trans_lt hlen, (sub_le_sub ht'.2 hu.1).trans_lt hlen⟩
    exact hu'.not_gt ((show ‖Q i u‖ < δ from hi hdist).trans hδ.2)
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

end Polynomial
