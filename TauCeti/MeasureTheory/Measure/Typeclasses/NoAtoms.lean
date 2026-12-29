/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Sierpiński's theorem for measures without atoms

A measure without atoms (`MeasureTheory.NoAtoms`) takes every value between `0` and `μ s` on the
measurable subsets of a (null-)measurable set `s`. This is Sierpiński's theorem; no finiteness or
σ-finiteness of `μ` is needed, nor any topology or standard Borel structure on the underlying space,
so it applies to the restriction of a measure to a sub-σ-algebra through
`MeasureTheory.Measure.trim`. Consequently a measurable set of finite measure is the disjoint union
of finitely many measurable pieces of prescribed measures adding up to `μ s`, in particular of `n`
pieces of measure `μ s / n`. Measures without atoms stay without atoms when restricted to a
null-measurable set.

These splittings are the measure-theoretic input of convexity theorems for vector measures, such
as Lyapunov's theorem that the range of an atomless finite-dimensional vector measure is convex,
and of the reduction of atomless measure spaces to finite equal-mass partitions.

## Main results

* `MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq`: **Sierpiński's theorem**. If `μ` has
  no atoms, `s` is measurable and `a ≤ μ s`, then some measurable `t ⊆ s` has `μ t = a`.
  `MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq₀` is the same for null-measurable `s`.
* `MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq_trim`: Sierpiński's theorem inside a
  sub-σ-algebra on which the measure has no atoms.
* `MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton`: Sierpiński's theorem for a
  measurable set of finite measure, for a measure on a countably separated space with zero mass on
  every singleton.
* `MeasureTheory.NoAtoms.exists_partition_measure_eq`: a measurable set of finite measure is the
  disjoint union of `n ≠ 0` measurable sets of prescribed measures `a i` with `∑ i, a i = μ s`.
* `MeasureTheory.NoAtoms.exists_partition_measure_eq_div`: the same with `n` pieces of measure
  `μ s / n`.
* `MeasureTheory.NoAtoms.exists_partition_measure_le`: pairwise disjoint measurable sets `C i`
  whose union has finite measure are each cut into the same finite number `N` of disjoint
  measurable pieces of measure at most `η ≠ 0`.
* `MeasureTheory.NoAtoms.restrict`: the restriction of a measure without atoms to a null-measurable
  set has no atoms.
* `MeasureTheory.Measure.AbsolutelyContinuous.noAtoms`: a σ-finite measure absolutely continuous
  with respect to a σ-finite measure without atoms has no atoms.

## Implementation notes

Sierpiński's theorem is proved by greedy exhaustion: subsets of small positive measure exist by
repeated halving, and successively adding, inside `s`, a set of at least half the largest measure
still admissible produces a set whose measure is exactly the prescribed value.

For `ρ ≪ ν`, a set `s` of finite mass for both measures is not an atom of `ρ`: a `ρ`-null subset
`U` of `s` of maximal `ν`-mass leaves `s \ U` with all of `ρ s`, and splitting `s \ U` by a set of
intermediate `ν`-mass produces a `ρ`-null piece of positive `ν`-mass that could be added to `U`.

## References

* W. Sierpiński, *Sur les fonctions d'ensemble additives et continues*, Fund. Math. 3 (1922),
  240–246.
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α} {s : Set α}

namespace NoAtoms

/-- The restriction of a measure without atoms to a null-measurable set has no atoms. -/
protected theorem restrict [NoAtoms μ] (hs : NullMeasurableSet s μ) : NoAtoms (μ.restrict s) := by
  obtain ⟨t, -, ht, hts⟩ := hs.exists_measurable_subset_ae_eq
  rw [← Measure.restrict_congr_set hts]
  exact ⟨fun u hu ↦ NoAtoms.not_isAtom (μ := μ) _ (hu.inter_of_restrict ht)⟩

/-- A measurable set of positive measure has measurable subsets of arbitrarily small positive
measure. -/
private theorem exists_measurable_subset_pos_le [NoAtoms μ] (hs : MeasurableSet s)
    (hμs : 0 < μ s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ ε := by
  -- First pass to a subset of finite positive measure.
  obtain ⟨s', hs's, hs', hs'0, hs'fin⟩ : ∃ s' ⊆ s, MeasurableSet s' ∧ 0 < μ s' ∧ μ s' ≠ ∞ := by
    rcases eq_or_ne (μ s) ∞ with _ | h
    · obtain ⟨t, hts, ht, ht0, hlt⟩ := exists_measurable_subset_lt hs hμs
      exact ⟨t, hts, ht, ht0, hlt.ne_top⟩
    · exact ⟨s, subset_rfl, hs, hμs, h⟩
  -- Halving: the smaller half of a nontrivial splitting has positive measure.
  have key : ∀ n : ℕ, ∃ t ⊆ s', MeasurableSet t ∧ 0 < μ t ∧ 2 ^ n * μ t ≤ μ s' := by
    intro n
    induction n with
    | zero => exact ⟨s', subset_rfl, hs', hs'0, by simp⟩
    | succ n ih =>
      obtain ⟨t, hts, ht, ht0, hle⟩ := ih
      obtain ⟨u, hut, hu, hu0, hult⟩ := exists_measurable_subset_lt ht ht0
      have hsum : μ u + μ (t \ u) = μ t := by
        rw [measure_add_sdiff hu.nullMeasurableSet, union_eq_self_of_subset_left hut]
      have hd0 : 0 < μ (t \ u) := pos_iff_ne_zero.2 fun h ↦ hult.ne (by simpa [h] using hsum)
      have half {v : Set α} (hv : μ v + μ v ≤ μ t) : 2 ^ (n + 1) * μ v ≤ μ s' :=
        calc 2 ^ (n + 1) * μ v = 2 ^ n * (μ v + μ v) := by rw [pow_succ, mul_assoc, two_mul]
          _ ≤ 2 ^ n * μ t := by gcongr
          _ ≤ μ s' := hle
      rcases le_total (μ u) (μ (t \ u)) with h | h
      · exact ⟨u, hut.trans hts, hu, hu0, half (hsum ▸ by gcongr)⟩
      · exact ⟨t \ u, sdiff_subset.trans hts, ht.diff hu, hd0, half (hsum ▸ by gcongr)⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hs'fin
  obtain ⟨t, hts, ht, ht0, hle⟩ := key n
  refine ⟨t, hts.trans hs's, ht, ht0, ?_⟩
  have h2n : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2n' : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right h2n h2n').1 (hle.trans (hn.le.trans ?_))
  gcongr
  exact_mod_cast Nat.lt_two_pow_self.le

/-- One step of the greedy exhaustion: given `B` with `μ B ≤ a < ∞`, some measurable `F ⊆ s \ B`
with `μ B + μ F ≤ a` has at least half the measure of every such set. -/
private theorem exists_greedy_step {a : ℝ≥0∞} (ha : a ≠ ∞) {B : Set α} (hB : μ B ≤ a) :
    ∃ F ⊆ s \ B, MeasurableSet F ∧ μ B + μ F ≤ a ∧
      ∀ G ⊆ s \ B, MeasurableSet G → μ B + μ G ≤ a → μ G ≤ 2 * μ F := by
  set S := sSup {x | ∃ G ⊆ s \ B, MeasurableSet G ∧ μ B + μ G ≤ a ∧ μ G = x}
  have hle (G : Set α) (hG : G ⊆ s \ B) (hGm : MeasurableSet G) (hGa : μ B + μ G ≤ a) :
      μ G ≤ S :=
    le_sSup ⟨G, hG, hGm, hGa, rfl⟩
  rcases eq_or_ne S 0 with hS0 | hS0
  · refine ⟨∅, empty_subset _, .empty, by simpa using hB, fun G hG hGm hGa ↦ ?_⟩
    simpa [hS0] using hle G hG hGm hGa
  have hSa : S ≤ a := sSup_le fun _ ⟨G, _, _, hGa, hx⟩ ↦ hx ▸ le_add_self.trans hGa
  obtain ⟨_, ⟨F, hF, hFm, hFa, rfl⟩, hlt⟩ :=
    lt_sSup_iff.1 (ENNReal.half_lt_self hS0 (ne_top_of_le_ne_top ha hSa))
  refine ⟨F, hF, hFm, hFa, fun G hG hGm hGa ↦ (hle G hG hGm hGa).trans ?_⟩
  calc S = 2 * (S / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * μ F := by gcongr

/-- **Sierpiński's theorem.** A measure without atoms takes every value between `0` and `μ s` on
the measurable subsets of a measurable set `s`. Neither `μ s` nor `μ` need be finite. -/
theorem exists_measurable_subset_measure_eq [NoAtoms μ] (hs : MeasurableSet s) {a : ℝ≥0∞}
    (ha : a ≤ μ s) : ∃ t ⊆ s, MeasurableSet t ∧ μ t = a := by
  rcases eq_or_ne a ∞ with rfl | ha'
  · exact ⟨s, subset_rfl, hs, top_le_iff.1 ha⟩
  choose! F hFs hFm hFa hFmax using fun B (hB : μ B ≤ a) ↦ exists_greedy_step (s := s) ha' hB
  -- The greedy sequence `B (n + 1) = B n ∪ F (B n)` and its union `U`.
  let B : ℕ → Set α := fun n ↦ Nat.rec ∅ (fun _ C ↦ C ∪ F C) n
  have hBsucc (n : ℕ) : B (n + 1) = B n ∪ F (B n) := rfl
  have hBμ (n : ℕ) (h : μ (B n) ≤ a) : μ (B (n + 1)) = μ (B n) + μ (F (B n)) := by
    rw [hBsucc, measure_union (disjoint_sdiff_right.mono_right (hFs _ h)) (hFm _ h)]
  have hB (n : ℕ) : B n ⊆ s ∧ MeasurableSet (B n) ∧ μ (B n) ≤ a := by
    induction n with
    | zero => exact ⟨empty_subset _, .empty, by simp [B]⟩
    | succ n ih =>
      rw [hBμ n ih.2.2, hBsucc]
      exact ⟨union_subset ih.1 ((hFs _ ih.2.2).trans sdiff_subset), ih.2.1.union (hFm _ ih.2.2),
        hFa _ ih.2.2⟩
  have hmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [hBsucc]
    exact subset_union_left
  have hU : MeasurableSet (⋃ n, B n) := .iUnion fun n ↦ (hB n).2.1
  have hUs : ⋃ n, B n ⊆ s := iUnion_subset fun n ↦ (hB n).1
  have hUa : μ (⋃ n, B n) ≤ a := by
    rw [hmono.measure_iUnion]
    exact iSup_le fun n ↦ (hB n).2.2
  refine ⟨⋃ n, B n, hUs, hU, hUa.antisymm (not_lt.1 fun hlt ↦ ?_)⟩
  -- If `μ U < a`, a set `G ⊆ s \ U` of measure in `(0, a - μ U]` stays admissible at every step,
  -- so every `F (B n)` has measure at least `μ G / 2`, and `μ (B n)` is unbounded.
  have hsU : μ s = μ (⋃ n, B n) + μ (s \ ⋃ n, B n) := by
    rw [measure_add_sdiff hU.nullMeasurableSet, union_eq_self_of_subset_left hUs]
  have hpos : 0 < μ (s \ ⋃ n, B n) :=
    pos_iff_ne_zero.2 fun h ↦ (hlt.trans_le ha).ne (by simp [hsU, h])
  obtain ⟨G, hGs, hG, hG0, hGa⟩ :=
    exists_measurable_subset_pos_le (hs.diff hU) hpos (tsub_pos_of_lt hlt)
  have hGF (n : ℕ) : μ G ≤ 2 * μ (F (B n)) := by
    refine hFmax _ (hB n).2.2 G (hGs.trans (sdiff_subset_sdiff_right (subset_iUnion B n))) hG ?_
    calc μ (B n) + μ G ≤ μ (⋃ n, B n) + (a - μ (⋃ n, B n)) := by
          gcongr
          exact subset_iUnion B n
      _ = a := add_tsub_cancel_of_le hUa
  have hgrow (n : ℕ) : n * μ G ≤ 2 * μ (B n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hBμ n (hB n).2.2, mul_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hGF n)
  obtain ⟨n, hn⟩ :=
    ENNReal.exists_nat_mul_gt hG0.ne' (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha' : 2 * a ≠ ∞)
  exact (hn.trans_le (hgrow n)).not_ge (by gcongr; exact (hB n).2.2)

/-- **Sierpiński's theorem** for a null-measurable set `s`: a measure without atoms takes every
value between `0` and `μ s` on the measurable subsets of `s`. -/
theorem exists_measurable_subset_measure_eq₀ [NoAtoms μ] (hs : NullMeasurableSet s μ)
    {a : ℝ≥0∞} (ha : a ≤ μ s) : ∃ t ⊆ s, MeasurableSet t ∧ μ t = a := by
  obtain ⟨r, hrs, hr, hrs'⟩ := hs.exists_measurable_subset_ae_eq
  rw [← hrs'.measure_eq] at ha
  obtain ⟨t, htr, ht⟩ := exists_measurable_subset_measure_eq hr ha
  exact ⟨t, htr.trans hrs, ht⟩

/-- **Sierpiński's theorem in a sub-σ-algebra.** If a measure has no atoms on a sub-σ-algebra `b`,
then every `b`-measurable set `s` contains `b`-measurable subsets of each measure between `0` and
`μ s`. -/
theorem exists_measurable_subset_measure_eq_trim {b : MeasurableSpace α} (hb : b ≤ m0)
    [NoAtoms (μ.trim hb)] (hs : MeasurableSet[b] s) {a : ℝ≥0∞} (ha : a ≤ μ s) :
    ∃ t ⊆ s, MeasurableSet[b] t ∧ μ t = a := by
  obtain ⟨t, hts, ht, hμt⟩ := exists_measurable_subset_measure_eq (μ := μ.trim hb) hs
    (ha.trans_eq (trim_measurableSet_eq hb hs).symm)
  exact ⟨t, hts, ht, (trim_measurableSet_eq hb ht).symm.trans hμt⟩

/-- A measurable set of finite measure for a measure without atoms is the disjoint union of
`n ≠ 0` measurable sets of any prescribed measures `a i` adding up to `μ s`. -/
theorem exists_partition_measure_eq [NoAtoms μ] (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {n : ℕ} [NeZero n] (a : Fin n → ℝ≥0∞) (ha : ∑ i, a i = μ s) :
    ∃ t : Fin n → Set α, (∀ i, MeasurableSet (t i)) ∧ Pairwise (Disjoint on t) ∧
      ⋃ i, t i = s ∧ ∀ i, μ (t i) = a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction m generalizing s with
  | zero =>
    refine ⟨fun _ ↦ s, fun _ ↦ hs, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      iUnion_const s, fun i ↦ ?_⟩
    simpa [Fin.eq_zero i] using ha.symm
  | succ m ih =>
    rw [Fin.sum_univ_succ] at ha
    -- Carve off the first piece by Sierpiński's theorem and split the rest by induction.
    obtain ⟨t₀, ht₀s, ht₀, hμt₀⟩ := exists_measurable_subset_measure_eq hs (ha ▸ le_self_add)
    have ha₀ : a 0 ≠ ∞ := ne_top_of_le_ne_top hμs (ha ▸ le_self_add)
    have hrest : ∑ i : Fin (m + 1), a i.succ = μ (s \ t₀) := by
      rw [measure_sdiff ht₀s ht₀.nullMeasurableSet (hμt₀ ▸ ha₀), hμt₀, ← ha,
        ENNReal.add_sub_cancel_left ha₀]
    obtain ⟨t', ht', ht'd, ht'U, ht'μ⟩ :=
      ih (hs.diff ht₀) (ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)) _ hrest
    have hdisj (i : Fin (m + 1)) : Disjoint t₀ (t' i) :=
      disjoint_sdiff_right.mono_right (ht'U ▸ subset_iUnion t' i)
    refine ⟨Fin.cons t₀ t', Fin.cases ht₀ ht', fun i j hij ↦ ?_, ?_, Fin.cases hμt₀ ht'μ⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa [onFun] using hdisj j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa [onFun] using (hdisj i).symm
        | succ j => simpa [onFun] using ht'd (fun h ↦ hij (congrArg Fin.succ h))
    · rw [← union_sdiff_cancel ht₀s, ← ht'U]
      ext x
      simp [Fin.exists_fin_succ]

/-- A measurable set of finite measure for a measure without atoms is the disjoint union of
`n ≠ 0` measurable sets of measure `μ s / n`. -/
theorem exists_partition_measure_eq_div [NoAtoms μ] (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (n : ℕ) [NeZero n] :
    ∃ t : Fin n → Set α, (∀ i, MeasurableSet (t i)) ∧ Pairwise (Disjoint on t) ∧
      ⋃ i, t i = s ∧ ∀ i, μ (t i) = μ s / n :=
  exists_partition_measure_eq hs hμs _ <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n)]

/-- For a measure without atoms, pairwise disjoint measurable sets `C i` whose union has finite
measure are cut, for every `η ≠ 0` and some `N`, into pairwise disjoint measurable pieces
`A (i, j)`, `j : Fin N`, of measure at most `η`, with `⋃ j, A (i, j) = C i`. -/
theorem exists_partition_measure_le [NoAtoms μ] {ι : Type*} {C : ι → Set α}
    (hC : ∀ i, MeasurableSet (C i)) (hCd : Pairwise (Disjoint on C)) (hμC : μ (⋃ i, C i) ≠ ∞)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (N : ℕ) (A : ι × Fin N → Set α), (∀ p, MeasurableSet (A p)) ∧
      Pairwise (Disjoint on A) ∧ (∀ i, ⋃ j, A (i, j) = C i) ∧ ∀ p, μ (A p) ≤ η := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hη hμC
  have : NeZero N := ⟨by rintro rfl; simp at hN⟩
  choose A hAm hAd hAU hAμ using fun i ↦ exists_partition_measure_eq_div (hC i)
    (ne_top_of_le_ne_top hμC (measure_mono (subset_iUnion C i))) N
  have hsub (p : ι × Fin N) : A p.1 p.2 ⊆ C p.1 := hAU p.1 ▸ subset_iUnion (A p.1) p.2
  refine ⟨N, fun p ↦ A p.1 p.2, fun p ↦ hAm p.1 p.2, ?_, hAU, fun p ↦ ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      exact hAd i fun hj ↦ hne (by simp_all)
    · exact (hCd hi).mono (hsub _) (hsub _)
  · rw [hAμ p.1 p.2]
    exact (ENNReal.div_le_div_right (measure_mono (subset_iUnion C p.1)) _).trans
      (ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hN.le))

end NoAtoms

namespace Measure

variable (μ) in
/-- **Sierpiński's theorem.** A measure on a countably separated measurable space with zero mass
on every singleton takes every value between `0` and `μ s` on measurable subsets of a measurable
set `s` of finite measure. -/
theorem exists_subset_measure_eq_of_nullSingleton [MeasurableSpace.CountablySeparated α]
    [NullSingletonClass μ] (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {a : ℝ≥0∞} (ha : a ≤ μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ μ t = a := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  have : NoAtoms (μ.restrict s) :=
    ⟨fun t ↦ not_isAtom_of_nullSingletonClass_of_measure_ne_top (measure_ne_top _ t)⟩
  obtain ⟨t, hts, ht, hμt⟩ := NoAtoms.exists_measurable_subset_measure_eq (μ := μ.restrict s) hs
    (ha.trans_eq (restrict_apply_self μ s).symm)
  exact ⟨t, hts, ht, by rwa [restrict_eq_self μ hts] at hμt⟩

/-- **Absolute continuity with respect to a measure without atoms excludes atoms of finite
mass.** If `ρ ≪ ν`, `ν` has no atoms and `s` has finite mass for both measures, then `s` is not an
atom of `ρ`. -/
theorem AbsolutelyContinuous.not_isAtom {ρ ν : Measure α} [NoAtoms ν] (h : ρ ≪ ν)
    (hρs : ρ s ≠ ∞) (hνs : ν s ≠ ∞) : ¬ ρ.IsAtom s := by
  intro hs
  -- Choose a `ρ`-null measurable `U ⊆ s` of maximal `ν`-mass.
  set S : Set ℝ≥0∞ := {x | ∃ u ⊆ s, MeasurableSet u ∧ ρ u = 0 ∧ ν u = x}
  obtain ⟨x, -, hx, hxS⟩ :=
    exists_seq_tendsto_sSup (S := S) ⟨0, ∅, empty_subset s, .empty, measure_empty, measure_empty⟩
      (OrderTop.bddAbove S)
  choose u hus hu hρu hνu using hxS
  set U := ⋃ n, u n
  have hUs : U ⊆ s := iUnion_subset hus
  have hU : MeasurableSet U := .iUnion hu
  have hρU : ρ U = 0 := measure_iUnion_null hρu
  have hνU : ν U = sSup S := le_antisymm (le_sSup ⟨U, hUs, hU, hρU, rfl⟩)
    (le_of_tendsto' hx fun n ↦ hνu n ▸ measure_mono (subset_iUnion u n))
  -- No `ρ`-null measurable piece of `s \ U` has positive `ν`-mass.
  have hmax (v : Set α) (hv : v ⊆ s \ U) (hvm : MeasurableSet v) (hρv : ρ v = 0) : ν v = 0 := by
    have hle : ν (U ∪ v) ≤ ν U := hνU ▸ le_sSup
      ⟨U ∪ v, union_subset hUs (hv.trans sdiff_subset), hU.union hvm, measure_union_null hρU hρv,
        rfl⟩
    rw [measure_union (disjoint_sdiff_right.mono_right hv) hvm] at hle
    exact nonpos_iff_eq_zero.1 <| (ENNReal.add_le_add_iff_left
      (ne_top_of_le_ne_top hνs (measure_mono hUs))).1 (hle.trans_eq (add_zero _).symm)
  -- Split `s \ U`, which carries all of `ρ s`, by a set `w` of intermediate `ν`-mass.
  have hsU : MeasurableSet (s \ U) := hs.measurableSet.diff hU
  have hρsU : ρ (s \ U) = ρ s := measure_sdiff_null hρU
  obtain ⟨w, hw, hwm, hνw, hνw'⟩ := NoAtoms.exists_measurable_subset_lt hsU
    (pos_iff_ne_zero.2 fun h0 ↦ hs.pos.ne' (hρsU ▸ h h0))
  rcases hs.measure_eq_zero_or_eq' w (hw.trans sdiff_subset) hwm with hρw | hρw
  · exact hνw.ne' (hmax w hw hwm hρw)
  · refine (tsub_pos_of_lt hνw').ne' ?_
    rw [← measure_sdiff hw hwm.nullMeasurableSet (ne_top_of_lt hνw')]
    refine hmax _ sdiff_subset (hsU.diff hwm) ?_
    rw [measure_sdiff hw hwm.nullMeasurableSet (hρw ▸ hρs), hρsU, hρw, tsub_self]

/-- **A σ-finite measure absolutely continuous with respect to a σ-finite measure without atoms
has no atoms.** The σ-finiteness of `ρ` cannot be dropped: `∞ • ν` gives every set mass `0` or
`∞`, so every set of positive mass is one of its atoms. -/
theorem AbsolutelyContinuous.noAtoms {ρ ν : Measure α} [SigmaFinite ρ] [SigmaFinite ν]
    [NoAtoms ν] (h : ρ ≪ ν) : NoAtoms ρ := by
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, ρ (s ∩ spanningSets ν n) ≠ 0 := by
    by_contra! H
    exact hs.measure_ne_zero <| measure_mono_null
      (by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]) (measure_iUnion_null H)
  exact h.not_isAtom (ne_top_of_le_ne_top hs.measure_ne_top (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top (measure_spanningSets_lt_top ν n).ne (measure_mono inter_subset_right))
    (hs.of_subset inter_subset_left (hs.measurableSet.inter (measurableSet_spanningSets ν n)) hn)

end Measure

end MeasureTheory
