/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Stieltjes measures on linear orders with gaps

Mathlib's Stieltjes measure `StieltjesFunction.measure` of a monotone right-continuous function
`f : R → ℝ` gives mass `f b - f a` to every interval `(a, b]`, but it is only constructed when `R`
is densely ordered. This file constructs it on every linear order `R` with the order topology,
compact closed intervals, a second-countable topology and its Borel σ-algebra, for instance `ℕ`,
`ℤ`, a finite chain, `ℝ≥0` or a closed interval of `ℝ`. Such an `R` may have gaps: a point `b`
covering a point `a` (`a ⋖ b`). The measure then has an atom at `b` of mass `f b - f a`, since
`(a, b] = {b}`, while the left limit of `f` at `b` is `f b`. So the formulas of Mathlib which use
`Function.leftLim` (`StieltjesFunction.measure_singleton`, `measure_Icc`, `measure_Ioo`, ...) do
not hold here, and the measure is described instead by its values on the intervals `(a, b]`.

## Main definitions and results

* `StieltjesFunction.outer_Ioc'`: the outer measure `f.outer` of Mathlib gives mass `f b - f a` to
  `(a, b]`, without density.
* `StieltjesFunction.toMeasure f`: the Stieltjes measure of `f`, the Carathéodory measure of
  `f.outer`.
* `StieltjesFunction.toMeasure_Ioc`, `toMeasure_singleton_of_covBy` (the atom `f b - f a` at `b`
  when `a ⋖ b`), `toMeasure_singleton_of_forall_not_covBy` (the atom `f a - Function.leftLim f a`
  at a point without predecessor), `toMeasure_botSet`.
* `StieltjesFunction.eq_toMeasure_of_measure_Ioc`: the Stieltjes measure is the only measure with
  these masses on the intervals `(a, b]` which gives no mass to a bottom element.
* `StieltjesFunction.toMeasure_eq_measure`: on a densely ordered index, `f.toMeasure` is Mathlib's
  `StieltjesFunction.measure`.
* `TauCeti.stieltjesMeasureOfMono f`: the Stieltjes measure of a function `f : R → ℝ`, defined
  without a proof that `f` is monotone and right-continuous (it is `0` otherwise), so that it
  applies directly to the paths of a process. Its API: masses of `(a, b]`, `Iic b`, `Ioi a` and of
  the whole index, uniqueness, finiteness, and the behaviour under sums, positive multiples and
  constant shifts.

The name `StieltjesFunction.toMeasure` differs from Mathlib's `StieltjesFunction.measure`, which
assumes `DenselyOrdered`, and the outer measure lemmas carry a prime where Mathlib's version of the
same statement assumes `DenselyOrdered`.

## Implementation

The construction is Mathlib's, and only the proof of `outer_Ioc'` changes. Let `(a, b]` be covered
by countably many sets, each contained in an interval `(p, q]` of nearly the same length. Mathlib
uses right-continuity to shrink `(a, b]` to a compact `[a', b]` and to enlarge each `(p, q]` to an
open `(p, q')`. Without density, this is replaced at the points isolated on their right: if `a`
has a successor `u`, then `(a, b] = [u, b]` is already compact, and if `q` has a successor `r` or
is a top element, then `(p, q]` is already open (it is `(p, r)` in the first case). Compactness
then reduces to finitely many sets, where subadditivity is proved by induction.

## Provenance

Adapted from Mathlib's `Mathlib/MeasureTheory/Measure/Stieltjes.lean` (Copyright (c) 2021 Sébastien
Gouëzel; authors Johannes Hölzl, Yury Kudryashov, Sébastien Gouëzel), as changed by Rémy Degenne
in commit `e8b8be42accc1531903ec603f41f6e39dce12083` of the branch `RD_stieltjesGaps` of his
Mathlib fork (https://github.com/RemyDegenne/mathlib4), Apache 2.0, Copyright (c) 2026 Rémy
Degenne: the covering lemmas, `outer_Ioc'` without density, `toMeasure_singleton_of_covBy`,
`toMeasure_singleton_of_forall_not_covBy`, `eq_toMeasure_of_measure_Ioc` and the density-free
proofs of `toMeasure_Iic`, `toMeasure_Ioi` and of local finiteness.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VI.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory Order
open scoped ENNReal NNReal Topology

open ENNReal (ofReal)

namespace StieltjesFunction

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] (f : StieltjesFunction R)

/-! ### The outer measure of intervals -/

/-- If `(a, b]` is covered by finitely many sets `U i`, each contained in an interval `(c i, d i]`,
then `f b - f a ≤ ∑ f (d i) - f (c i)`. -/
theorem length_subadditive_Ioc_of_finset {ι : Type*} {a b : R} {c d : ι → R} {U : ι → Set R}
    {s : Finset ι} (hU : ∀ i, U i ⊆ Ioc (c i) (d i)) (ss : Ioc a b ⊆ ⋃ i ∈ s, U i) :
    ofReal (f b - f a) ≤ ∑ i ∈ s, ofReal (f (d i) - f (c i)) := by
  classical
  induction s using Finset.strongInduction generalizing b with | H s IH => ?_
  rcases le_or_gt b a with ab | ab
  · rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (f.mono ab))]
    exact zero_le
  obtain ⟨i, is, hbi⟩ : ∃ i ∈ s, b ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using ss ⟨ab, le_rfl⟩
  have hb := hU i hbi
  rw [← Finset.insert_erase is, Finset.sum_insert (Finset.notMem_erase _ _)]
  calc ofReal (f b - f a) ≤ ofReal (f (d i) - f (c i) + (f (c i) - f a)) :=
        ENNReal.ofReal_le_ofReal (by linarith [f.mono hb.2])
    _ ≤ ofReal (f (d i) - f (c i)) + ofReal (f (c i) - f a) := ENNReal.ofReal_add_le
    _ ≤ ofReal (f (d i) - f (c i)) + ∑ j ∈ s.erase i, ofReal (f (d j) - f (c j)) := by
      gcongr
      refine IH _ (Finset.erase_ssubset is) fun x hx ↦ ?_
      -- the points of `(a, c i]` are covered by the sets `U j` with `j ≠ i`
      obtain ⟨j, js, hxj⟩ : ∃ j ∈ s, x ∈ U j := by
        simpa only [mem_iUnion, exists_prop] using ss ⟨hx.1, hx.2.trans hb.1.le⟩
      have hji : j ≠ i := by
        rintro rfl
        exact absurd (hU j hxj).1 (not_lt.2 hx.2)
      exact mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, js⟩, hxj⟩

/-- If `(a, b]` is contained in a compact set covered by open sets `U i`, each contained in an
interval `(c i, d i]`, then `f b - f a ≤ ∑ f (d i) - f (c i)`. -/
theorem length_subadditive_Ioc_of_isCompact {ι : Type*} {a b : R} {c d : ι → R} {U : ι → Set R}
    {K : Set R} (hK : IsCompact K) (habK : Ioc a b ⊆ K) (hU_open : ∀ i, IsOpen (U i))
    (hU : ∀ i, U i ⊆ Ioc (c i) (d i)) (hKU : K ⊆ ⋃ i, U i) :
    ofReal (f b - f a) ≤ ∑' i, ofReal (f (d i) - f (c i)) := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hKU
  exact (length_subadditive_Ioc_of_finset f hU (habK.trans hs)).trans (sum_le_tsum s)

variable [OrderTopology R]

/-- An interval `(p, q]` is contained in an open set `U ⊆ (p, q']` with `f q' - f p` below any
given bound above `f q - f p`. If `q` is a top element or has a successor, then `(p, q]` is
itself open; otherwise this follows from the right-continuity of `f` at `q`. -/
private lemma exists_isOpen_Ioc_subset (p q : R) {c : ℝ≥0∞} (hc : ofReal (f q - f p) < c) :
    ∃ q' U, IsOpen U ∧ Ioc p q ⊆ U ∧ U ⊆ Ioc p q' ∧ ofReal (f q' - f p) < c := by
  rcases eq_or_neBot (𝓝[>] q) with hq | hq
  · refine ⟨q, Ioc p q, ?_, subset_rfl, subset_rfl, hc⟩
    rcases nhdsGT_eq_bot_iff.1 hq with htq | ⟨r, hqr⟩
    · have h_eq : Ioc p q = Iotop p q := by simp [Iotop, htq]
      rw [h_eq]
      exact isOpen_Iotop p q
    · rw [← Ioi_inter_Iic, ← hqr.Iio_eq, Ioi_inter_Iio]
      exact isOpen_Ioo
  · have : ContinuousWithinAt (fun r ↦ ofReal (f r - f p)) (Ioi q) q :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (((f.right_continuous q).mono Ioi_subset_Ici_self).sub continuousWithinAt_const)
    obtain ⟨q', hq', qq'⟩ := (((tendsto_order.1 this).2 _ hc).and self_mem_nhdsWithin).exists
    exact ⟨q', Ioo p q', isOpen_Ioo, Ioc_subset_Ioo_right qq', Ioo_subset_Ioc_self, hq'⟩

section CompactIcc

variable [CompactIccSpace R]

/-- A nonempty interval `(a, b]` contains a compact set containing an interval `(a', b]` with
`f a' - f a` below any given positive bound. If `a` has a successor `u`, then `(a, b] = [u, b]` is
itself compact; otherwise this follows from the right-continuity of `f` at `a`. -/
private lemma exists_isCompact_subset_Ioc {a b : R} (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' K, IsCompact K ∧ Ioc a' b ⊆ K ∧ K ⊆ Ioc a b ∧ f a' - f a < δ := by
  have B : f a - f a < δ := by rwa [sub_self]
  rcases eq_or_neBot (𝓝[>] a) with ha | ha
  · obtain ⟨u, hau⟩ : ∃ u, a ⋖ u :=
      (nhdsGT_eq_bot_iff.1 ha).resolve_left fun h ↦ absurd hab (not_lt.2 (h b))
    refine ⟨a, Ioc a b, ?_, subset_rfl, subset_rfl, B⟩
    rw [← Ioi_inter_Iic, hau.Ioi_eq, Ici_inter_Iic]
    exact isCompact_Icc
  · have A : ContinuousWithinAt (fun r ↦ f r - f a) (Ioi a) a :=
      ((f.right_continuous a).mono Ioi_subset_Ici_self).sub continuousWithinAt_const
    obtain ⟨a', ha', aa'⟩ := (((tendsto_order.1 A).2 _ B).and self_mem_nhdsWithin).exists
    exact ⟨a', Icc a' b, isCompact_Icc, Ioc_subset_Icc_self,
      fun x hx ↦ ⟨aa'.trans_le hx.1, hx.2⟩, ha'⟩

/-- The Stieltjes outer measure of `f` gives mass `f b - f a` to the interval `(a, b]`. Unlike
Mathlib's `StieltjesFunction.outer_Ioc`, the order need not be densely ordered. -/
@[simp]
theorem outer_Ioc' (a b : R) : f.outer (Ioc a b) = ofReal (f b - f a) := by
  /- It suffices to show that, if `(a, b]` is covered by sets `s i`, then `f b - f a` is bounded
    by `∑ f.length (s i) + ε`. We reduce to a compact set covered by open sets, to apply
    `length_subadditive_Ioc_of_isCompact`: a compact `K` with `(a', b] ⊆ K ⊆ (a, b]` and
    `f a' - f a ≤ ε / 2`, and open sets `U i ⊇ K ∩ s i` inside intervals `(p i, q i]` whose
    `f`-length is within `ε' i` of that of `s i`, where `∑ ε' i ≤ ε / 2`. -/
  refine le_antisymm ?_ ?_
  · rw [← f.length_Ioc]
    apply f.outer_le_length
  rcases le_or_gt b a with hab | hab
  · have : ofReal (f b - f a) = 0 := by simpa using f.mono hab
    simp [this]
  refine le_iInf₂ fun s hs ↦ ENNReal.le_of_forall_pos_le_add fun ε εpos h ↦ ?_
  let δ := ε / 2
  have δpos : 0 < (δ : ℝ≥0∞) := by simpa [δ] using εpos.ne'
  rcases ENNReal.exists_pos_sum_of_countable δpos.ne' ℕ with ⟨ε', ε'0, hε⟩
  obtain ⟨a', K, hK, ha'K, hKab, ha'⟩ :=
    exists_isCompact_subset_Ioc f hab (δ := δ) (by simpa [δ] using εpos)
  have : Nonempty R := ⟨a⟩
  have : ∀ i, ∃ p : R × R, ∃ U : Set R, IsOpen U ∧ K ∩ s i ⊆ U ∧ U ⊆ Ioc p.1 p.2 ∧
      (ofReal (f p.2 - f p.1) : ℝ≥0∞) < f.length (s i) + ε' i := by
    intro i
    have hl :=
      ENNReal.lt_add_right ((le_tsum _ i).trans_lt h).ne (ENNReal.coe_ne_zero.2 (ε'0 i).ne')
    conv at hl => lhs; rw [f.length_eq]
    simp only [iInf_lt_iff, exists_prop] at hl
    rcases hl with ⟨p, q, spq, hq⟩
    obtain ⟨q', U, hU, hqU, hUq', hq'⟩ := exists_isOpen_Ioc_subset f p q hq
    exact ⟨(p, q'), U, hU, fun x hx ↦ hqU (spq ⟨hx.2, notMem_botSet_of_lt (hKab hx.1).1⟩), hUq',
      hq'⟩
  choose g U hU_open hKU hUg hg using this
  have hKU' : K ⊆ ⋃ i, U i := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs (hKab hx))
    exact mem_iUnion.2 ⟨i, hKU i ⟨hx, hi⟩⟩
  calc
    ofReal (f b - f a) = ofReal (f b - f a' + (f a' - f a)) := by rw [sub_add_sub_cancel]
    _ ≤ ofReal (f b - f a') + ofReal (f a' - f a) := ENNReal.ofReal_add_le
    _ ≤ ∑' i, ofReal (f (g i).2 - f (g i).1) + ofReal δ :=
      add_le_add (length_subadditive_Ioc_of_isCompact f hK ha'K hU_open hUg hKU')
        (ENNReal.ofReal_le_ofReal ha'.le)
    _ ≤ ∑' i, (f.length (s i) + ε' i) + δ :=
      add_le_add (tsum_le_tsum fun i ↦ (hg i).le)
        (by simp only [ENNReal.ofReal_coe_nnreal, le_rfl])
    _ = ∑' i, f.length (s i) + ∑' i, (ε' i : ℝ≥0∞) + δ := by rw [tsum_add]
    _ ≤ ∑' i, f.length (s i) + δ + δ := add_le_add (add_le_add le_rfl hε.le) le_rfl
    _ = ∑' i : ℕ, f.length (s i) + ε := by simp [δ, add_assoc, ENNReal.add_halves]

/-- The Stieltjes outer measure of `f` is equal to its trim: every set has a measurable superset of
the same outer measure. Unlike Mathlib's `StieltjesFunction.outer_trim`, the order need not be
densely ordered. -/
theorem outer_trim' [MeasurableSpace R] [BorelSpace R] : f.outer.trim = f.outer := by
  refine le_antisymm (fun s ↦ ?_) (OuterMeasure.le_trim _)
  rw [OuterMeasure.trim_eq_iInf]
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ENNReal.le_of_forall_pos_le_add fun ε ε0 h ↦ ?_
  rcases ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.2 ε0).ne' ℕ with ⟨ε', ε'0, hε⟩
  grw [← hε]
  rw [← tsum_add]
  choose g hg using
    show ∀ i, ∃ s, t i ⊆ s ∧ MeasurableSet s ∧ f.outer s ≤ f.length (t i) + ofReal (ε' i) by
      intro i
      rcases isEmpty_or_nonempty R with hR | hR
      · exact ⟨∅, by simp, MeasurableSet.empty, by simp⟩
      have hl :=
        ENNReal.lt_add_right ((le_tsum _ i).trans_lt h).ne (ENNReal.coe_pos.2 (ε'0 i)).ne'
      conv at hl => lhs; rw [f.length_eq]
      simp only [iInf_lt_iff] at hl
      rcases hl with ⟨a, b, h₁, h₂⟩
      rw [← outer_Ioc' f] at h₂
      rw [sdiff_subset_iff] at h₁
      refine ⟨_, h₁, measurableSet_botSet.union measurableSet_Ioc, le_of_lt ?_⟩
      calc f.outer (botSet ∪ Ioc a b)
          ≤ f.outer botSet + f.outer (Ioc a b) := measure_union_le _ _
        _ ≤ f.length botSet + f.outer (Ioc a b) := by gcongr; apply f.outer_le_length
        _ = f.outer (Ioc a b) := by
          rw [← f.length_sdiff_botSet, Set.sdiff_self, f.length_empty, zero_add]
        _ < f.length (t i) + ofReal ↑(ε' i) := by simpa using h₂
  simp only [ENNReal.ofReal_coe_nnreal] at hg
  refine iInf_le_of_le (⋃ i, g i) <| iInf_le_of_le (ht.trans <| iUnion_mono fun i ↦ (hg i).1) <|
    iInf_le_of_le (MeasurableSet.iUnion fun i ↦ (hg i).2.1) ?_
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ (hg i).2.2)

end CompactIcc

/-! ### The Stieltjes measure -/

variable [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

/-- The Stieltjes measure of `f`, giving mass `f b - f a` to the interval `(a, b]`
(`StieltjesFunction.toMeasure_Ioc`) and no mass to a bottom element. It is the Carathéodory
measure of the Stieltjes outer measure `f.outer`, as Mathlib's `StieltjesFunction.measure`, but the
order need not be densely ordered: a point `b` covering a point `a` has mass `f b - f a`. -/
def toMeasure : Measure R :=
  f.outer.toMeasure (BorelSpace.measurable_eq.trans_le f.borel_le_measurable)

/-- The Stieltjes measure of `f` gives no mass to a bottom element. -/
@[simp]
theorem toMeasure_botSet : f.toMeasure botSet = 0 := by
  rw [toMeasure, toMeasure_apply _ _ measurableSet_botSet]
  refine le_antisymm ((f.outer_le_length _).trans ?_) zero_le
  rw [← f.length_sdiff_botSet, Set.sdiff_self, f.length_empty]

/-- At a point `a` which is not minimal and has no predecessor, the mass of `{a}` under any measure
is the limit of the masses of the intervals `(u n, a]`, along a strictly increasing sequence `u`
converging to `a`. -/
private lemma exists_seq_tendsto_measure_singleton {a : R} (ha : IsSuccLimit a) :
    ∃ u : ℕ → R, (∀ n, u n < a) ∧ Tendsto u atTop (𝓝 a) ∧ ∀ ν : Measure R,
      ν (Ioc (u 0) a) ≠ ∞ → Tendsto (fun n ↦ ν (Ioc (u n) a)) atTop (𝓝 (ν {a})) := by
  obtain ⟨b, hb⟩ := not_isMin_iff.1 ha.not_isMin
  obtain ⟨u, u_mono, u_lt_a, u_lim, -⟩ :=
    ha.isLUB_Iio.exists_seq_strictMono_tendsto_of_notMem (lt_irrefl a) ⟨b, hb⟩
  have A : {a} = ⋂ n, Ioc (u n) a := by
    refine Subset.antisymm (fun x hx ↦ by simp [mem_singleton_iff.1 hx, u_lt_a]) fun x hx ↦ ?_
    replace hx : ∀ i, u i < x ∧ x ≤ a := by simpa using hx
    have : a ≤ x := le_of_tendsto' u_lim fun n ↦ (hx n).1.le
    simp [le_antisymm this (hx 0).2]
  refine ⟨u, u_lt_a, u_lim, fun ν hν ↦ ?_⟩
  rw [A]
  exact tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_Ioc)
    (fun m n hmn ↦ Ioc_subset_Ioc_left (u_mono.monotone hmn)) ⟨0, hν⟩

variable [CompactIccSpace R]

/-- The outer measure of the Stieltjes measure of `f` is the Stieltjes outer measure `f.outer`. -/
theorem toMeasure_toOuterMeasure : f.toMeasure.toOuterMeasure = f.outer := by
  rw [toMeasure, MeasureTheory.toMeasure_toOuterMeasure, outer_trim']

/-- The Stieltjes measure of `f` gives mass `f b - f a` to the interval `(a, b]`. -/
@[simp]
theorem toMeasure_Ioc (a b : R) :
    f.toMeasure (Ioc a b) = ofReal (f b - f a) := by
  rw [toMeasure, toMeasure_apply _ _ measurableSet_Ioc, outer_Ioc']

/-- The mass of a point `b` with a predecessor `a` is `f b - f a`. -/
theorem toMeasure_singleton_of_covBy {a b : R} (hab : a ⋖ b) :
    f.toMeasure {b} = ofReal (f b - f a) := by
  rw [← toMeasure_Ioc, ← Ioi_inter_Iic, hab.Ioi_eq, Ici_inter_Iic, Icc_self]

/-- The mass of a point `a` without predecessor is the jump `f a - leftLim f a` of `f` at `a`. -/
theorem toMeasure_singleton_of_forall_not_covBy {a : R} (ha' : ∀ b, ¬ b ⋖ a) :
    f.toMeasure {a} = ofReal (f a - leftLim f a) := by
  by_cases ha : IsBot a
  · rw [← botSet_eq_singleton_of_isBot ha, toMeasure_botSet, leftLim_eq_of_isBot ha, sub_self,
      ENNReal.ofReal_zero]
  obtain ⟨u, u_lt_a, u_lim, h_lim⟩ :=
    exists_seq_tendsto_measure_singleton (a := a) ⟨fun h ↦ ha h.isBot, ha'⟩
  refine tendsto_nhds_unique (h_lim _ (by simp)) ?_
  simp only [toMeasure_Ioc]
  have : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (leftLim f a)) :=
    (f.mono.tendsto_leftLim a).comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      u_lim (Eventually.of_forall u_lt_a)
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub this)

/-- The Stieltjes measure of `f` is finite on compact sets. -/
instance : IsLocallyFiniteMeasure f.toMeasure := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨b, c, -, h, -⟩ : ∃ b c, x ∈ Icc b c ∧ Icc b c ∈ 𝓝 x ∧ Icc b c ⊆ univ :=
    exists_Icc_mem_subset_of_mem_nhds (by simp)
  refine ⟨Icc b c, h, ?_⟩
  -- the mass of `{b}` is finite: `b` is a bottom element, or `{b} ⊆ (d, b]` for some `d < b`
  have hb : f.toMeasure {b} < ∞ := by
    by_cases hb : IsBot b
    · simp [← botSet_eq_singleton_of_isBot hb]
    obtain ⟨d, hd⟩ : ∃ d, d < b := by simpa only [IsBot, not_forall, not_le] using hb
    exact (measure_mono (singleton_subset_iff.2 (show b ∈ Ioc d b from ⟨hd, le_rfl⟩))).trans_lt
      (by simp)
  calc f.toMeasure (Icc b c)
      ≤ f.toMeasure ({b} ∪ Ioc b c) :=
        measure_mono fun y hy ↦ hy.1.eq_or_lt.elim (fun h ↦ .inl h.symm) fun h ↦ .inr ⟨h, hy.2⟩
    _ ≤ f.toMeasure {b} + f.toMeasure (Ioc b c) :=
        measure_union_le _ _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hb, by simp⟩

/-- A measure which gives mass `f b - f a` to each interval `(a, b]` and no mass to `botSet` is
the Stieltjes measure of `f`. -/
theorem eq_toMeasure_of_measure_Ioc {μ : Measure R}
    (hμ : ∀ a b, a < b → μ (Ioc a b) = ofReal (f b - f a)) (hbot : μ botSet = 0) :
    μ = f.toMeasure := by
  replace hμ (a b : R) (hab : a ≤ b) : μ (Ioc a b) = ofReal (f b - f a) :=
    hab.eq_or_lt.elim (fun h ↦ by simp [h]) (hμ a b)
  refine (Measure.ext_of_Icc f.toMeasure μ fun a b hab ↦ ?_).symm
  have hd : Disjoint {a} (Ioc a b) := disjoint_singleton_left.2 fun h ↦ lt_irrefl a h.1
  rw [← insert_left_Ioc hab, insert_eq, measure_union hd measurableSet_Ioc,
    measure_union hd measurableSet_Ioc, toMeasure_Ioc, hμ a b hab]
  congr 1
  -- the masses of `{a}` coincide: `a` is a bottom element, has a predecessor, or neither
  by_cases ha : IsBot a
  · rw [← botSet_eq_singleton_of_isBot ha, toMeasure_botSet, hbot]
  by_cases ha' : ∃ p, p ⋖ a
  · obtain ⟨p, hp⟩ := ha'
    rw [toMeasure_singleton_of_covBy f hp, ← hμ p a hp.le, ← Ioi_inter_Iic, hp.Ioi_eq,
      Ici_inter_Iic, Icc_self]
  obtain ⟨u, u_lt_a, -, h_lim⟩ :=
    exists_seq_tendsto_measure_singleton (a := a) ⟨fun h ↦ ha h.isBot, fun b hb ↦ ha' ⟨b, hb⟩⟩
  refine tendsto_nhds_unique (h_lim _ (by simp))
    ((h_lim μ (by simp [hμ _ _ (u_lt_a 0).le])).congr fun n ↦ ?_)
  rw [hμ _ _ (u_lt_a n).le, toMeasure_Ioc]

/-- On a densely ordered index, the Stieltjes measure of `f` is Mathlib's
`StieltjesFunction.measure`. -/
theorem toMeasure_eq_measure [DenselyOrdered R] : f.toMeasure = f.measure :=
  (eq_toMeasure_of_measure_Ioc f (fun a b _ ↦ f.measure_Ioc a b) f.measure_botSet).symm

/-- The Stieltjes measure of `f` gives mass `f x - l` to `(-∞, x]` if `f` tends to `l` at `-∞`. -/
theorem toMeasure_Iic {l : ℝ} (hf : Tendsto f atBot (𝓝 l)) (x : R) :
    f.toMeasure (Iic x) = ofReal (f x - l) := by
  have : Nonempty R := ⟨x⟩
  cases botOrderOrNoBotOrder R
  · have h_eq : Iic x = {⊥} ∪ Ioc ⊥ x := by
      rw [singleton_union, insert_left_Ioc bot_le]
      simp
    rw [atBot_eq_pure_of_isBot isBot_bot] at hf
    rw [h_eq, measure_union (by simp) measurableSet_Ioc,
      ← botSet_eq_singleton_of_isBot isBot_bot, toMeasure_botSet, zero_add, toMeasure_Ioc,
      tendsto_nhds_unique hf (tendsto_pure_nhds f ⊥)]
  have : NoMinOrder R := NoBotOrder.to_noMinOrder R
  exact tendsto_nhds_unique_of_forall (tendsto_measure_Ioc_atBot _ _)
    (ENNReal.tendsto_ofReal (Tendsto.const_sub _ hf)) (by simp)

/-- The Stieltjes measure of `f` gives mass `l - f x` to `(x, ∞)` if `f` tends to `l` at `∞`. -/
theorem toMeasure_Ioi {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) (x : R) :
    f.toMeasure (Ioi x) = ofReal (l - f x) := by
  have : Nonempty R := ⟨x⟩
  cases topOrderOrNoTopOrder R
  · rw [atTop_eq_pure_of_isTop isTop_top] at hf
    rw [← Ioc_top, toMeasure_Ioc, tendsto_nhds_unique hf (tendsto_pure_nhds f ⊤)]
  have : NoMaxOrder R := NoTopOrder.to_noMaxOrder R
  have h_lim : Tendsto (fun y ↦ f.toMeasure (Ioc x y)) atTop
      (𝓝 (f.toMeasure (Ioi x))) := by
    rw [← iUnion_Ioc_right]
    exact tendsto_measure_iUnion_atTop (antitone_const.Ioc monotone_id)
  exact tendsto_nhds_unique_of_forall h_lim
    (ENNReal.tendsto_ofReal (Tendsto.sub_const hf _)) (by simp)

/-- The total mass of the Stieltjes measure of `f` is `u - l` if `f` tends to `l` at `-∞` and to
`u` at `∞`. -/
theorem toMeasure_univ [Nonempty R] {l u : ℝ} (hfl : Tendsto f atBot (𝓝 l))
    (hfu : Tendsto f atTop (𝓝 u)) :
    f.toMeasure univ = ofReal (u - l) :=
  tendsto_nhds_unique_of_forall (tendsto_measure_Iic_atTop _)
    (ENNReal.tendsto_ofReal (Tendsto.sub_const hfu _)) (by simp [toMeasure_Iic f hfl])

/-- The Stieltjes measure of `f` is finite if `f` has finite limits at `-∞` and `∞`. -/
theorem isFiniteMeasure_toMeasure {l u : ℝ} (hfl : Tendsto f atBot (𝓝 l))
    (hfu : Tendsto f atTop (𝓝 u)) :
    IsFiniteMeasure f.toMeasure := by
  constructor
  cases isEmpty_or_nonempty R
  · simp [eq_empty_of_isEmpty]
  · simp [toMeasure_univ f hfl hfu]

/-- The Stieltjes measure of a bounded Stieltjes function `f` is finite. -/
theorem isFiniteMeasure_toMeasure_of_forall_abs_le {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    IsFiniteMeasure f.toMeasure := by
  cases isEmpty_or_nonempty R
  · exact ⟨by simp [eq_empty_of_isEmpty]⟩
  obtain ⟨u, hu⟩ : ∃ u, Tendsto f atTop (𝓝 u) := by
    rcases tendsto_atTop_of_monotone f.mono with H | H
    · obtain ⟨x, hx⟩ : ∃ x, C + 1 ≤ f x := (tendsto_atTop.1 H (C + 1)).exists
      grind
    exact H
  obtain ⟨l, hl⟩ : ∃ l, Tendsto f atBot (𝓝 l) := by
    rcases tendsto_atBot_of_monotone f.mono with H | H
    · obtain ⟨x, hx⟩ : ∃ x, f x ≤ - C - 1 := (tendsto_atBot.1 H (-C - 1)).exists
      grind
    exact H
  exact isFiniteMeasure_toMeasure f hl hu

/-- The Stieltjes measure of `f` is a probability measure if `f` tends to `0` at `-∞` and to `1`
at `∞`. -/
theorem isProbabilityMeasure_toMeasure [Nonempty R] (hf_bot : Tendsto f atBot (𝓝 0))
    (hf_top : Tendsto f atTop (𝓝 1)) :
    IsProbabilityMeasure f.toMeasure :=
  ⟨by simp [toMeasure_univ f hf_bot hf_top]⟩

/-- Two Stieltjes functions with the same Stieltjes measure and the same limit at `-∞` are
equal. -/
theorem eq_of_toMeasure_of_tendsto_atBot (g : StieltjesFunction R) {l : ℝ}
    (hfg : f.toMeasure = g.toMeasure)
    (hfl : Tendsto f atBot (𝓝 l)) (hgl : Tendsto g atBot (𝓝 l)) :
    f = g := by
  ext x
  have hf := toMeasure_Iic f hfl x
  rw [hfg, toMeasure_Iic g hgl x, ENNReal.ofReal_eq_ofReal_iff, eq_comm] at hf
  · simpa using hf
  · exact sub_nonneg.2 (Monotone.le_of_tendsto g.mono hgl x)
  · exact sub_nonneg.2 (Monotone.le_of_tendsto f.mono hfl x)

/-- Two Stieltjes functions with the same Stieltjes measure which agree at one point are equal. -/
theorem eq_of_toMeasure_of_eq (g : StieltjesFunction R) {y : R}
    (hfg : f.toMeasure = g.toMeasure) (hy : f y = g y) :
    f = g := by
  ext x
  rcases le_total x y with hxy | hxy
  · have hf := toMeasure_Ioc f x y
    rw [hfg, toMeasure_Ioc g x y, ENNReal.ofReal_eq_ofReal_iff, eq_comm, hy] at hf
    · simpa using hf
    · exact sub_nonneg.2 (g.mono hxy)
    · exact sub_nonneg.2 (f.mono hxy)
  · have hf := toMeasure_Ioc f y x
    rw [hfg, toMeasure_Ioc g y x, ENNReal.ofReal_eq_ofReal_iff, eq_comm, hy] at hf
    · simpa using hf
    · exact sub_nonneg.2 (g.mono hxy)
    · exact sub_nonneg.2 (f.mono hxy)

variable (R) in
/-- The Stieltjes measure of a constant function is `0`. -/
@[simp]
theorem toMeasure_const (c : ℝ) :
    (StieltjesFunction.const R c).toMeasure = 0 :=
  (eq_toMeasure_of_measure_Ioc _ (fun _ _ _ ↦ by simp) (by simp)).symm

variable (R) in
/-- The Stieltjes measure of the zero function is `0`. -/
@[simp]
theorem toMeasure_zero : (0 : StieltjesFunction R).toMeasure = 0 :=
  toMeasure_const R 0

/-- The Stieltjes measure of a sum of Stieltjes functions is the sum of their Stieltjes measures. -/
@[simp]
theorem toMeasure_add (f g : StieltjesFunction R) :
    (f + g).toMeasure = f.toMeasure + g.toMeasure := by
  refine (eq_toMeasure_of_measure_Ioc (f + g) (fun a b hab ↦ ?_) (by simp)).symm
  simp only [add_apply, toMeasure_Ioc]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 (f.mono hab.le)) (sub_nonneg.2 (g.mono hab.le))]
  ring_nf

/-- The Stieltjes measure of `c • f` is `c` times the Stieltjes measure of `f`. -/
@[simp]
theorem toMeasure_smul (c : ℝ≥0) (f : StieltjesFunction R) :
    (c • f).toMeasure = c • f.toMeasure := by
  refine (eq_toMeasure_of_measure_Ioc (c • f) (fun a b _ ↦ ?_) (by simp)).symm
  simp only [smul_apply, toMeasure_Ioc, NNReal.smul_def, smul_eq_mul]
  rw [← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
    smul_eq_mul]

end StieltjesFunction

namespace TauCeti

/-! ### The Stieltjes measure of a function -/

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] {f g : R → ℝ}

open scoped Classical in
/-- The Stieltjes measure `df` of a function `f : R → ℝ`: the Stieltjes measure
`StieltjesFunction.toMeasure` of `f` if `f` is monotone and right-continuous, and `0`
otherwise. It gives mass `f b - f a` to `(a, b]` (`TauCeti.stieltjesMeasureOfMono_Ioc`) and no
mass to a bottom element, and is defined without a proof argument, so that it can be applied to
the paths of a process. -/
def stieltjesMeasureOfMono (f : R → ℝ) : Measure R :=
  if h : Monotone f ∧ IsRightContinuous f then
    StieltjesFunction.toMeasure ⟨f, h.1, fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (h.2 x)⟩
  else 0

/-- The Stieltjes measure of a Stieltjes function `f`, seen as a function, is the Stieltjes
measure of `f`. -/
@[simp]
theorem stieltjesMeasureOfMono_eq (f : StieltjesFunction R) :
    stieltjesMeasureOfMono f = f.toMeasure := by
  rw [stieltjesMeasureOfMono,
    dite_eq_left ⟨f.mono, fun x ↦ (f.right_continuous x).mono Ioi_subset_Ici_self⟩]
  -- the Stieltjes function built from the coercion `⇑f` and the proofs about it is `f` itself
  rfl

/-- The Stieltjes measure of a function which is not monotone and right-continuous is `0`. -/
theorem stieltjesMeasureOfMono_of_not (hf : ¬ (Monotone f ∧ IsRightContinuous f)) :
    stieltjesMeasureOfMono f = 0 := by
  rw [stieltjesMeasureOfMono, dite_eq_right hf]

/-- The Stieltjes measure of `f` gives no mass to a bottom element. -/
@[simp]
theorem stieltjesMeasureOfMono_botSet (f : R → ℝ) : stieltjesMeasureOfMono f botSet = 0 := by
  rw [stieltjesMeasureOfMono]
  split_ifs
  · exact StieltjesFunction.toMeasure_botSet _
  · rfl

/-- The Stieltjes measure of `f` gives no mass to the bottom element. -/
@[simp]
theorem stieltjesMeasureOfMono_singleton_bot [OrderBot R] (f : R → ℝ) :
    stieltjesMeasureOfMono f {⊥} = 0 := by
  rw [← botSet_eq_singleton_of_isBot isBot_bot, stieltjesMeasureOfMono_botSet]

/-- The Stieltjes measure of `f` is finite on compact sets. -/
instance [CompactIccSpace R] (f : R → ℝ) : IsLocallyFiniteMeasure (stieltjesMeasureOfMono f) := by
  rw [stieltjesMeasureOfMono]
  split_ifs <;> infer_instance

/-- On an index with a bottom element, `Iic b` and `Ioc ⊥ b` differ by a null set for every
Stieltjes measure. -/
theorem Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono [OrderBot R] (f : R → ℝ) (b : R) :
    Iic b =ᵐ[stieltjesMeasureOfMono f] Ioc ⊥ b := by
  refine ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) (stieltjesMeasureOfMono_singleton_bot f),
    by simp⟩
  by_contra h
  exact hx.2 ⟨bot_lt_iff_ne_bot.2 h, hx.1⟩

variable [CompactIccSpace R]

/-- The Stieltjes measure of a monotone right-continuous function `f` gives mass `f b - f a` to the
interval `(a, b]`. -/
theorem stieltjesMeasureOfMono_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f) (a b : R) :
    stieltjesMeasureOfMono f (Ioc a b) = ofReal (f b - f a) := by
  rw [stieltjesMeasureOfMono, dite_eq_left ⟨hf, hf_rc⟩, StieltjesFunction.toMeasure_Ioc]
  -- the coercion to a function of the Stieltjes function built from `f` is `f`
  rfl

/-- A measure which gives mass `f b - f a` to each interval `(a, b]` and no mass to `botSet` is
the Stieltjes measure of the monotone right-continuous function `f`. -/
theorem eq_stieltjesMeasureOfMono_of_measure_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f)
    {μ : Measure R} (hμ : ∀ a b, a < b → μ (Ioc a b) = ofReal (f b - f a))
    (hbot : μ botSet = 0) :
    μ = stieltjesMeasureOfMono f := by
  rw [stieltjesMeasureOfMono, dite_eq_left ⟨hf, hf_rc⟩]
  exact StieltjesFunction.eq_toMeasure_of_measure_Ioc _ hμ hbot

/-- On an index with a bottom element, the Stieltjes measure of a monotone right-continuous
function `f` gives mass `f b - f ⊥` to `Iic b`. -/
theorem stieltjesMeasureOfMono_Iic [OrderBot R] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (b : R) :
    stieltjesMeasureOfMono f (Iic b) = ofReal (f b - f ⊥) := by
  rw [← Icc_bot, ← insert_left_Ioc bot_le, insert_eq,
    measure_union (by simp) measurableSet_Ioc,
    stieltjesMeasureOfMono_singleton_bot, zero_add, stieltjesMeasureOfMono_Ioc hf hf_rc]

/-- On an index with a top element, the Stieltjes measure of a monotone right-continuous
function `f` gives mass `f ⊤ - f a` to `Ioi a`. -/
theorem stieltjesMeasureOfMono_Ioi [OrderTop R] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (a : R) :
    stieltjesMeasureOfMono f (Ioi a) = ofReal (f ⊤ - f a) := by
  rw [← Ioc_top, stieltjesMeasureOfMono_Ioc hf hf_rc]

/-- On a bounded index, the total mass of the Stieltjes measure of a monotone right-continuous
function `f` is `f ⊤ - f ⊥`. -/
theorem stieltjesMeasureOfMono_univ [BoundedOrder R] (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = ofReal (f ⊤ - f ⊥) := by
  rw [← Iic_top, stieltjesMeasureOfMono_Iic hf hf_rc]

/-- On a bounded index, the Stieltjes measure of `f` is finite. -/
instance [BoundedOrder R] (f : R → ℝ) : IsFiniteMeasure (stieltjesMeasureOfMono f) := by
  by_cases hf : Monotone f ∧ IsRightContinuous f
  · exact ⟨by simp [stieltjesMeasureOfMono_univ hf.1 hf.2]⟩
  · rw [stieltjesMeasureOfMono_of_not hf]
    infer_instance

/-- The Stieltjes measure of a constant function is `0`. -/
@[simp]
theorem stieltjesMeasureOfMono_const (c : ℝ) :
    stieltjesMeasureOfMono (fun _ : R ↦ c) = 0 :=
  (eq_stieltjesMeasureOfMono_of_measure_Ioc monotone_const IsRightContinuous.const
    (fun _ _ _ ↦ by simp) (by simp)).symm

/-- The Stieltjes measure of a sum of monotone right-continuous functions is the sum of their
Stieltjes measures. -/
theorem stieltjesMeasureOfMono_add (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (hg : Monotone g) (hg_rc : IsRightContinuous g) :
    stieltjesMeasureOfMono (f + g) = stieltjesMeasureOfMono f + stieltjesMeasureOfMono g := by
  refine (eq_stieltjesMeasureOfMono_of_measure_Ioc (hf.add hg) (hf_rc.add hg_rc)
    (fun a b hab ↦ ?_) (by simp)).symm
  rw [add_apply, stieltjesMeasureOfMono_Ioc hf hf_rc, stieltjesMeasureOfMono_Ioc hg hg_rc,
    ← ENNReal.ofReal_add (sub_nonneg.2 (hf hab.le)) (sub_nonneg.2 (hg hab.le))]
  ring_nf

/-- The Stieltjes measure of `c * f` is `c` times the Stieltjes measure of `f`, for `c ≥ 0`. -/
theorem stieltjesMeasureOfMono_const_mul {c : ℝ} (hc : 0 ≤ c) (f : R → ℝ) :
    stieltjesMeasureOfMono (fun x ↦ c * f x) = ofReal c • stieltjesMeasureOfMono f := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  by_cases hf : Monotone f ∧ IsRightContinuous f
  · refine (eq_stieltjesMeasureOfMono_of_measure_Ioc (hf.1.const_mul hc.le)
      (fun x ↦ continuousWithinAt_const.mul (hf.2 x)) (fun a b _ ↦ ?_) (by simp)).symm
    rw [smul_apply, stieltjesMeasureOfMono_Ioc hf.1 hf.2, smul_eq_mul,
      ← ENNReal.ofReal_mul hc.le, mul_sub]
  · rw [stieltjesMeasureOfMono_of_not hf, smul_zero, stieltjesMeasureOfMono_of_not]
    refine fun h ↦ hf ⟨fun a b hab ↦ ?_, ?_⟩
    · exact (mul_le_mul_iff_of_pos_left hc).1 (h.1 hab)
    · exact fun x ↦ by
        simpa [Pi.mul_def, ← mul_assoc, inv_mul_cancel₀ hc.ne'] using
          (continuousWithinAt_const (b := c⁻¹)).mul (h.2 x)

/-- The Stieltjes measure of `f` is invariant under subtracting a constant from `f`. -/
@[simp]
theorem stieltjesMeasureOfMono_sub_const (f : R → ℝ) (c : ℝ) :
    stieltjesMeasureOfMono (fun x ↦ f x - c) = stieltjesMeasureOfMono f := by
  by_cases hf : Monotone f ∧ IsRightContinuous f
  · refine (eq_stieltjesMeasureOfMono_of_measure_Ioc (fun a b hab ↦ sub_le_sub_right (hf.1 hab) c)
      (hf.2.sub IsRightContinuous.const) (fun a b _ ↦ ?_) (by simp)).symm
    rw [stieltjesMeasureOfMono_Ioc hf.1 hf.2, sub_sub_sub_cancel_right]
  · rw [stieltjesMeasureOfMono_of_not hf, stieltjesMeasureOfMono_of_not]
    refine fun h ↦ hf ⟨fun a b hab ↦ by simpa using h.1 hab, ?_⟩
    exact fun x ↦ by simpa [Pi.add_def] using (h.2 x).add (continuousWithinAt_const (b := c))

end TauCeti
