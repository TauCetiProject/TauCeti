/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Order.Cadlag

/-!
# Stieltjes measures on linear orders with gaps

Mathlib's Stieltjes measure `StieltjesFunction.measure` of a monotone right-continuous function
`f : R → ℝ` gives mass `f b - f a` to every interval `(a, b]` with `a ≤ b`, but it is only
constructed when `R` is densely ordered. This file constructs it on every linear order `R` with the
order topology, a second-countable topology and its Borel σ-algebra, and computes it on intervals
when closed intervals are moreover compact, for instance on `ℕ`, `ℤ`, a finite chain, `ℝ≥0` or a
closed interval of `ℝ`. Such an `R` may have gaps: a point `b` covering a point `a` (`a ⋖ b`).
The singleton `{b}` then has mass `f b - f a`, since `(a, b] = {b}`, so `b` is an atom exactly
when `f a < f b`, while the left limit of `f` at `b` is `f b`. So the formulas of Mathlib which use
`Function.leftLim` (`StieltjesFunction.measure_singleton`, `measure_Icc`, `measure_Ioo`, ...) do
not hold here, and the measure is described instead by its values on the intervals `(a, b]`.

## Main definitions and results

* `StieltjesFunction.ofMonotone`: a monotone right-continuous function as a Stieltjes function.
* `StieltjesFunction.outer_Ioc'`: the outer measure `f.outer` of Mathlib gives mass
  `ofReal (f b - f a)` to `(a, b]`, without density.
* `StieltjesFunction.toMeasure f`: the Stieltjes measure of `f`, the Carathéodory measure of
  `f.outer` (`StieltjesFunction.toMeasure_apply`).
* `StieltjesFunction.toMeasure_Ioc`, `toMeasure_singleton_of_covBy` (the mass `f b - f a` of `{b}`
  when `a ⋖ b`), `toMeasure_singleton_of_forall_not_covBy` (the mass `f a - Function.leftLim f a`
  of `{a}` at a point without predecessor), `toMeasure_botSet`. A singleton is an atom exactly when
  its mass is positive.
* `StieltjesFunction.eq_toMeasure_of_measure_Ioc`: the Stieltjes measure is the only measure with
  these masses on the intervals `(a, b]` which gives no mass to a bottom element.
* `StieltjesFunction.toMeasure_eq_measure`: on a densely ordered index, `f.toMeasure` is Mathlib's
  `StieltjesFunction.measure`.
* `TauCeti.stieltjesMeasureOfMono f`: the Stieltjes measure of a function `f : R → ℝ`, defined
  without a proof that `f` is monotone and right-continuous (it is `0` otherwise), so that it
  applies directly to the paths of a process. For `f` monotone and right-continuous it is the
  measure `toMeasure` of `StieltjesFunction.ofMonotone`
  (`Monotone.stieltjesMeasureOfMono_eq_toMeasure`). Its API: masses of points, `(a, b]`, `Iic b`,
  `Ioi a`, `(⊥, u)` with `u` possibly infinite and of the whole index
  (`Monotone.stieltjesMeasureOfMono_Ioc`, ...), uniqueness
  (`Monotone.eq_stieltjesMeasureOfMono_of_measure_Ioc`), finiteness, the behaviour under sums,
  positive multiples, constant shifts and stopping (`Monotone.stieltjesMeasureOfMono_comp_min`),
  the inequality between the measures of `f` and `g` when `g - f` is nondecreasing
  (`Monotone.stieltjesMeasureOfMono_le_of_monotone_sub`), and the measure of the jump function
  `c 1_{[r, ∞)}`. The total mass is the total variation of `f`
  (`Monotone.stieltjesMeasureOfMono_univ_eq_eVariationOn`). The upper bounds of the masses of
  `(a, b]` and `(⊥, u)` hold for every function `f`, without compactness
  (`TauCeti.stieltjesMeasureOfMono_Ioc_le`,
  `TauCeti.stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le`).
* `StieltjesFunction.measurable_toMeasure`, `TauCeti.measurable_stieltjesMeasureOfMono`: if the
  closed intervals of `R` are compact (`CompactIccSpace`), a family of Stieltjes functions whose
  evaluations are measurable has a measurable family of Stieltjes measures, without bounds on the
  masses. `StieltjesFunction.measurable_restrict_toMeasure_Ioc` and
  `TauCeti.measurable_restrict_stieltjesMeasureOfMono_Ioc` are the versions restricted to `(a, b]`,
  which only use the evaluations at the points of `[a, b]`.

The name `StieltjesFunction.toMeasure` differs from Mathlib's `StieltjesFunction.measure`, which
assumes `DenselyOrdered`, and the outer measure lemmas carry a prime where Mathlib's version of the
same statement assumes `DenselyOrdered`.

## Implementation

The construction follows Mathlib's, with the same outer measure `f.outer`. The measure is defined as
`f.outer.toMeasure`, where Mathlib builds the measure structure directly from `f.outer` and
`f.outer_trim`. Several proofs differ from Mathlib's, to avoid density or compactness: those of
`outer_Ioc'`, `outer_trim'`, `toMeasure_Iic`, `toMeasure_Ioi`, `toMeasure_const`, `toMeasure_smul`,
the masses of points and local finiteness.

For `outer_Ioc'`, let `(a, b]` be covered
by countably many sets, each contained in an interval `(p, q]` of nearly the same length. Mathlib
uses right-continuity to shrink `(a, b]` to a compact `[a', b]` and to enlarge each `(p, q]` to an
open `(p, q')`. Without density, this is replaced at the points isolated on their right: if `a`
has a successor `u`, then `(a, b] = [u, b]` is already compact, and if `q` has a successor `r` or
is a top element, then `(p, q]` is already open (it is `(p, r)` in the first case). Compactness
then reduces to finitely many sets, where subadditivity is proved by induction.

The proof of `outer_trim'` differs from Mathlib's: it bounds the outer measure of
`botSet ∪ (a, b]` by `StieltjesFunction.outer_le_length` instead of computing it with
`outer_Ioc'`, so it needs neither density nor compact closed intervals.

## Provenance

Adapted from Mathlib's `Mathlib/MeasureTheory/Measure/Stieltjes.lean` (Copyright (c) 2021 Sébastien
Gouëzel; authors Johannes Hölzl, Yury Kudryashov, Sébastien Gouëzel), as changed by Rémy Degenne
in commit `e8b8be42accc1531903ec603f41f6e39dce12083` of the branch `RD_stieltjesGaps` of his
Mathlib fork (https://github.com/RemyDegenne/mathlib4), Apache 2.0, Copyright (c) 2026 Rémy
Degenne: the covering lemmas, `outer_Ioc'` without density, `toMeasure_singleton_of_covBy`,
`toMeasure_singleton_of_forall_not_covBy`, `eq_toMeasure_of_measure_Ioc` and the density-free
proofs of `toMeasure_Iic`, `toMeasure_Ioi` and of local finiteness.

The definition of `TauCeti.stieltjesMeasureOfMono` and its API are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Auxiliary/StieltjesMeasure.lean` by Rémy Degenne, declarations
`stieltjesMeasureOfMono`, `Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono`, the locally finite and
finite measure instances, and the lemmas `stieltjesMeasureOfMono_*` with suffixes `eq`, `of_not`,
`botSet`, `singleton_bot`, `Ioc`, `Iic`, `Ioi`, `univ`, `const`, `add`, `const_mul` and
`sub_const`. The lemma `stieltjesMeasureOfMono_eq` of that file is
`Monotone.stieltjesMeasureOfMono_eq_toMeasure` here.

The measurability results extend the criterion of Rémy Degenne for probability distribution
functions in `Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes` by restricting to
bounded intervals.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VI.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory Order
open scoped ENNReal NNReal Topology

open ENNReal (ofReal)

namespace TauCeti

/-- A nonempty linear order in which `atBot` and `atTop` are countably generated is, up to its
bottom element if it has one, the union of an increasing sequence of intervals `(u n, v n]`. -/
theorem exists_monotone_Ioc_iUnion_eq_compl_botSet {R : Type*} [LinearOrder R] [Nonempty R]
    [(atBot : Filter R).IsCountablyGenerated] [(atTop : Filter R).IsCountablyGenerated] :
    ∃ u v : ℕ → R, Monotone (fun n ↦ Ioc (u n) (v n)) ∧ ⋃ n, Ioc (u n) (v n) = botSetᶜ := by
  obtain ⟨u, hu_anti, hu⟩ := exists_seq_antitone_tendsto_atTop_atBot R
  obtain ⟨v, hv_mono, hv⟩ := exists_seq_monotone_tendsto_atTop_atTop R
  refine ⟨u, v, hu_anti.Ioc hv_mono, Subset.antisymm ?_ fun x hx ↦ ?_⟩
  · exact iUnion_subset fun n x hx ↦ notMem_botSet_of_lt hx.1
  · obtain ⟨y, hy⟩ : ∃ y, y < x := by simpa [botSet, IsBot] using hx
    obtain ⟨n, hnu, hnv⟩ := ((hu.eventually_le_atBot y).and (hv.eventually_ge_atTop x)).exists
    exact mem_iUnion.2 ⟨n, hnu.trans_lt hy, hnv⟩

end TauCeti

namespace StieltjesFunction

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] (f : StieltjesFunction R)

/-- The Stieltjes function given by a monotone right-continuous function. Mathlib's
`Monotone.stieltjesFunction` instead takes the right limit of a monotone function. -/
def ofMonotone {f : R → ℝ} (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    StieltjesFunction R :=
  ⟨f, hf, isRightContinuous_iff_continuousWithinAt_Ici.1 hf_rc⟩

@[simp]
theorem coe_ofMonotone {f : R → ℝ} (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    ⇑(ofMonotone hf hf_rc) = f := by
  -- the coercion of a Stieltjes function is its first field
  rfl

/-! ### The outer measure of intervals -/

/-- If `(a, b]` is covered by finitely many sets `U i`, `i ∈ s`, each contained in an interval
`(c i, d i]`, then `ofReal (f b - f a) ≤ ∑ i ∈ s, ofReal (f (d i) - f (c i))`. -/
theorem length_subadditive_Ioc_of_finset {ι : Type*} {a b : R} {c d : ι → R} {U : ι → Set R}
    {s : Finset ι} (hU : ∀ i ∈ s, U i ⊆ Ioc (c i) (d i)) (ss : Ioc a b ⊆ ⋃ i ∈ s, U i) :
    ofReal (f b - f a) ≤ ∑ i ∈ s, ofReal (f (d i) - f (c i)) := by
  classical
  induction s using Finset.strongInduction generalizing b with | H s IH => ?_
  rcases le_or_gt b a with ab | ab
  · rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (f.mono ab))]
    exact zero_le
  obtain ⟨i, is, hbi⟩ : ∃ i ∈ s, b ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using ss ⟨ab, le_rfl⟩
  have hb := hU i is hbi
  rw [← Finset.insert_erase is, Finset.sum_insert (Finset.notMem_erase _ _)]
  calc ofReal (f b - f a) ≤ ofReal (f (d i) - f (c i) + (f (c i) - f a)) :=
        ENNReal.ofReal_le_ofReal (by linarith [f.mono hb.2])
    _ ≤ ofReal (f (d i) - f (c i)) + ofReal (f (c i) - f a) := ENNReal.ofReal_add_le
    _ ≤ ofReal (f (d i) - f (c i)) + ∑ j ∈ s.erase i, ofReal (f (d j) - f (c j)) := by
      gcongr
      refine IH _ (Finset.erase_ssubset is) (fun j hj ↦ hU j (Finset.mem_of_mem_erase hj))
        fun x hx ↦ ?_
      -- the points of `(a, c i]` are covered by the sets `U j` with `j ≠ i`
      obtain ⟨j, js, hxj⟩ : ∃ j ∈ s, x ∈ U j := by
        simpa only [mem_iUnion, exists_prop] using ss ⟨hx.1, hx.2.trans hb.1.le⟩
      have hji : j ≠ i := by
        rintro rfl
        exact absurd (hU j js hxj).1 (not_lt.2 hx.2)
      exact mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, js⟩, hxj⟩

/-- If `(a, b]` is contained in a compact set covered by open sets `U i`, each contained in an
interval `(c i, d i]`, then `ofReal (f b - f a) ≤ ∑' i, ofReal (f (d i) - f (c i))`. -/
theorem length_subadditive_Ioc_of_isCompact {ι : Type*} {a b : R} {c d : ι → R} {U : ι → Set R}
    {K : Set R} (hK : IsCompact K) (habK : Ioc a b ⊆ K) (hU_open : ∀ i, IsOpen (U i))
    (hU : ∀ i, U i ⊆ Ioc (c i) (d i)) (hKU : K ⊆ ⋃ i, U i) :
    ofReal (f b - f a) ≤ ∑' i, ofReal (f (d i) - f (c i)) := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hKU
  exact (length_subadditive_Ioc_of_finset f (fun i _ ↦ hU i) (habK.trans hs)).trans
    (sum_le_tsum s)

/-- The Stieltjes outer measure of a singleton is its length. -/
theorem outer_singleton (a : R) : f.outer {a} = f.length {a} := by
  refine le_antisymm (f.outer_le_length _) (le_iInf₂ fun s hs ↦ ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs rfl)
  exact (f.length_mono (singleton_subset_iff.2 hi)).trans (le_tsum (fun i ↦ f.length (s i)) i)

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

/-- The Stieltjes outer measure of `f` is equal to its trim: every set has a measurable superset of
the same outer measure. Unlike Mathlib's `StieltjesFunction.outer_trim`, the order need not be
densely ordered. -/
theorem outer_trim' [MeasurableSpace R] [OpensMeasurableSpace R] : f.outer.trim = f.outer := by
  refine le_antisymm (OuterMeasure.le_ofFunction.2 fun s ↦ ?_) (OuterMeasure.le_trim _)
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [eq_empty_of_isEmpty s]
  rw [f.length_eq]
  refine le_iInf₂ fun a b ↦ le_iInf fun h ↦ ?_
  rw [sdiff_subset_iff] at h
  calc f.outer.trim s ≤ f.outer.trim (botSet ∪ Ioc a b) := measure_mono h
    _ = f.outer (botSet ∪ Ioc a b) := f.outer.trim_eq (measurableSet_botSet.union measurableSet_Ioc)
    _ ≤ f.length (botSet ∪ Ioc a b) := f.outer_le_length _
    _ = ofReal (f b - f a) := by
      rw [← length_sdiff_botSet, union_sdiff_left, Ioc_sdiff_botSet, length_Ioc]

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

/-- The Stieltjes outer measure of `f` gives mass `ofReal (f b - f a)` to the interval `(a, b]`,
that is `f b - f a` when `a ≤ b`. Unlike Mathlib's `StieltjesFunction.outer_Ioc`, the order need not
be densely ordered. -/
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

end CompactIcc

/-! ### The Stieltjes measure -/

variable [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

/-- The Stieltjes measure of `f`, the Carathéodory measure of the Stieltjes outer measure `f.outer`
(`StieltjesFunction.toMeasure_apply`), as Mathlib's `StieltjesFunction.measure`, but the order
need not be densely ordered. It gives no mass to a bottom element, and mass `f b - f a` to a point
`b` covering a point `a`. When closed intervals are compact (`CompactIccSpace R`), it gives mass
`f b - f a` to the interval `(a, b]` for `a ≤ b` (`StieltjesFunction.toMeasure_Ioc`). -/
def toMeasure : Measure R :=
  f.outer.toMeasure (BorelSpace.measurable_eq.trans_le f.borel_le_measurable)

/-- The Stieltjes measure of `f` agrees with the Stieltjes outer measure `f.outer` on measurable
sets. -/
theorem toMeasure_apply {s : Set R} (hs : MeasurableSet s) : f.toMeasure s = f.outer s :=
  MeasureTheory.toMeasure_apply _ _ hs

/-- The outer measure of the Stieltjes measure of `f` is the Stieltjes outer measure `f.outer`. -/
theorem toMeasure_toOuterMeasure : f.toMeasure.toOuterMeasure = f.outer := by
  rw [toMeasure, MeasureTheory.toMeasure_toOuterMeasure, outer_trim']

/-- The Stieltjes measure of `f` gives no mass to a bottom element. -/
@[simp]
theorem toMeasure_botSet : f.toMeasure botSet = 0 := by
  rw [toMeasure_apply f measurableSet_botSet]
  refine le_antisymm ((f.outer_le_length _).trans ?_) zero_le
  rw [← f.length_sdiff_botSet, Set.sdiff_self, f.length_empty]

/-- The Stieltjes measure of `f` gives no mass to the bottom element. -/
@[simp]
theorem toMeasure_singleton_bot [OrderBot R] : f.toMeasure {⊥} = 0 := by
  rw [← botSet_eq_singleton_of_isBot isBot_bot, toMeasure_botSet]

/-- The Stieltjes measure of `f` gives mass at most `ofReal (f b - f a)` to the interval `(a, b]`.
This upper bound holds without compactness of closed intervals; see
`StieltjesFunction.toMeasure_Ioc` for the equality. -/
theorem toMeasure_Ioc_le (a b : R) : f.toMeasure (Ioc a b) ≤ ofReal (f b - f a) := by
  rw [toMeasure_apply f measurableSet_Ioc, ← f.length_Ioc]
  exact f.outer_le_length _

/-- The mass of a point `b` with a predecessor `a` is `f b - f a`. -/
theorem toMeasure_singleton_of_covBy {a b : R} (hab : a ⋖ b) :
    f.toMeasure {b} = ofReal (f b - f a) := by
  rw [toMeasure_apply f (measurableSet_singleton b), outer_singleton, ← hab.Ioc_eq, length_Ioc]

/-- The mass of a point `a` without predecessor is the jump `f a - leftLim f a` of `f` at `a`. -/
theorem toMeasure_singleton_of_forall_not_covBy {a : R} (ha' : ∀ b, ¬ b ⋖ a) :
    f.toMeasure {a} = ofReal (f a - leftLim f a) := by
  by_cases ha : IsBot a
  · rw [← botSet_eq_singleton_of_isBot ha, toMeasure_botSet, leftLim_eq_of_isBot ha, sub_self,
      ENNReal.ofReal_zero]
  refine le_antisymm ?_ ?_
  · have : (𝓝[<] a).NeBot := neBot_iff.2 fun h ↦
      (nhdsLT_eq_bot_iff.1 h).elim ha fun ⟨b, hb⟩ ↦ ha' b hb
    refine ge_of_tendsto (ENNReal.tendsto_ofReal ((f.mono.tendsto_leftLim a).const_sub (f a))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (measure_mono (singleton_subset_iff.2 (right_mem_Ioc.2 hx))).trans
      (f.toMeasure_Ioc_le x a)
  · have : Nonempty R := ⟨a⟩
    rw [toMeasure_apply f (measurableSet_singleton a), outer_singleton, length_eq]
    refine le_iInf₂ fun p q ↦ le_iInf fun h ↦ ?_
    have hpq : a ∈ Ioc p q := h ⟨rfl, ha⟩
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (f.mono hpq.2) (f.mono.le_leftLim hpq.1))

/-- If the length of `g` is `c` times the length of `f`, then the Stieltjes measure of `g` is `c`
times the Stieltjes measure of `f`. -/
private lemma toMeasure_eq_smul_of_length_eq {f g : StieltjesFunction R} {c : ℝ≥0}
    (h : g.length = (c : ℝ≥0∞) • f.length) : g.toMeasure = c • f.toMeasure := by
  have h_outer : g.outer = (c : ℝ≥0∞) • f.outer := by
    simp only [StieltjesFunction.outer, OuterMeasure.smul_ofFunction ENNReal.coe_ne_top, h]
  apply Measure.toOuterMeasure_injective
  rw [← Measure.coe_nnreal_smul, Measure.smul_toOuterMeasure, toMeasure_toOuterMeasure,
    toMeasure_toOuterMeasure, h_outer]

/-- Two Stieltjes functions with the same increments have the same Stieltjes measure. -/
theorem toMeasure_eq_of_sub_eq {f g : StieltjesFunction R}
    (h : ∀ a b, f b - f a = g b - g a) : f.toMeasure = g.toMeasure := by
  rw [← one_smul ℝ≥0 g.toMeasure]
  refine toMeasure_eq_smul_of_length_eq (funext fun s ↦ ?_)
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [length_eq_of_isEmpty]
  · simp [length_eq, h]

variable (R) in
/-- The Stieltjes measure of a constant function is `0`. -/
@[simp]
theorem toMeasure_const (c : ℝ) :
    (StieltjesFunction.const R c).toMeasure = 0 := by
  have h_Ioc (a b : R) : (StieltjesFunction.const R c).toMeasure (Ioc a b) = 0 := by
    simpa using (StieltjesFunction.const R c).toMeasure_Ioc_le a b
  have h_singleton (a : R) : (StieltjesFunction.const R c).toMeasure {a} = 0 := by
    by_cases ha : IsBot a
    · rw [← botSet_eq_singleton_of_isBot ha, toMeasure_botSet]
    obtain ⟨d, hd⟩ : ∃ d, d < a := by simpa only [IsBot, not_forall, not_le] using ha
    exact measure_mono_null (singleton_subset_iff.2 (right_mem_Ioc.2 hd)) (h_Ioc d a)
  have h_Icc ⦃a b : R⦄ (hab : a ≤ b) : (StieltjesFunction.const R c).toMeasure (Icc a b) = 0 := by
    rw [← insert_left_Ioc hab, insert_eq]
    exact measure_union_null (h_singleton a) (h_Ioc a b)
  exact Measure.ext_of_Icc' _ _ (fun a b hab ↦ by simp [h_Icc hab]) fun a b hab ↦ by
    simp [h_Icc hab]

variable (R) in
/-- The Stieltjes measure of the zero function is `0`. -/
@[simp]
theorem toMeasure_zero : (0 : StieltjesFunction R).toMeasure = 0 :=
  toMeasure_const R 0

/-- The Stieltjes measure of `c • f` is `c` times the Stieltjes measure of `f`. -/
@[simp]
theorem toMeasure_smul (c : ℝ≥0) (f : StieltjesFunction R) :
    (c • f).toMeasure = c • f.toMeasure := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, ← toMeasure_const R 0]
    exact toMeasure_eq_of_sub_eq fun a b ↦ by simp
  refine toMeasure_eq_smul_of_length_eq (funext fun s ↦ ?_)
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [length_eq_of_isEmpty]
  · simp [length_eq, ENNReal.mul_iInf_of_ne, hc, NNReal.smul_def, ← mul_sub, ENNReal.ofReal_mul]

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
      ((f.toMeasure_Ioc_le d b).trans_lt ENNReal.ofReal_lt_top)
  calc f.toMeasure (Icc b c)
      ≤ f.toMeasure ({b} ∪ Ioc b c) :=
        measure_mono fun y hy ↦ hy.1.eq_or_lt.elim (fun h ↦ .inl h.symm) fun h ↦ .inr ⟨h, hy.2⟩
    _ ≤ f.toMeasure {b} + f.toMeasure (Ioc b c) :=
        measure_union_le _ _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hb, (f.toMeasure_Ioc_le b c).trans_lt ENNReal.ofReal_lt_top⟩

/-- On a bounded index, the Stieltjes measure of `f` is finite. -/
instance [BoundedOrder R] : IsFiniteMeasure f.toMeasure := by
  refine ⟨?_⟩
  rw [← Iic_top, ← Icc_bot, ← measure_congr (Ioc_ae_eq_Icc' f.toMeasure_singleton_bot)]
  exact (f.toMeasure_Ioc_le ⊥ ⊤).trans_lt ENNReal.ofReal_lt_top

variable [CompactIccSpace R]

/-- The Stieltjes measure of `f` gives mass `ofReal (f b - f a)` to the interval `(a, b]`, that is
`f b - f a` when `a ≤ b`. -/
@[simp]
theorem toMeasure_Ioc (a b : R) :
    f.toMeasure (Ioc a b) = ofReal (f b - f a) := by
  rw [toMeasure_apply f measurableSet_Ioc, outer_Ioc']

/-- A measure which gives mass `f b - f a` to each interval `(a, b]` with `a < b` and no mass to
`botSet` is the Stieltjes measure of `f`. -/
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
  rcases eq_or_neBot (𝓝[<] a) with ha | ha
  · rcases nhdsLT_eq_bot_iff.1 ha with ha | ⟨p, hp⟩
    · rw [← botSet_eq_singleton_of_isBot ha, toMeasure_botSet, hbot]
    · rw [toMeasure_singleton_of_covBy f hp, ← hμ p a hp.le, hp.Ioc_eq]
  obtain ⟨r, hr⟩ : ∃ r, r < a := nonempty_of_mem (self_mem_nhdsWithin (a := a) (s := Iio a))
  refine tendsto_nhds_unique (tendsto_measure_Ioc_nhdsLT ⟨r, hr, by simp⟩)
    ((tendsto_measure_Ioc_nhdsLT ⟨r, hr, by simp [hμ r a hr.le]⟩).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hμ x a (le_of_lt hx), toMeasure_Ioc]

/-- On a densely ordered index, the Stieltjes measure of `f` is Mathlib's
`StieltjesFunction.measure`. -/
theorem toMeasure_eq_measure [DenselyOrdered R] : f.toMeasure = f.measure :=
  (eq_toMeasure_of_measure_Ioc f (fun a b _ ↦ f.measure_Ioc a b) f.measure_botSet).symm

/-- The Stieltjes measure of `f` gives mass `f x - l` to `(-∞, x]` if `f` tends to `l` at `-∞`. -/
theorem toMeasure_Iic {l : ℝ} (hf : Tendsto f atBot (𝓝 l)) (x : R) :
    f.toMeasure (Iic x) = ofReal (f x - l) := by
  have : Nonempty R := ⟨x⟩
  cases botOrderOrNoBotOrder R
  · rw [atBot_eq_pure_of_isBot isBot_bot] at hf
    rw [← Icc_bot, ← measure_congr (Ioc_ae_eq_Icc' f.toMeasure_singleton_bot), toMeasure_Ioc,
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
    IsFiniteMeasure f.toMeasure :=
  isFiniteMeasure_toMeasure f
    (tendsto_atBot_ciInf f.mono ⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (h x)).1⟩)
    (tendsto_atTop_ciSup f.mono ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (h x)).2⟩)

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
  have key s t (hst : s ≤ t) : f t - f s = g t - g s := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (f.mono hst)) (sub_nonneg.2 (g.mono hst)),
      ← toMeasure_Ioc, ← toMeasure_Ioc, hfg]
  ext x
  rcases le_total x y with hxy | hxy <;> linarith [key _ _ hxy]

/-- The Stieltjes measure of a sum of Stieltjes functions is the sum of their Stieltjes measures. -/
@[simp]
theorem toMeasure_add (f g : StieltjesFunction R) :
    (f + g).toMeasure = f.toMeasure + g.toMeasure := by
  refine (eq_toMeasure_of_measure_Ioc (f + g) (fun a b hab ↦ ?_) (by simp)).symm
  simp only [add_apply, toMeasure_Ioc]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 (f.mono hab.le)) (sub_nonneg.2 (g.mono hab.le))]
  ring_nf

/-! ### Measurable families of Stieltjes measures -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The Stieltjes measure restricted to `(a, b]` is a measurable family if evaluations inside
`[a, b]` are measurable. No uniform bound on the mass of the interval is required. -/
theorem measurable_restrict_toMeasure_Ioc {f : Ω → StieltjesFunction R} {a b : R}
    (hf : ∀ t ∈ Icc a b, Measurable fun ω ↦ f ω t) :
    Measurable fun ω ↦ (f ω).toMeasure.restrict (Ioc a b) := by
  rcases le_or_gt a b with hab | hab
  · have h_Ioc (c : R) (hc : c ∈ Icc a b) : Measurable fun ω ↦ (f ω).toMeasure (Ioc a c) := by
      simpa only [toMeasure_Ioc, Pi.sub_apply] using
        ((hf c hc).sub (hf a (left_mem_Icc.2 hab))).ennreal_ofReal
    have (ω : Ω) : IsFiniteMeasure ((f ω).toMeasure.restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.2 (by simp)
    refine Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic R)) isPiSystem_Iic ?_ ?_
    · rintro _ ⟨c, rfl⟩
      simp only [Measure.restrict_apply measurableSet_Iic, inter_comm (Iic c), Ioc_inter_Iic]
      rcases le_or_gt a (min b c) with hc | hc
      · exact h_Ioc _ ⟨hc, min_le_left b c⟩
      · simp [Ioc_eq_empty_of_le hc.le]
    · simpa only [Measure.restrict_apply_univ] using h_Ioc b (right_mem_Icc.2 hab)
  · simp [Ioc_eq_empty_of_le hab.le]

/-- If the evaluations of a family of Stieltjes functions are measurable, then so is the family of
their Stieltjes measures, for the Giry σ-algebra. -/
theorem measurable_toMeasure {f : Ω → StieltjesFunction R}
    (hf : ∀ t, Measurable fun ω ↦ f ω t) : Measurable fun ω ↦ (f ω).toMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  cases isEmpty_or_nonempty R
  · simp [eq_empty_of_isEmpty s]
  obtain ⟨u, v, huv_mono, huv⟩ := TauCeti.exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
  have h_eq (ω : Ω) :
      (f ω).toMeasure s = ⨆ n, (f ω).toMeasure.restrict (Ioc (u n) (v n)) s := by
    rw [← Measure.restrict_iUnion_apply_eq_iSup huv_mono.directed_le hs, huv,
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 (f ω).toMeasure_botSet)]
  simp_rw [h_eq]
  exact .iSup fun n ↦ (Measure.measurable_coe hs).comp
    (measurable_restrict_toMeasure_Ioc fun t _ ↦ hf t)

end StieltjesFunction

/-! ### The Stieltjes measure of a function -/

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] {f g : R → ℝ}

namespace TauCeti

open scoped Classical in
/-- The Stieltjes measure `df` of a function `f : R → ℝ`: the Stieltjes measure
`StieltjesFunction.toMeasure` of `f` if `f` is monotone and right-continuous, and `0`
otherwise. It gives no mass to a bottom element, and is defined without a proof argument, so that
it can be applied to the paths of a process. When `f` is monotone and right-continuous and closed
intervals are compact, it gives mass `f b - f a` to `(a, b]` for `a ≤ b`
(`Monotone.stieltjesMeasureOfMono_Ioc`). -/
def stieltjesMeasureOfMono (f : R → ℝ) : Measure R :=
  if h : Monotone f ∧ IsRightContinuous f then
    (StieltjesFunction.ofMonotone h.1 h.2).toMeasure
  else 0

/-- The Stieltjes measure of a function which is not monotone and right-continuous is `0`. -/
theorem stieltjesMeasureOfMono_of_not (hf : ¬ (Monotone f ∧ IsRightContinuous f)) :
    stieltjesMeasureOfMono f = 0 := by
  rw [stieltjesMeasureOfMono, dite_eq_right hf]

/-- The Stieltjes measure of `f` gives finite mass to every interval `(a, b]`, even when closed
intervals are not compact. -/
@[simp]
theorem stieltjesMeasureOfMono_Ioc_ne_top (f : R → ℝ) (a b : R) :
    stieltjesMeasureOfMono f (Ioc a b) ≠ ∞ := by
  rw [stieltjesMeasureOfMono]
  split_ifs
  · exact ((StieltjesFunction.toMeasure_Ioc_le _ a b).trans_lt ENNReal.ofReal_lt_top).ne
  · simp

/-- The Stieltjes measure of `f` gives no mass to a bottom element. -/
@[simp]
theorem stieltjesMeasureOfMono_botSet (f : R → ℝ) : stieltjesMeasureOfMono f botSet = 0 := by
  rw [stieltjesMeasureOfMono]
  split_ifs
  · exact StieltjesFunction.toMeasure_botSet _
  · simp

/-- The Stieltjes measure of `f` gives no mass to the bottom element. -/
@[simp]
theorem stieltjesMeasureOfMono_singleton_bot [OrderBot R] (f : R → ℝ) :
    stieltjesMeasureOfMono f {⊥} = 0 := by
  rw [← botSet_eq_singleton_of_isBot isBot_bot, stieltjesMeasureOfMono_botSet]

/-- The Stieltjes measure of `f` is finite on compact sets. -/
instance (f : R → ℝ) : IsLocallyFiniteMeasure (stieltjesMeasureOfMono f) := by
  rw [stieltjesMeasureOfMono]
  split_ifs <;> infer_instance

/-- On a bounded index, the Stieltjes measure of `f` is finite. -/
instance [BoundedOrder R] (f : R → ℝ) : IsFiniteMeasure (stieltjesMeasureOfMono f) := by
  rw [stieltjesMeasureOfMono]
  split_ifs <;> infer_instance

/-- On an index with a bottom element, `Iic b` and `Ioc ⊥ b` differ by a null set for every
Stieltjes measure. -/
theorem Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono [OrderBot R] (f : R → ℝ) (b : R) :
    Iic b =ᵐ[stieltjesMeasureOfMono f] Ioc ⊥ b := by
  simpa only [Icc_bot] using (Ioc_ae_eq_Icc' (b := b) (stieltjesMeasureOfMono_singleton_bot f)).symm

/-- The Stieltjes measure of a function is finite on `Iic b`, when closed intervals are compact and
there is a bottom element. -/
instance isFiniteMeasure_restrict_Iic_stieltjesMeasureOfMono [OrderBot R] [CompactIccSpace R]
    (f : R → ℝ) (b : R) : IsFiniteMeasure ((stieltjesMeasureOfMono f).restrict (Iic b)) :=
  isFiniteMeasure_restrict.2 measure_Iic_lt_top.ne

/-- The Stieltjes measure of `f` gives mass at most `ofReal (f b - f a)` to the interval `(a, b]`.
This upper bound holds for every `f` and without compactness of closed intervals; see
`Monotone.stieltjesMeasureOfMono_Ioc` for the equality. -/
theorem stieltjesMeasureOfMono_Ioc_le (f : R → ℝ) (a b : R) :
    stieltjesMeasureOfMono f (Ioc a b) ≤ ofReal (f b - f a) := by
  rw [stieltjesMeasureOfMono]
  split_ifs with h
  · simpa using (StieltjesFunction.ofMonotone h.1 h.2).toMeasure_Ioc_le a b
  · simp

/-- On an index with a bottom element, the Stieltjes measure of `f` gives mass at most
`sup_{t < u} (f t - f ⊥)` to the times strictly between `⊥` and `u`. This upper bound holds for
every `f` and without compactness of closed intervals; see
`Monotone.stieltjesMeasureOfMono_setOf_bot_lt_coe_lt` for the equality. -/
theorem stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le [OrderBot R] (f : R → ℝ) (u : WithTop R) :
    stieltjesMeasureOfMono f {s | ⊥ < s ∧ (s : WithTop R) < u} ≤
      ⨆ (t : R) (_ : (t : WithTop R) < u), ofReal (f t - f ⊥) := by
  let S : Set R := {t | (t : WithTop R) < u}
  have : OrdConnected S := ordConnected_Iio.preimage_mono WithTop.coe_strictMono.monotone
  have h_mono : Monotone fun t : S ↦ Ioc ⊥ (t : R) := antitone_const.Ioc (Subtype.val_monotone _)
  calc stieltjesMeasureOfMono f {s | ⊥ < s ∧ (s : WithTop R) < u}
      ≤ stieltjesMeasureOfMono f (⋃ t : S, Ioc ⊥ (t : R)) :=
        measure_mono fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs.2⟩, hs.1, le_rfl⟩
    _ = ⨆ t : S, stieltjesMeasureOfMono f (Ioc ⊥ (t : R)) := h_mono.measure_iUnion
    _ ≤ ⨆ t : S, ofReal (f t - f ⊥) := iSup_mono fun t ↦ stieltjesMeasureOfMono_Ioc_le f ⊥ t
    _ = _ := iSup_subtype

end TauCeti

open TauCeti

/-- The Stieltjes measure of a monotone right-continuous function `f` is the Stieltjes measure
`StieltjesFunction.toMeasure` of `f` as a Stieltjes function. -/
theorem Monotone.stieltjesMeasureOfMono_eq_toMeasure (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f = (StieltjesFunction.ofMonotone hf hf_rc).toMeasure := by
  rw [stieltjesMeasureOfMono, dite_eq_left ⟨hf, hf_rc⟩]

/-- The Stieltjes measure of a Stieltjes function `f`, seen as a function, is the Stieltjes
measure of `f`. -/
@[simp]
theorem StieltjesFunction.stieltjesMeasureOfMono_eq (f : StieltjesFunction R) :
    stieltjesMeasureOfMono f = f.toMeasure := by
  rw [f.mono.stieltjesMeasureOfMono_eq_toMeasure
      (isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous),
    DFunLike.coe_injective (coe_ofMonotone _ _)]

namespace Monotone

/-- The mass of a point `b` with a predecessor `a` for the Stieltjes measure of a monotone
right-continuous function `f` is `f b - f a`. -/
theorem stieltjesMeasureOfMono_singleton_of_covBy (hf : Monotone f) (hf_rc : IsRightContinuous f)
    {a b : R} (hab : a ⋖ b) :
    stieltjesMeasureOfMono f {b} = ofReal (f b - f a) := by
  rw [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc,
    StieltjesFunction.toMeasure_singleton_of_covBy _ hab, StieltjesFunction.coe_ofMonotone]

/-- The mass of a point `a` without predecessor for the Stieltjes measure of a monotone
right-continuous function `f` is the jump `f a - leftLim f a` of `f` at `a`. -/
theorem stieltjesMeasureOfMono_singleton_of_forall_not_covBy (hf : Monotone f)
    (hf_rc : IsRightContinuous f) {a : R} (ha : ∀ b, ¬ b ⋖ a) :
    stieltjesMeasureOfMono f {a} = ofReal (f a - leftLim f a) := by
  rw [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc,
    StieltjesFunction.toMeasure_singleton_of_forall_not_covBy _ ha,
    StieltjesFunction.coe_ofMonotone]

variable [CompactIccSpace R]

/-- The Stieltjes measure of a monotone right-continuous function `f` gives mass
`ofReal (f b - f a)` to the interval `(a, b]`, that is `f b - f a` when `a ≤ b`. -/
theorem stieltjesMeasureOfMono_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f) (a b : R) :
    stieltjesMeasureOfMono f (Ioc a b) = ofReal (f b - f a) := by
  rw [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc, StieltjesFunction.toMeasure_Ioc,
    StieltjesFunction.coe_ofMonotone]

/-- A measure which gives mass `f b - f a` to each interval `(a, b]` with `a < b` and no mass to
`botSet` is the Stieltjes measure of the monotone right-continuous function `f`. -/
theorem eq_stieltjesMeasureOfMono_of_measure_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f)
    {μ : Measure R} (hμ : ∀ a b, a < b → μ (Ioc a b) = ofReal (f b - f a))
    (hbot : μ botSet = 0) :
    μ = stieltjesMeasureOfMono f := by
  rw [hf.stieltjesMeasureOfMono_eq_toMeasure hf_rc]
  exact StieltjesFunction.eq_toMeasure_of_measure_Ioc _ (by simpa using hμ) hbot

/-- On an index with a bottom element, the Stieltjes measure of a monotone right-continuous
function `f` gives mass `f b - f ⊥` to `Iic b`. -/
theorem stieltjesMeasureOfMono_Iic [OrderBot R] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (b : R) :
    stieltjesMeasureOfMono f (Iic b) = ofReal (f b - f ⊥) := by
  rw [measure_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono f b),
    hf.stieltjesMeasureOfMono_Ioc hf_rc]

/-- On an index with a bottom element, the Stieltjes measure of a monotone right-continuous
function `f` gives mass `sup_{t < u} (f t - f ⊥)` to the times strictly between `⊥` and `u`. The
bound `u` may be `⊤`, and the mass may be infinite in that case. The upper bound
`TauCeti.stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le` holds for every `f` and does not need
compact closed intervals. -/
theorem stieltjesMeasureOfMono_setOf_bot_lt_coe_lt [OrderBot R] (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (u : WithTop R) :
    stieltjesMeasureOfMono f {s | ⊥ < s ∧ (s : WithTop R) < u} =
      ⨆ (t : R) (_ : (t : WithTop R) < u), ofReal (f t - f ⊥) :=
  le_antisymm (stieltjesMeasureOfMono_setOf_bot_lt_coe_lt_le f u) <| iSup₂_le fun t ht ↦
    (hf.stieltjesMeasureOfMono_Ioc hf_rc ⊥ t).symm.trans_le <| measure_mono fun _ hs ↦
      ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩

/-- On an index with a top element, the Stieltjes measure of a monotone right-continuous
function `f` gives mass `f ⊤ - f a` to `Ioi a`. -/
theorem stieltjesMeasureOfMono_Ioi [OrderTop R] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (a : R) :
    stieltjesMeasureOfMono f (Ioi a) = ofReal (f ⊤ - f a) := by
  rw [← Ioc_top, hf.stieltjesMeasureOfMono_Ioc hf_rc]

/-- On a bounded index, the total mass of the Stieltjes measure of a monotone right-continuous
function `f` is `f ⊤ - f ⊥`. -/
theorem stieltjesMeasureOfMono_univ [BoundedOrder R] (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = ofReal (f ⊤ - f ⊥) := by
  rw [← Iic_top, hf.stieltjesMeasureOfMono_Iic hf_rc]

/-- The total mass of the Stieltjes measure of a monotone right-continuous function is its total
variation. Both may be infinite. -/
theorem stieltjesMeasureOfMono_univ_eq_eVariationOn (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = eVariationOn f univ := by
  have h_Icc {a b : R} : eVariationOn f (univ ∩ Icc a b) = stieltjesMeasureOfMono f (Ioc a b) := by
    rw [(hf.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _),
      hf.stieltjesMeasureOfMono_Ioc hf_rc]
  refine le_antisymm ?_ ?_
  · cases isEmpty_or_nonempty R
    · simp [univ_eq_empty_iff.2 ‹_›]
    obtain ⟨u, v, huv_mono, huv⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
    rw [← measure_of_measure_compl_eq_zero (s := botSetᶜ) (by simp), ← huv, huv_mono.measure_iUnion]
    exact iSup_le fun n ↦ h_Icc.symm.trans_le (eVariationOn.mono _ (subset_univ _))
  · rw [eVariationOn.eq_biSup_inter_Icc]
    exact iSup₂_le fun p _ ↦ h_Icc.trans_le (measure_mono (subset_univ _))

/-- The Stieltjes measure of a monotone right-continuous function stopped at `c` is the restriction
to `Iic c` of the Stieltjes measure of the function. -/
theorem stieltjesMeasureOfMono_comp_min (hf : Monotone f) (hf_rc : IsRightContinuous f) (c : R) :
    stieltjesMeasureOfMono (fun x ↦ f (min x c)) = (stieltjesMeasureOfMono f).restrict (Iic c) := by
  have h_min : Monotone fun x ↦ min x c := fun _ _ h ↦ min_le_min_right c h
  refine (eq_stieltjesMeasureOfMono_of_measure_Ioc (hf.comp h_min)
    (hf_rc.comp_min_const c) (fun a b hab ↦ ?_) ?_).symm
  · rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic,
      hf.stieltjesMeasureOfMono_Ioc hf_rc, Function.comp_apply, Function.comp_apply]
    rcases le_total a c with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_right (h.trans hab.le), sub_self,
        ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (hf h))]
  · exact Measure.restrict_le_self.absolutelyContinuous (stieltjesMeasureOfMono_botSet f)

/-- The Stieltjes measure of a sum of monotone right-continuous functions is the sum of their
Stieltjes measures. -/
theorem stieltjesMeasureOfMono_add (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (hg : Monotone g) (hg_rc : IsRightContinuous g) :
    stieltjesMeasureOfMono (f + g) = stieltjesMeasureOfMono f + stieltjesMeasureOfMono g := by
  obtain ⟨F, rfl⟩ : ∃ F : StieltjesFunction R, ⇑F = f :=
    ⟨.ofMonotone hf hf_rc, StieltjesFunction.coe_ofMonotone hf hf_rc⟩
  obtain ⟨G, rfl⟩ : ∃ G : StieltjesFunction R, ⇑G = g :=
    ⟨.ofMonotone hg hg_rc, StieltjesFunction.coe_ofMonotone hg hg_rc⟩
  simp only [← FunLike.coe_add, StieltjesFunction.stieltjesMeasureOfMono_eq,
    StieltjesFunction.toMeasure_add]

/-- If `f` and `g - f` are nondecreasing and `f` and `g` are right-continuous, then the Stieltjes
measure of `f` is at most the one of `g`. -/
theorem stieltjesMeasureOfMono_le_of_monotone_sub (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (hg_rc : IsRightContinuous g) (hfg : Monotone (g - f)) :
    stieltjesMeasureOfMono f ≤ stieltjesMeasureOfMono g := by
  rw [← add_sub_cancel f g, hf.stieltjesMeasureOfMono_add hf_rc hfg (hg_rc.sub hf_rc)]
  exact Measure.le_add_right le_rfl

end Monotone

namespace TauCeti

/-- The Stieltjes measure of a constant function is `0`. -/
@[simp]
theorem stieltjesMeasureOfMono_const (c : ℝ) :
    stieltjesMeasureOfMono (fun _ : R ↦ c) = 0 :=
  (StieltjesFunction.stieltjesMeasureOfMono_eq (.const R c)).trans
    (StieltjesFunction.toMeasure_const R c)

/-- The Stieltjes measure of `c * f` is `c` times the Stieltjes measure of `f`, for `c ≥ 0`. -/
theorem stieltjesMeasureOfMono_const_mul {c : ℝ} (hc : 0 ≤ c) (f : R → ℝ) :
    stieltjesMeasureOfMono (fun x ↦ c * f x) = ofReal c • stieltjesMeasureOfMono f := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  lift c to ℝ≥0 using hc.le
  by_cases hf : Monotone f ∧ IsRightContinuous f
  · obtain ⟨F, rfl⟩ : ∃ F : StieltjesFunction R, ⇑F = f :=
      ⟨.ofMonotone hf.1 hf.2, StieltjesFunction.coe_ofMonotone hf.1 hf.2⟩
    have hcF : (fun x ↦ (c : ℝ) * F x) = ⇑(c • F) := by
      ext x
      simp [NNReal.smul_def]
    rw [hcF, StieltjesFunction.stieltjesMeasureOfMono_eq,
      StieltjesFunction.stieltjesMeasureOfMono_eq, StieltjesFunction.toMeasure_smul,
      ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul]
  · rw [stieltjesMeasureOfMono_of_not hf, smul_zero, stieltjesMeasureOfMono_of_not]
    refine fun h ↦ hf ⟨fun a b hab ↦ ?_, ?_⟩
    · exact (mul_le_mul_iff_of_pos_left hc).1 (h.1 hab)
    · simpa [Pi.mul_def, ← mul_assoc, inv_mul_cancel₀ hc.ne'] using
        (IsRightContinuous.const (c := (c : ℝ)⁻¹)).mul h.2

/-- The Stieltjes measure of `f` is invariant under subtracting a constant from `f`. -/
@[simp]
theorem stieltjesMeasureOfMono_sub_const (f : R → ℝ) (c : ℝ) :
    stieltjesMeasureOfMono (fun x ↦ f x - c) = stieltjesMeasureOfMono f := by
  by_cases hf : Monotone f ∧ IsRightContinuous f
  · have hfc : Monotone fun x ↦ f x - c := fun a b hab ↦ sub_le_sub_right (hf.1 hab) c
    have hfc_rc : IsRightContinuous fun x ↦ f x - c := hf.2.sub IsRightContinuous.const
    rw [hfc.stieltjesMeasureOfMono_eq_toMeasure hfc_rc,
      hf.1.stieltjesMeasureOfMono_eq_toMeasure hf.2]
    exact StieltjesFunction.toMeasure_eq_of_sub_eq fun a b ↦ by simp
  · rw [stieltjesMeasureOfMono_of_not hf, stieltjesMeasureOfMono_of_not]
    refine fun h ↦ hf ⟨fun a b hab ↦ by simpa using h.1 hab, ?_⟩
    simpa [Pi.add_def] using h.2.add (IsRightContinuous.const (c := c))

/-- The Stieltjes measure of the jump function `c 1_{[r, ∞)}`, for `c ≥ 0` and `r` not a bottom
element, is `c` times the Dirac mass at `r`. -/
theorem stieltjesMeasureOfMono_indicator_Ici [CompactIccSpace R] {r : R} (hr : ¬ IsBot r) {c : ℝ}
    (hc : 0 ≤ c) :
    stieltjesMeasureOfMono ((Ici r).indicator fun _ ↦ c) = ofReal c • Measure.dirac r := by
  have h_rc : IsRightContinuous ((Ici r).indicator fun _ ↦ c) := by
    classical
    convert (isCadlag_ite_le r c 0).isRightContinuous using 2 with t
    exact indicator_apply _ _ _
  refine (((IsUpperSet.Ici r).monotone_indicator monotoneOn_const fun _ _ ↦ hc)
    |>.eq_stieltjesMeasureOfMono_of_measure_Ioc h_rc (fun a b hab ↦ ?_) ?_).symm
  · rcases lt_or_ge a r with ha | ha
    · rcases le_or_gt r b with hb | hb
      · simp [ha, hb, ha.not_ge]
      · simp [hb.not_ge, ha.not_ge]
    · simp [ha, ha.not_gt, ha.trans hab.le]
  · have : r ∉ (botSet : Set R) := hr
    simp [measurableSet_botSet, this]

/-- If `X t` is measurable for every `t` and the paths of `X` are monotone and right-continuous,
then the Stieltjes measures of the paths of `X` form a measurable family. -/
theorem measurable_stieltjesMeasureOfMono [CompactIccSpace R] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : R → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hX_mono : ∀ ω, Monotone (X · ω))
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω) := by
  simp_rw [fun ω ↦ (hX_mono ω).stieltjesMeasureOfMono_eq_toMeasure (hX_rc ω)]
  exact StieltjesFunction.measurable_toMeasure fun t ↦ by
    simpa only [StieltjesFunction.coe_ofMonotone] using hX t

/-- For a family `A` of monotone right-continuous functions, the restriction to `(a, b]` of their
Stieltjes measures is a measurable family if the evaluations at the points of `[a, b]` are
measurable. -/
theorem measurable_restrict_stieltjesMeasureOfMono_Ioc [CompactIccSpace R] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {A : R → Ω → ℝ} {a b : R} (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA : ∀ t ∈ Icc a b, Measurable (A t)) :
    Measurable fun ω ↦ (stieltjesMeasureOfMono (A · ω)).restrict (Ioc a b) := by
  simp_rw [fun ω ↦ (hA_mono ω).stieltjesMeasureOfMono_eq_toMeasure (hA_rc ω)]
  exact StieltjesFunction.measurable_restrict_toMeasure_Ioc fun t ht ↦ by
    simpa only [StieltjesFunction.coe_ofMonotone] using hA t ht

end TauCeti
