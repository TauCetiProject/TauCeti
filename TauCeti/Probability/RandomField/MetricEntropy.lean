/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.RandomField.CanonicalDist

/-!
# Covering numbers and the entropy integral of a random field

For a real random field `f : T → Ω → ℝ` under a measure `P`, with canonical distance
`d = TauCeti.canonicalDist f P`, this file defines the quantities measuring the size of `T`
for `d` on which the sample-path theory of Gaussian fields rests:

* `TauCeti.canonicalCoveringNumber f P ε`: the covering number `N(ε)`, the least number of
  closed `d`-balls of radius `ε` centred in `T` that cover `T`, valued in `ℕ∞` and `⊤` when no
  finite cover exists;
* `TauCeti.sqrtEntropy f P ε`: the square root `H(ε)^{1/2} = (log N(ε))^{1/2}` of the metric
  entropy, valued in `ℝ≥0∞` and `⊤` exactly where `N(ε) = ⊤`;
* `TauCeti.canonicalDiam f P`: the diameter `sup d(s, t)` of `T`, valued in `ℝ≥0∞`;
* `TauCeti.entropyIntegral f P δ`: the entropy integral `∫_0^δ H(ε)^{1/2} dε`, a lower
  Lebesgue integral valued in `ℝ≥0∞`.

These quantities have their intended meaning only for second-order fields: `canonicalDist`
takes the junk value `0` on increments `f s − f t` that are not square integrable, so for other
fields they can degenerate (for instance the diameter can be `0`, giving `N(ε) = 1` and a zero
entropy integral).

The entropy integral is the quantity in Dudley's bound on the expected supremum of a centred
Gaussian field and in the continuity criteria derived from it.

## Main results

* `TauCeti.canonicalCoveringNumber_antitone`: `N` is antitone.
* `TauCeti.canonicalCoveringNumber_eq_one`: `N(ε) = 1` for nonempty `T` and `ε ≥ diam T`.
* `TauCeti.canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top`: a finite entropy
  integral up to `diam T / 2` forces `N(ε) < ⊤` for every `ε > 0`; more generally
  `TauCeti.entropyIntegral_eq_top_of_canonicalCoveringNumber_eq_top`: if `N(ε) = ⊤` for some
  `ε > 0`, the entropy integral up to every `δ > 0` is `⊤`.
* `TauCeti.tendsto_entropyIntegral_nhds_zero`: a finite entropy integral up to `diam T / 2`
  makes `J(δ)` tend to `0` as `δ → 0`.
* `TauCeti.exists_cover_card_eq_canonicalCoveringNumber`: a finite covering number is attained
  by a cover.
* `TauCeti.canonicalCoveringNumber_le_card_of_isCover`: on a subset of a pseudometric space where
  the canonical distance is controlled at distance `r`, an `r`-cover bounds `N(ε)`.
* `TauCeti.IsSecondOrderField.canonicalDiam_lt_top_of_canonicalCoveringNumber_lt_top`: for a
  second-order field, a finite covering number at one radius forces a finite diameter.
* `TauCeti.IsSecondOrderField.canonicalDiam_lt_top_of_entropyIntegral_lt_top`: for a
  second-order field, a finite entropy integral up to `diam T / 2` forces a finite diameter.
* `TauCeti.entropyIntegral_eq_of_canonicalDiam_le`: the entropy integral does not grow beyond
  the diameter.
* `TauCeti.IsSecondOrderField.canonicalCoveringNumber_eq_coveringNumber`: for a second-order
  field and `ε ≥ 0`, `N(ε)` is Mathlib's `Metric.coveringNumber` of `T` for the canonical
  pseudometric, so Mathlib's comparisons with packing numbers apply.
* `TauCeti.exists_card_eq_of_le_canonicalCoveringNumber`: a covering number `N(ε) ≥ n` at a
  radius `ε ≥ 0` yields `n` points pairwise at canonical distance greater than `ε`.
* `TauCeti.IsSecondOrderField.canonicalCoveringNumber_le_mul`: `N(a) ≤ N(R) M` when every subset
  of a closed ball of radius `R` whose points are pairwise farther apart than `a` has at most `M`
  points.

## References

* R. J. Adler, J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Definition 1.3.2
  and (1.3.4), pp. 13–14.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {f : T → Ω → ℝ} {P : Measure Ω}

/-! ### The diameter -/

/-- The diameter `sup_{s, t} d(s, t)` of the index set of a field `f` for its canonical
pseudometric `d`, in `[0, ∞]`. It is infinite only when `d` is unbounded; increments that are
not square integrable contribute the junk value `d = 0` rather than `∞`. -/
def canonicalDiam (f : T → Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ (s : T) (t : T), ENNReal.ofReal (canonicalDist f P s t)

theorem ofReal_canonicalDist_le_canonicalDiam (s t : T) :
    ENNReal.ofReal (canonicalDist f P s t) ≤ canonicalDiam f P :=
  le_iSup₂ (f := fun s t ↦ ENNReal.ofReal (canonicalDist f P s t)) s t

theorem canonicalDiam_le_iff {r : ℝ≥0∞} :
    canonicalDiam f P ≤ r ↔ ∀ s t, ENNReal.ofReal (canonicalDist f P s t) ≤ r :=
  iSup₂_le_iff

/-- If the canonical diameter is at most `ε ≥ 0`, every canonical distance is at most `ε`. -/
theorem canonicalDist_le_of_canonicalDiam_le {ε : ℝ} (hε : 0 ≤ ε)
    (h : canonicalDiam f P ≤ ENNReal.ofReal ε) (s t : T) : canonicalDist f P s t ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff hε).mp ((ofReal_canonicalDist_le_canonicalDiam s t).trans h)

/-- For a second-order field, the canonical diameter is Mathlib's `Metric.ediam` of `T` for the
canonical pseudometric. -/
theorem IsSecondOrderField.canonicalDiam_eq_ediam (hf : IsSecondOrderField f P) :
    letI := hf.canonicalPseudoMetricSpace
    canonicalDiam f P = Metric.ediam (univ : Set T) := by
  let := hf.canonicalPseudoMetricSpace
  refine eq_of_forall_ge_iff fun r ↦ ?_
  simp only [canonicalDiam_le_iff, Metric.ediam_le_iff, mem_univ, forall_const, edist_dist,
    hf.dist_eq_canonicalDist]

/-! ### Covering numbers -/

/-- The **covering number** `N(ε)` of the index set of a field `f` for its canonical
pseudometric `d`: the least number of closed `d`-balls of radius `ε`, centred in `T`, that
cover `T`, and `⊤` when there is no finite cover. -/
def canonicalCoveringNumber (f : T → Ω → ℝ) (P : Measure Ω) (ε : ℝ) : ℕ∞ :=
  ⨅ (C : Finset T) (_ : ∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε), (C.card : ℕ∞)

/-- A finite cover by closed balls of radius `ε` bounds the covering number. -/
theorem canonicalCoveringNumber_le_card {ε : ℝ} {C : Finset T}
    (hC : ∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε) :
    canonicalCoveringNumber f P ε ≤ C.card :=
  iInf₂_le C hC

theorem le_canonicalCoveringNumber_iff {ε : ℝ} {n : ℕ∞} :
    n ≤ canonicalCoveringNumber f P ε ↔
      ∀ C : Finset T, (∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε) → n ≤ C.card :=
  le_iInf₂_iff

/-- The covering number is less than `n` exactly when there is a cover by fewer than `n` closed
balls of radius `ε`. -/
theorem canonicalCoveringNumber_lt_iff {ε : ℝ} {n : ℕ∞} :
    canonicalCoveringNumber f P ε < n ↔
      ∃ C : Finset T, (∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε) ∧ (C.card : ℕ∞) < n := by
  simp [canonicalCoveringNumber, iInf_lt_iff]

/-- The covering number is finite exactly when there is a finite cover. -/
theorem canonicalCoveringNumber_lt_top_iff {ε : ℝ} :
    canonicalCoveringNumber f P ε < ⊤ ↔
      ∃ C : Finset T, ∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε := by
  simp [canonicalCoveringNumber_lt_iff]

/-- The covering number `N` is antitone in the radius. -/
theorem canonicalCoveringNumber_antitone : Antitone (canonicalCoveringNumber f P) :=
  fun _ _ hεε' ↦ le_canonicalCoveringNumber_iff.mpr fun _ hC ↦
    canonicalCoveringNumber_le_card fun t ↦ (hC t).imp fun _ hc ↦ ⟨hc.1, hc.2.trans hεε'⟩

@[simp]
theorem canonicalCoveringNumber_of_isEmpty [IsEmpty T] (ε : ℝ) :
    canonicalCoveringNumber f P ε = 0 :=
  nonpos_iff_eq_zero.mp <| (canonicalCoveringNumber_le_card (C := ∅) isEmptyElim).trans_eq (by simp)

/-- No closed ball of negative radius is nonempty, so the covering number of a nonempty index
set at a negative radius is `⊤`. -/
theorem canonicalCoveringNumber_of_neg [Nonempty T] {ε : ℝ} (hε : ε < 0) :
    canonicalCoveringNumber f P ε = ⊤ := by
  rw [← not_lt_top_iff, canonicalCoveringNumber_lt_top_iff]
  rintro ⟨C, hC⟩
  obtain ⟨c, -, hc⟩ := hC (Classical.arbitrary T)
  exact (canonicalDist_nonneg f P _ c).not_gt (hc.trans_lt hε)

/-- A nonempty index set needs at least one ball to be covered. -/
theorem one_le_canonicalCoveringNumber [Nonempty T] (ε : ℝ) : 1 ≤ canonicalCoveringNumber f P ε :=
  le_canonicalCoveringNumber_iff.mpr fun C hC ↦ by
    obtain ⟨c, hc, -⟩ := hC (Classical.arbitrary T)
    exact_mod_cast Finset.one_le_card.mpr ⟨c, hc⟩

/-- A nonempty index set is covered by a single ball of any radius `ε ≥ diam T`. -/
theorem canonicalCoveringNumber_eq_one [Nonempty T] {ε : ℝ} (hε : 0 ≤ ε)
    (h : canonicalDiam f P ≤ ENNReal.ofReal ε) : canonicalCoveringNumber f P ε = 1 := by
  obtain t₀ := Classical.arbitrary T
  refine le_antisymm ?_ (one_le_canonicalCoveringNumber ε)
  simpa using canonicalCoveringNumber_le_card (C := {t₀}) fun t ↦
    ⟨t₀, Finset.mem_singleton_self _, canonicalDist_le_of_canonicalDiam_le hε h t t₀⟩

/-- A finite covering number is attained: if `N(ε) < ⊤`, there is a cover of `T` by exactly
`N(ε)` closed balls of radius `ε` centred in `T`. -/
theorem exists_cover_card_eq_canonicalCoveringNumber {ε : ℝ}
    (h : canonicalCoveringNumber f P ε ≠ ⊤) :
    ∃ C : Finset T, (∀ t, ∃ c ∈ C, canonicalDist f P t c ≤ ε) ∧
      (C.card : ℕ∞) = canonicalCoveringNumber f P ε := by
  obtain ⟨C, hC, hcard⟩ := canonicalCoveringNumber_lt_iff.mp (ENat.lt_add_one_iff h |>.mpr le_rfl)
  exact ⟨C, hC, le_antisymm (Order.le_of_lt_add_one hcard) (canonicalCoveringNumber_le_card hC)⟩

/-- For a second-order field, if a single ball of radius `ε` covers `T`, the diameter of `T` is
at most `2ε`. -/
theorem IsSecondOrderField.canonicalDiam_le_of_canonicalCoveringNumber_le_one
    (hf : IsSecondOrderField f P) {ε : ℝ} (h : canonicalCoveringNumber f P ε ≤ 1) :
    canonicalDiam f P ≤ ENNReal.ofReal (2 * ε) := by
  obtain ⟨C, hC, hcard⟩ :=
    canonicalCoveringNumber_lt_iff.mp (h.trans_lt (by norm_num : (1 : ℕ∞) < 2))
  have hC1 : C.card ≤ 1 := by
    have : C.card < 2 := by exact_mod_cast hcard
    omega
  refine canonicalDiam_le_iff.mpr fun s t ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨c, hc, hsc⟩ := hC s
  obtain ⟨c', hc', htc⟩ := hC t
  obtain rfl : c = c' := Finset.card_le_one.mp hC1 c hc c' hc'
  linarith [hf.canonicalDist_triangle s c t, canonicalDist_comm f P c t]

/-- A metric cover controls the canonical covering number: if `S` is a subset of a pseudometric
space and points of `S` at distance at most `r` are at canonical distance at most `ε`, then a
finite `r`-cover of `S` by points of `S` bounds the covering number `N(ε)` of `S` by its
cardinality. -/
theorem canonicalCoveringNumber_le_card_of_isCover {X : Type*} [PseudoMetricSpace X]
    {f : X → Ω → ℝ} {S : Set X} {ε : ℝ} {r : ℝ≥0} {N : Finset X} (hNS : (N : Set X) ⊆ S)
    (hN : Metric.IsCover r S N)
    (h : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ r → canonicalDist f P s t ≤ ε) :
    canonicalCoveringNumber (fun t : S ↦ f t) P ε ≤ N.card := by
  classical
  refine (canonicalCoveringNumber_le_card (C := N.subtype (· ∈ S)) fun t ↦ ?_).trans ?_
  · obtain ⟨c, hcN, hc⟩ :=
      mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp hN t.property)
    refine ⟨⟨c, hNS hcN⟩, Finset.mem_subtype.mpr hcN, ?_⟩
    rw [canonicalDist_comp]
    exact h t t.property c (hNS hcN) (Metric.mem_closedBall.mp hc)
  · exact_mod_cast (Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)

/-- For a second-order field, a finite covering number at a single radius forces a finite
diameter: `T` is a finite union of closed balls for the canonical pseudometric. -/
theorem IsSecondOrderField.canonicalDiam_lt_top_of_canonicalCoveringNumber_lt_top
    (hf : IsSecondOrderField f P) {ε : ℝ} (h : canonicalCoveringNumber f P ε < ⊤) :
    canonicalDiam f P < ⊤ := by
  let := hf.canonicalPseudoMetricSpace
  obtain ⟨C, hC⟩ := canonicalCoveringNumber_lt_top_iff.mp h
  have hb : Bornology.IsBounded (univ : Set T) :=
    ((Bornology.isBounded_biUnion_finset C).mpr fun c _ ↦ Metric.isBounded_closedBall (x := c)
      (r := ε)).subset fun t _ ↦ mem_iUnion₂.mpr ((hC t).imp fun _ hc ↦
        ⟨hc.1, Metric.mem_closedBall.mpr ((hf.dist_eq_canonicalDist _ _).trans_le hc.2)⟩)
  rw [hf.canonicalDiam_eq_ediam, lt_top_iff_ne_top]
  exact Metric.isBounded_iff_ediam_ne_top.mp hb

/-! ### The square root of the metric entropy -/

/-- The square root of the metric entropy, `H(ε)^{1/2} = (log N(ε))^{1/2}`, with value `⊤`
when `N(ε) = ⊤`. -/
def sqrtEntropy (f : T → Ω → ℝ) (P : Measure Ω) (ε : ℝ) : ℝ≥0∞ :=
  if canonicalCoveringNumber f P ε = ⊤ then ⊤
  else ENNReal.ofReal √(Real.log (canonicalCoveringNumber f P ε).toNat)

@[simp]
theorem sqrtEntropy_eq_top_iff {ε : ℝ} :
    sqrtEntropy f P ε = ⊤ ↔ canonicalCoveringNumber f P ε = ⊤ := by
  unfold sqrtEntropy
  split_ifs with h <;> simp [h]

theorem sqrtEntropy_of_ne_top {ε : ℝ} (h : canonicalCoveringNumber f P ε ≠ ⊤) :
    sqrtEntropy f P ε = ENNReal.ofReal √(Real.log (canonicalCoveringNumber f P ε).toNat) := by
  simp [sqrtEntropy, h]

/-- A lower bound `n ≤ N(ε)` on the covering number gives the lower bound `(log n)^{1/2}` on
`H(ε)^{1/2}`. -/
theorem ofReal_sqrt_log_le_sqrtEntropy {ε : ℝ} {n : ℕ}
    (h : (n : ℕ∞) ≤ canonicalCoveringNumber f P ε) :
    ENNReal.ofReal √(Real.log n) ≤ sqrtEntropy f P ε := by
  by_cases hN : canonicalCoveringNumber f P ε = ⊤
  · exact (sqrtEntropy_eq_top_iff.mpr hN).symm ▸ le_top
  rw [sqrtEntropy_of_ne_top hN]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have hn : n ≤ (canonicalCoveringNumber f P ε).toNat := by
    simpa using ENat.toNat_le_toNat h hN
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simpa using Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hn)

/-- `H^{1/2}` is antitone in the radius. -/
theorem sqrtEntropy_antitone : Antitone (sqrtEntropy f P) := by
  intro ε ε' hεε'
  have hle := canonicalCoveringNumber_antitone (f := f) (P := P) hεε'
  by_cases h' : canonicalCoveringNumber f P ε' = ⊤
  · exact (sqrtEntropy_eq_top_iff.mpr (top_unique (h' ▸ hle))).symm ▸ le_top
  rw [sqrtEntropy_of_ne_top h']
  exact ofReal_sqrt_log_le_sqrtEntropy ((ENat.natCast_toNat h').trans_le hle)

/-- `H(ε)^{1/2} = 0` once `ε ≥ diam T`. -/
theorem sqrtEntropy_eq_zero_of_canonicalDiam_le {ε : ℝ} (hε : 0 ≤ ε)
    (h : canonicalDiam f P ≤ ENNReal.ofReal ε) : sqrtEntropy f P ε = 0 := by
  cases isEmpty_or_nonempty T
  · simp [sqrtEntropy]
  · simp [sqrtEntropy, canonicalCoveringNumber_eq_one hε h]

/-! ### The entropy integral -/

/-- The **entropy integral** `∫_0^δ H(ε)^{1/2} dε` of a field, for `δ ∈ [0, ∞]`, as a lower
Lebesgue integral. -/
def entropyIntegral (f : T → Ω → ℝ) (P : Measure Ω) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ}, sqrtEntropy f P ε

theorem entropyIntegral_def (f : T → Ω → ℝ) (P : Measure Ω) (δ : ℝ≥0∞) :
    entropyIntegral f P δ = ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ}, sqrtEntropy f P ε :=
  (rfl)

theorem entropyIntegral_mono : Monotone (entropyIntegral f P) :=
  fun _ _ hδ ↦ lintegral_mono_set fun _ hε ↦ ⟨hε.1, hε.2.trans hδ⟩

/-- A lower bound `c ≤ H(ε)^{1/2}` on `(0, b]` gives the lower bound `c b` for the entropy
integral up to any `δ ≥ b`. -/
theorem mul_ofReal_le_entropyIntegral {c : ℝ≥0∞} {b : ℝ} {δ : ℝ≥0∞}
    (hb : ENNReal.ofReal b ≤ δ) (h : ∀ ε ∈ Ioc 0 b, c ≤ sqrtEntropy f P ε) :
    c * ENNReal.ofReal b ≤ entropyIntegral f P δ :=
  calc c * ENNReal.ofReal b = ∫⁻ _ in Ioc 0 b, c := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ ≤ ∫⁻ ε in Ioc 0 b, sqrtEntropy f P ε := setLIntegral_mono' measurableSet_Ioc h
    _ ≤ entropyIntegral f P δ :=
        lintegral_mono_set fun _ hε ↦ ⟨hε.1, (ENNReal.ofReal_le_ofReal hε.2).trans hb⟩

/-- The entropy integral does not grow beyond the diameter: `H(ε)^{1/2} = 0` for
`ε ≥ diam T`. -/
theorem entropyIntegral_eq_of_canonicalDiam_le {δ : ℝ≥0∞} (h : canonicalDiam f P ≤ δ) :
    entropyIntegral f P δ = entropyIntegral f P (canonicalDiam f P) := by
  have hS (δ : ℝ≥0∞) : MeasurableSet {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ} :=
    measurableSet_Ioi.inter (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  simp only [entropyIntegral_def, ← lintegral_indicator (hS _)]
  congr 1
  funext ε
  by_cases h₂ : 0 < ε ∧ ENNReal.ofReal ε ≤ δ
  · rw [indicator_of_mem h₂]
    by_cases h₁ : 0 < ε ∧ ENNReal.ofReal ε ≤ canonicalDiam f P
    · rw [indicator_of_mem h₁]
    · rw [indicator_of_notMem h₁]
      exact sqrtEntropy_eq_zero_of_canonicalDiam_le h₂.1.le (not_le.mp fun h' ↦ h₁ ⟨h₂.1, h'⟩).le
  · have h₁ : ¬(0 < ε ∧ ENNReal.ofReal ε ≤ canonicalDiam f P) := fun h₁ ↦
      h₂ ⟨h₁.1, h₁.2.trans h⟩
    rw [indicator_of_notMem h₂, indicator_of_notMem h₁]

/-- An infinite covering number at some radius `ε > 0` makes the entropy integral up to every
`δ > 0` infinite: `N = ⊤`, hence `H^{1/2} = ⊤`, on the interval `(0, min ε δ]`. -/
theorem entropyIntegral_eq_top_of_canonicalCoveringNumber_eq_top {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (htop : canonicalCoveringNumber f P ε = ⊤) :
    entropyIntegral f P δ = ⊤ := by
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hδ)
  have hb : 0 < min ε r := lt_min hε (ENNReal.ofReal_pos.mp hr0)
  have hle := mul_ofReal_le_entropyIntegral (f := f) (P := P) (c := ⊤)
    ((ENNReal.ofReal_le_ofReal (min_le_right ε r)).trans hr.le) fun x hx ↦
      (sqrtEntropy_eq_top_iff.mpr (top_unique (htop ▸
        canonicalCoveringNumber_antitone (hx.2.trans (min_le_left ε r))))).ge
  rw [ENNReal.top_mul (ENNReal.ofReal_pos.mpr hb).ne'] at hle
  exact top_unique hle

/-- A finite entropy integral up to `diam T / 2` forces finite covering numbers at every
positive radius. -/
theorem canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top
    (h : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) {ε : ℝ} (hε : 0 < ε) :
    canonicalCoveringNumber f P ε < ⊤ := by
  cases isEmpty_or_nonempty T
  · simp
  rcases eq_or_ne (canonicalDiam f P) 0 with h0 | h0
  · rw [canonicalCoveringNumber_eq_one hε.le (by rw [h0]; positivity)]
    exact ENat.one_lt_top
  exact lt_top_iff_ne_top.mpr fun htop ↦ h.ne
    (entropyIntegral_eq_top_of_canonicalCoveringNumber_eq_top (ENNReal.half_pos h0).ne' hε htop)

/-- The entropy integral up to `0` vanishes. -/
@[simp]
theorem entropyIntegral_zero : entropyIntegral f P 0 = 0 := by
  have : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ 0} = ∅ :=
    eq_empty_of_forall_notMem fun ε hε ↦ (ENNReal.ofReal_pos.mpr hε.1).not_ge hε.2
  rw [entropyIntegral_def, this, Measure.restrict_empty, lintegral_zero_measure]

/-- A finite entropy integral up to `diam T / 2` makes the entropy integral `J(δ)` tend to `0`
as `δ → 0`. -/
theorem tendsto_entropyIntegral_nhds_zero (h : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    Tendsto (entropyIntegral f P) (𝓝 0) (𝓝 0) := by
  set s : ℝ≥0∞ → Set ℝ := fun δ ↦ {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ}
  have hs (δ : ℝ≥0∞) : MeasurableSet (s δ) :=
    measurableSet_Ioi.inter (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  rcases eq_or_ne (canonicalDiam f P) 0 with h0 | h0
  · -- A zero diameter makes `H(ε)^{1/2}` vanish for every `ε ≥ 0`.
    have hJ (δ : ℝ≥0∞) : entropyIntegral f P δ = 0 := by
      rw [entropyIntegral_eq_of_canonicalDiam_le (h0 ▸ (zero_le : 0 ≤ δ)), h0, entropyIntegral_zero]
    rw [show entropyIntegral f P = fun _ ↦ 0 from funext hJ]
    exact tendsto_const_nhds
  set D := canonicalDiam f P / 2
  -- Below `D` the entropy integral is a set integral for the finite measure
  -- `H(ε)^{1/2} dε` on `s D`, and `s δ` has Lebesgue measure at most `δ`.
  have hvol (δ : ℝ≥0∞) : volume (s δ) ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | hδ
    · exact le_top
    calc volume (s δ) ≤ volume (Ioc 0 δ.toReal) := measure_mono fun ε hε ↦
          ⟨hε.1, (ENNReal.ofReal_le_iff_le_toReal hδ).mp hε.2⟩
      _ = δ := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hδ]
  have hlim : Tendsto (fun δ ↦ ∫⁻ ε in s δ, sqrtEntropy f P ε ∂(volume.restrict (s D)))
      (𝓝 0) (𝓝 0) := by
    refine tendsto_setLIntegral_zero (by rw [← entropyIntegral_def]; exact h.ne) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_id
      (fun _ ↦ zero_le) fun δ ↦ ?_
    exact (Measure.restrict_apply_le _ _).trans (hvol δ)
  refine hlim.congr' ?_
  filter_upwards [ge_mem_nhds (ENNReal.half_pos h0)] with δ hδ
  have hsD : s δ ⊆ s D := fun ε hε ↦ ⟨hε.1, hε.2.trans hδ⟩
  rw [Measure.restrict_restrict (hs δ), inter_eq_left.mpr hsD, entropyIntegral_def]

/-- For a second-order field, a finite entropy integral up to `diam T / 2` forces a finite
diameter: it forces a finite covering number at radius `1`. -/
theorem IsSecondOrderField.canonicalDiam_lt_top_of_entropyIntegral_lt_top
    (hf : IsSecondOrderField f P) (h : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    canonicalDiam f P < ⊤ :=
  hf.canonicalDiam_lt_top_of_canonicalCoveringNumber_lt_top
    (canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top h one_pos)

/-- For a second-order field and `ε ≥ 0`, the covering number `N(ε)` is Mathlib's
`Metric.coveringNumber` of `T` for the canonical pseudometric. -/
theorem IsSecondOrderField.canonicalCoveringNumber_eq_coveringNumber
    (hf : IsSecondOrderField f P) {ε : ℝ} (hε : 0 ≤ ε) :
    letI := hf.canonicalPseudoMetricSpace
    canonicalCoveringNumber f P ε = Metric.coveringNumber ε.toNNReal (univ : Set T) := by
  let := hf.canonicalPseudoMetricSpace
  have key (t c : T) : edist t c ≤ ε.toNNReal ↔ canonicalDist f P t c ≤ ε := by
    rw [edist_dist, hf.dist_eq_canonicalDist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_le_ofReal_iff hε]
  refine le_antisymm (le_iInf₂ fun C _ ↦ le_iInf fun hC ↦ ?_) (le_iInf₂ fun C hC ↦ ?_)
  · rcases C.finite_or_infinite with hfin | hinf
    · rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard]
      refine canonicalCoveringNumber_le_card fun t ↦ ?_
      obtain ⟨c, hc, htc⟩ := hC (mem_univ t)
      exact ⟨c, hfin.mem_toFinset.mpr hc, (key t c).mp htc⟩
    · rw [hinf.encard_eq]
      exact le_top
  · have hcov : Metric.IsCover ε.toNNReal univ (C : Set T) := fun t _ ↦
      let ⟨c, hc, htc⟩ := hC t
      ⟨c, hc, (key t c).mpr htc⟩
    simpa using hcov.coveringNumber_le_encard (subset_univ _)

/-- A covering number `N(ε) ≥ n` at a radius `ε ≥ 0` yields `n` points of `T` at canonical
distance greater than `ε` from each other: a set of fewer than `N(ε)` points is not an
`ε`-cover, so some point is farther than `ε` from all of them. The hypothesis `ε ≥ 0` is needed:
for `ε < 0` and nonempty `T` the covering number is `⊤`, even for a single point. -/
theorem exists_card_eq_of_le_canonicalCoveringNumber {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (h : (n : ℕ∞) ≤ canonicalCoveringNumber f P ε) :
    ∃ F : Finset T, F.card = n ∧ ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ε < canonicalDist f P s t := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨F, hcard, hF⟩ := ih ((Nat.cast_le.mpr n.le_succ).trans h)
    obtain ⟨t, ht⟩ : ∃ t, ∀ c ∈ F, ε < canonicalDist f P t c := by
      by_contra! hcov
      have := h.trans (canonicalCoveringNumber_le_card hcov)
      rw [hcard, Nat.cast_le] at this
      omega
    have htF : t ∉ F := fun htF ↦ by simpa using (ht t htF).trans_le' hε
    refine ⟨insert t F, by rw [Finset.card_insert_of_notMem htF, hcard], fun s hs u hu hsu ↦ ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs' <;> rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact absurd rfl hsu
    · exact ht u hu'
    · exact canonicalDist_comm f P _ s ▸ ht s hs'
    · exact hF s hs' u hu' hsu

/-- **Covering numbers at two scales.** For a second-order field, if every finite subset of a
closed ball of radius `R ≥ 0` whose points are pairwise at canonical distance greater than
`a ≥ 0` has at most `M` points, then `N(a) ≤ N(R) M`. A maximal such subset of each ball of a
minimal `R`-cover is an `a`-cover of that ball. -/
theorem IsSecondOrderField.canonicalCoveringNumber_le_mul (hf : IsSecondOrderField f P) {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) {M : ℕ}
    (hM : ∀ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) →
      (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) → C.card ≤ M) :
    canonicalCoveringNumber f P a ≤ canonicalCoveringNumber f P R * M := by
  classical
  cases isEmpty_or_nonempty T
  · simp
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hM1 : 1 ≤ M := by simpa using hM t₀ {t₀} (by simpa using hR) (by simp)
  by_cases hN : canonicalCoveringNumber f P R = ⊤
  · rw [hN, ENat.top_mul (by exact_mod_cast (by omega : M ≠ 0))]
    exact le_top
  obtain ⟨K, hK, hKcard⟩ := exists_cover_card_eq_canonicalCoveringNumber hN
  let := hf.canonicalPseudoMetricSpace
  have hsep (s u : T) : ((a.toNNReal : ℝ≥0) : ℝ≥0∞) < edist s u ↔ a < canonicalDist f P s u := by
    rw [edist_dist, hf.dist_eq_canonicalDist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]
  -- Every `a`-separated subset of a ball of radius `R` has at most `M` points.
  have hpack (k : T) : Metric.packingNumber a.toNNReal (Metric.closedBall k R) ≤ M := by
    refine iSup₂_le fun C hCsub ↦ iSup_le fun hCsep ↦ ?_
    have hfin (D : Finset T) (hD : ↑D ⊆ C) : D.card ≤ M :=
      hM k D (fun c hc ↦ Metric.mem_closedBall.mp (hCsub (hD hc)))
        fun s hs u hu hsu ↦ (hsep s u).mp (hCsep (hD hs) (hD hu) hsu)
    rcases C.finite_or_infinite with hC | hC
    · rw [← hC.coe_toFinset, encard_coe_eq_coe_finsetCard]
      exact_mod_cast hfin _ (by simp)
    · obtain ⟨D, hD, hDcard⟩ := hC.exists_subset_card_eq (M + 1)
      exact absurd (hfin D hD) (by omega)
  have hne (k : T) : Metric.packingNumber a.toNNReal (Metric.closedBall k R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top M) (hpack k)
  have hfin (k : T) : (Metric.maximalSeparatedSet a.toNNReal (Metric.closedBall k R)).Finite :=
    encard_ne_top_iff.mp (by rw [Metric.encard_maximalSeparatedSet (hne k)]; exact hne k)
  -- The maximal separated subsets of the balls of a minimal `R`-cover form an `a`-cover.
  refine (canonicalCoveringNumber_le_card (C := K.biUnion fun k ↦ (hfin k).toFinset)
    fun t ↦ ?_).trans ?_
  · obtain ⟨k, hk, htk⟩ := hK t
    obtain ⟨c, hc, htc⟩ := Metric.isCover_maximalSeparatedSet (hne k)
      (Metric.mem_closedBall.mpr ((hf.dist_eq_canonicalDist t k).trans_le htk))
    refine ⟨c, Finset.mem_biUnion.mpr ⟨k, hk, (hfin k).mem_toFinset.mpr hc⟩, ?_⟩
    have htc' : edist t c ≤ a.toNNReal := htc
    rwa [edist_dist, hf.dist_eq_canonicalDist, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_le_ofReal_iff ha] at htc'
  · calc ((K.biUnion fun k ↦ (hfin k).toFinset).card : ℕ∞)
        ≤ ∑ k ∈ K, ((hfin k).toFinset.card : ℕ∞) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ K, (M : ℕ∞) := Finset.sum_le_sum fun k _ ↦ by
          rw [← encard_coe_eq_coe_finsetCard, Finite.coe_toFinset,
            Metric.encard_maximalSeparatedSet (hne k)]
          exact hpack k
      _ = canonicalCoveringNumber f P R * M := by rw [Finset.sum_const, nsmul_eq_mul, hKcard]

end TauCeti
