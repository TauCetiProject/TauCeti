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
import Mathlib.Basic.Rel.Cover
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Basic.Rel.Separated
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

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
* `TauCeti.entropyIntegral_eq_zero_of_canonicalDiam_eq_zero`: the entropy integral vanishes when
  the diameter does.
* `TauCeti.canonicalDiam_sub_const`, `TauCeti.canonicalCoveringNumber_sub_const`,
  `TauCeti.sqrtEntropy_sub_const` and `TauCeti.entropyIntegral_sub_const`: subtracting the same
  random variable from every value of a field changes none of these quantities.
* `TauCeti.IsSecondOrderField.canonicalCoveringNumber_eq_coveringNumber`: for a second-order
  field and `ε ≥ 0`, `N(ε)` is Mathlib's `Metric.coveringNumber` of `T` for the canonical
  pseudometric, so Mathlib's comparisons with packing numbers apply.
* `TauCeti.exists_card_eq_of_le_canonicalCoveringNumber`: a covering number `N(ε) ≥ n` at a
  radius `ε ≥ 0` yields `n` points pairwise at canonical distance greater than `ε`.
* `TauCeti.canonicalCoveringNumber_le_mul`: for `a, R ≥ 0`, `N(a) ≤ N(R) M` when every finite
  subset of a closed ball of radius `R` whose points are pairwise farther apart than `a` has at
  most `M` points; `TauCeti.exists_card_eq_max_separated` gives the least such `M` when the sizes
  of these subsets are bounded.
* `TauCeti.sqrtEntropy_le_add`: `N(b) ≤ N(c) m` gives `H(b)^{1/2} ≤ H(c)^{1/2} + (log m)^{1/2}`.
* `TauCeti.entropyIntegral_le_tsum`: for `q < 1` and `R` above the diameter, the entropy
  integral is at most `∑ R qⁿ H(R qⁿ⁺¹)^{1/2}`; `TauCeti.entropyIntegral_le_inv_one_sub_mul_tsum`
  bounds it by `(1 - q)⁻¹ ∑ R qⁿ (log m n)^{1/2}` when also `N(R qⁿ⁺¹) ≤ N(R qⁿ) m n`, and
  `TauCeti.entropyIntegral_le_two_mul_tsum` is the case `q ≤ 1 / 2` with the constant `2`.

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

/-- Subtracting the same random variable `c` from every value of a field does not change its
canonical diameter. -/
@[simp]
theorem canonicalDiam_sub_const (c : Ω → ℝ) :
    canonicalDiam (fun t ω ↦ f t ω - c ω) P = canonicalDiam f P := by
  simp only [canonicalDiam, canonicalDist_sub_const]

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

/-- Subtracting the same random variable `c` from every value of a field does not change its
covering numbers. -/
@[simp]
theorem canonicalCoveringNumber_sub_const (c : Ω → ℝ) (ε : ℝ) :
    canonicalCoveringNumber (fun t ω ↦ f t ω - c ω) P ε = canonicalCoveringNumber f P ε := by
  simp only [canonicalCoveringNumber, canonicalDist_sub_const]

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

/-- Subtracting the same random variable `c` from every value of a field does not change the
square root of its metric entropy. -/
@[simp]
theorem sqrtEntropy_sub_const (c : Ω → ℝ) (ε : ℝ) :
    sqrtEntropy (fun t ω ↦ f t ω - c ω) P ε = sqrtEntropy f P ε := by
  simp only [sqrtEntropy, canonicalCoveringNumber_sub_const]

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

/-- Subtracting the same random variable `c` from every value of a field does not change its
entropy integral. -/
@[simp]
theorem entropyIntegral_sub_const (c : Ω → ℝ) (δ : ℝ≥0∞) :
    entropyIntegral (fun t ω ↦ f t ω - c ω) P δ = entropyIntegral f P δ := by
  simp only [entropyIntegral_def, sqrtEntropy_sub_const]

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

/-- The entropy integral of a field whose index set has zero canonical diameter vanishes. -/
theorem entropyIntegral_eq_zero_of_canonicalDiam_eq_zero (h : canonicalDiam f P = 0)
    (δ : ℝ≥0∞) : entropyIntegral f P δ = 0 := by
  rw [entropyIntegral_eq_of_canonicalDiam_le (h.trans_le zero_le), h, entropyIntegral_zero]

/-- A finite entropy integral up to `diam T / 2` makes the entropy integral `J(δ)` tend to `0`
as `δ → 0`. -/
theorem tendsto_entropyIntegral_nhds_zero (h : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    Tendsto (entropyIntegral f P) (𝓝 0) (𝓝 0) := by
  set s : ℝ≥0∞ → Set ℝ := fun δ ↦ {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ}
  have hs (δ : ℝ≥0∞) : MeasurableSet (s δ) :=
    measurableSet_Ioi.inter (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  rcases eq_or_ne (canonicalDiam f P) 0 with h0 | h0
  · -- A zero diameter makes `H(ε)^{1/2}` vanish for every `ε ≥ 0`.
    rw [funext (entropyIntegral_eq_zero_of_canonicalDiam_eq_zero h0)]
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

/-- **Covering numbers at two scales.** If every finite subset of a closed ball of radius `R ≥ 0`
whose points are pairwise at canonical distance greater than `a ≥ 0` has at most `M` points, then
`N(a) ≤ N(R) M`. -/
theorem canonicalCoveringNumber_le_mul {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) {M : ℕ}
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
  -- The ball around each `k` has a maximal `a`-separated subset `C k`, which is an `a`-cover of
  -- the ball; it is finite because its finite subsets have at most `M` points.
  let U : SetRel T T := {p | canonicalDist f P p.1 p.2 ≤ a}
  have hU {s u : T} : (s, u) ∈ U ↔ canonicalDist f P s u ≤ a := by rw [Set.mem_ofPred_eq]
  have : U.IsRefl := ⟨fun t ↦ hU.2 (by rwa [canonicalDist_self])⟩
  have : U.IsSymm := ⟨fun s u h ↦ hU.2 (by rw [canonicalDist_comm]; exact hU.1 h)⟩
  have hmax (k : T) : ∃ C : Finset T, C.card ≤ M ∧
      ∀ t, canonicalDist f P t k ≤ R → ∃ c ∈ C, canonicalDist f P t c ≤ a := by
    obtain ⟨N, -, hN⟩ := SetRel.IsSeparated.empty.exists_le_maximal (R := U)
      (Set.empty_subset {t | canonicalDist f P t k ≤ R})
    have hcard (D : Finset T) (hD : (D : Set T) ⊆ N) : D.card ≤ M :=
      hM k D (fun c hc ↦ hN.1.1 (hD hc)) fun s hs u hu hsu ↦
        not_le.mp fun h ↦ hN.1.2 (hD hs) (hD hu) hsu (hU.2 h)
    have hfin : N.Finite := by
      by_contra hinf
      obtain ⟨D, hD, hDcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      have := hcard D hD
      omega
    lift N to Finset T using hfin
    refine ⟨N, hcard N subset_rfl, fun t ht ↦ ?_⟩
    obtain ⟨c, hc, htc⟩ := SetRel.IsCover.of_maximal_isSeparated hN ht
    exact ⟨c, hc, hU.1 htc⟩
  choose C hCcard hC using hmax
  -- The sets `C k` for the centres `k` of a minimal `R`-cover form an `a`-cover.
  refine (canonicalCoveringNumber_le_card (C := K.biUnion C) fun t ↦ ?_).trans ?_
  · obtain ⟨k, hk, htk⟩ := hK t
    obtain ⟨c, hc, htc⟩ := hC k t htk
    exact ⟨c, Finset.mem_biUnion.mpr ⟨k, hk, hc⟩, htc⟩
  · rw [← hKcard]
    exact_mod_cast Finset.card_biUnion_le_card_mul K C M fun k _ ↦ hCcard k

/-- If the finite subsets of balls of radius `R ≥ 0` whose points are pairwise farther apart than
`a` have at most `B` points, there is a largest such subset, with `m ≥ 1` points. -/
theorem exists_card_eq_max_separated [Nonempty T] {R a : ℝ} (hR : 0 ≤ R) {B : ℕ}
    (hB : ∀ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) →
      (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) → C.card ≤ B) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∃ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) ∧
        (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) ∧ C.card = m) ∧
      ∀ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) →
        (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) → C.card ≤ m := by
  set A := {k : ℕ | ∃ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) ∧
    (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) ∧ C.card = k}
  have hA : BddAbove A := ⟨B, by rintro _ ⟨t, C, h₁, h₂, rfl⟩; exact hB t C h₁ h₂⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have h1A : 1 ∈ A := ⟨t₀, {t₀}, by simpa using hR, by simp, rfl⟩
  exact ⟨sSup A, le_csSup hA h1A, Nat.sSup_mem ⟨1, h1A⟩ hA,
    fun t C h₁ h₂ ↦ le_csSup hA ⟨t, C, h₁, h₂, rfl⟩⟩

/-- `H(b)^{1/2} ≤ H(c)^{1/2} + (log m)^{1/2}` when `N(b) ≤ N(c) m`. -/
theorem sqrtEntropy_le_add {b c : ℝ} {m : ℕ}
    (h : canonicalCoveringNumber f P b ≤ canonicalCoveringNumber f P c * m) :
    sqrtEntropy f P b ≤ sqrtEntropy f P c + ENNReal.ofReal √(Real.log m) := by
  cases isEmpty_or_nonempty T
  · simp [sqrtEntropy]
  by_cases hc : canonicalCoveringNumber f P c = ⊤
  · simp [sqrtEntropy_eq_top_iff.mpr hc]
  -- `m = 0` would give `N(b) = 0`, but `N(b) ≥ 1`.
  have hm : 1 ≤ m := by
    by_contra! hm0
    rw [Nat.lt_one_iff.mp hm0, Nat.cast_zero, mul_zero] at h
    exact absurd (one_le_canonicalCoveringNumber (f := f) (P := P) b)
      (by simp [nonpos_iff_eq_zero.mp h])
  have hcn := (ENat.natCast_toNat hc).symm
  have hb : canonicalCoveringNumber f P b ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hcn]; exact_mod_cast ENat.natCast_ne_top (_ * m)) h
  have hbn := (ENat.natCast_toNat hb).symm
  set nc := (canonicalCoveringNumber f P c).toNat
  set nb := (canonicalCoveringNumber f P b).toNat
  have hnb : nb ≤ nc * m := by
    rw [hbn, hcn] at h
    exact_mod_cast h
  have hnb1 : 1 ≤ nb := by
    have := one_le_canonicalCoveringNumber (f := f) (P := P) b
    rw [hbn] at this
    exact_mod_cast this
  have hnc1 : 1 ≤ nc := by
    have := one_le_canonicalCoveringNumber (f := f) (P := P) c
    rw [hcn] at this
    exact_mod_cast this
  rw [sqrtEntropy_of_ne_top hb, sqrtEntropy_of_ne_top hc,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : Real.log nb ≤ Real.log nc + Real.log m := by
    rw [← Real.log_mul (by exact_mod_cast (by omega : nc ≠ 0))
      (by exact_mod_cast (by omega : m ≠ 0))]
    exact Real.log_le_log (by exact_mod_cast hnb1) (by exact_mod_cast hnb)
  exact (Real.sqrt_le_sqrt hlog).trans (Real.sqrt_add_le_add_sqrt _ _)

/-- The entropy integral is at most `∑_n R qⁿ H(R qⁿ⁺¹)^{1/2}` when `diam T ≤ R` and `q < 1`. -/
theorem entropyIntegral_le_tsum {R q : ℝ} (hq1 : q < 1)
    (hD : canonicalDiam f P ≤ ENNReal.ofReal R) :
    entropyIntegral f P ⊤ ≤
      ∑' n : ℕ, ENNReal.ofReal (R * q ^ n) * sqrtEntropy f P (R * q ^ (n + 1)) := by
  -- For `R ≤ 0` the diameter is `0`, and so is the entropy integral.
  rcases le_or_gt R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos hR, nonpos_iff_eq_zero] at hD
    exact (entropyIntegral_eq_zero_of_canonicalDiam_eq_zero hD ⊤).trans_le zero_le
  -- For `q < 0` the first radius `R q` is negative, so the first term is `⊤`.
  rcases lt_or_ge q 0 with hq0 | hq0
  · cases isEmpty_or_nonempty T
    · simp [entropyIntegral_def, sqrtEntropy]
    refine le_top.trans (le_of_eq_of_le ?_ (le_tsum _ 0))
    rw [canonicalCoveringNumber_of_neg (by simpa using mul_neg_of_pos_of_neg hR hq0) |>
      sqrtEntropy_eq_top_iff.mpr, pow_zero, mul_one, ENNReal.mul_top (by simpa using hR)]
  set I : ℕ → Set ℝ := fun n ↦ Ioc (R * q ^ (n + 1)) (R * q ^ n) with hI
  -- On `I n` the integrand is at most `H(R qⁿ⁺¹)^{1/2}`, and it vanishes beyond `R`.
  have hpt (ε : ℝ) (hε : 0 < ε) : sqrtEntropy f P ε ≤
      ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε := by
    rcases le_or_gt ε R with hεR | hεR
    · obtain ⟨n, hmem⟩ : ∃ n, ε ∈ I n := by
        rcases hq0.eq_or_lt with rfl | hq0
        · exact ⟨0, by simpa [hI] using ⟨hε, hεR⟩⟩
        obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hε hR)
          ((div_le_one hR).mpr hεR) hq0 hq1
        exact ⟨n, by rwa [lt_div_iff₀' hR] at hn1, by rwa [div_le_iff₀' hR] at hn2⟩
      refine le_trans ?_ (le_tsum _ n)
      rw [indicator_of_mem hmem]
      exact sqrtEntropy_antitone hmem.1.le
    · rw [sqrtEntropy_eq_zero_of_canonicalDiam_le hε.le
        (hD.trans (ENNReal.ofReal_le_ofReal hεR.le))]
      exact zero_le
  have hS : MeasurableSet {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤} :=
    measurableSet_Ioi.inter (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  rw [entropyIntegral_def]
  calc ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤}, sqrtEntropy f P ε
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤},
          ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε :=
        setLIntegral_mono' hS fun ε hε ↦ hpt ε hε.1
    _ ≤ ∫⁻ ε, ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε :=
        setLIntegral_le_lintegral _ _
    _ = ∑' n, sqrtEntropy f P (R * q ^ (n + 1)) * volume (I n) :=
        lintegral_tsum_indicator_const (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) _
    _ ≤ _ := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [mul_comm, hI, Real.volume_Ioc]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have : 0 ≤ R * q ^ (n + 1) := by positivity
        linarith

/-- **The entropy integral along a geometric scale.** Let `R` bound the diameter and `q < 1`. If
`N(R qⁿ⁺¹) ≤ N(R qⁿ) m n` for every `n`, then the entropy integral is at most
`(1 - q)⁻¹ ∑ R qⁿ (log m n)^{1/2}`. -/
theorem entropyIntegral_le_inv_one_sub_mul_tsum {R q : ℝ} (hq : q < 1)
    (hD : canonicalDiam f P ≤ ENNReal.ofReal R) {m : ℕ → ℕ}
    (hN : ∀ n, canonicalCoveringNumber f P (R * q ^ (n + 1)) ≤
      canonicalCoveringNumber f P (R * q ^ n) * m n) :
    entropyIntegral f P ⊤ ≤ (1 - ENNReal.ofReal q)⁻¹ *
      ∑' n, ENNReal.ofReal (R * q ^ n) * ENNReal.ofReal √(Real.log (m n)) := by
  -- The cases `R ≤ 0` (zero diameter) and empty `T` are trivial.
  rcases le_or_gt R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos hR, nonpos_iff_eq_zero] at hD
    exact (entropyIntegral_eq_zero_of_canonicalDiam_eq_zero hD ⊤).trans_le zero_le
  cases isEmpty_or_nonempty T
  · simp [entropyIntegral_def, sqrtEntropy]
  have hD0 : canonicalDiam f P ≤ ENNReal.ofReal (R * q ^ 0) := by simpa using hD
  have hN0 : canonicalCoveringNumber f P (R * q ^ 0) = 1 :=
    canonicalCoveringNumber_eq_one (by simpa using hR.le) hD0
  -- `q < 0` would make `N(R q) = ⊤`, against `N(R q) ≤ N(R) m 0`.
  have hq0 : 0 ≤ q := by
    by_contra! hq0
    have h := hN 0
    rw [hN0, one_mul, zero_add, pow_one,
      canonicalCoveringNumber_of_neg (mul_neg_of_pos_of_neg hR hq0)] at h
    exact ENat.natCast_ne_top _ (top_le_iff.mp h)
  set Q := ENNReal.ofReal q
  set y : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal √(Real.log (m n))
  have hQ : 1 * Q < 1 := by simpa [Q] using hq
  have hRq (n : ℕ) : ENNReal.ofReal (R * q ^ n) = ENNReal.ofReal R * Q ^ n := by
    rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_pow hq0]
  -- `a k = H(R qᵏ⁺¹)^{1/2}` satisfies `a 0 ≤ y 0` and `a (k + 1) ≤ a k + y (k + 1)`.
  have ha0 : sqrtEntropy f P (R * q ^ (0 + 1)) ≤ y 0 := by
    simpa [sqrtEntropy_eq_zero_of_canonicalDiam_le hR.le hD] using sqrtEntropy_le_add (hN 0)
  have hsum := ENNReal.tsum_pow_mul_le_of_le_mul_add (b := fun k ↦ y (k + 1)) hQ
    (a := fun k ↦ sqrtEntropy f P (R * q ^ (k + 1))) fun k ↦
      (sqrtEntropy_le_add (hN (k + 1))).trans_eq (one_mul _).symm
  have hy : y 0 + Q * ∑' n, Q ^ n * y (n + 1) = ∑' n, Q ^ n * y n := by
    rw [tsum_eq_zero_add' (f := fun n ↦ Q ^ n * y n) CompleteLattice.summable, pow_zero, one_mul]
    simp_rw [pow_succ', mul_assoc, ENNReal.tsum_mul_left]
  calc entropyIntegral f P ⊤
      ≤ ∑' n, ENNReal.ofReal (R * q ^ n) * sqrtEntropy f P (R * q ^ (n + 1)) :=
        entropyIntegral_le_tsum hq hD
    _ = ENNReal.ofReal R * ∑' n, Q ^ n * sqrtEntropy f P (R * q ^ (n + 1)) := by
        simp_rw [hRq, mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal R * ((1 - Q)⁻¹ * ∑' n, Q ^ n * y n) := by
        rw [one_mul] at hsum
        rw [← hy]
        gcongr
        exact hsum.trans (by gcongr)
    _ = (1 - Q)⁻¹ * ∑' n, ENNReal.ofReal (R * q ^ n) * y n := by
        simp_rw [hRq, mul_assoc, ENNReal.tsum_mul_left]
        ring

/-- The bound `TauCeti.entropyIntegral_le_inv_one_sub_mul_tsum` with the constant `2`, for
`q ≤ 1 / 2`. -/
theorem entropyIntegral_le_two_mul_tsum {R q : ℝ} (hq : q ≤ 2⁻¹)
    (hD : canonicalDiam f P ≤ ENNReal.ofReal R) {m : ℕ → ℕ}
    (hN : ∀ n, canonicalCoveringNumber f P (R * q ^ (n + 1)) ≤
      canonicalCoveringNumber f P (R * q ^ n) * m n) :
    entropyIntegral f P ⊤ ≤
      2 * ∑' n, ENNReal.ofReal (R * q ^ n) * ENNReal.ofReal √(Real.log (m n)) := by
  refine (entropyIntegral_le_inv_one_sub_mul_tsum (by linarith) hD hN).trans
    (mul_le_mul_left ?_ _)
  rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.one_sub_inv_two]
  refine tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal hq).trans_eq ?_) 1
  rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end TauCeti
