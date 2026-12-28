/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Defs
import TauCeti.Data.EReal.Sub

/-!
# The measure of an extended-real Stieltjes function

Let `F : ℝ → EReal` be monotone and right-continuous. This file constructs the Borel measure
`F.measure` on `ℝ` with `F.measure (Ioc a b) = (F b - F a).toENNReal` for all `a` and `b`, and
computes the mass of the other intervals. If `F` has no infinite value, this is the measure of
Mathlib's `StieltjesFunction`.

The measure need not be σ-finite, and the masses of the intervals `Ioc a b` alone do not determine
it: `F x = -1 / x` for `x < 0` and `F x = ⊤` for `0 ≤ x` gives infinite mass to every `(a, 0]` with
`a < 0`, whether or not `0` is an atom. The outer measure used here gives the largest possible
mass, that is, the mass of `{a}` is the limit of the masses of the intervals `(x, a]` as `x`
increases to `a`, which is `∞` in this example. This choice makes the measure additive in `F`, see
`TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Linear`.

For the same reason, the masses of the intervals which contain their left end point `a` are written
as left limits at `a` of differences. They are the differences of the left limits, by
`TauCeti.ERealStieltjes.leftLim_toENNReal_sub`, unless `F` tends to `⊤` at `a` from the left.

## Main definitions

* `TauCeti.ERealStieltjes.outer`: the outer measure built from the lengths
  `(F b - F a).toENNReal` of the intervals `(a, b]`.
* `TauCeti.ERealStieltjes.measure`: the Borel measure of an extended-real Stieltjes function.

## Main results

* `TauCeti.ERealStieltjes.measure_Ioc`: the mass of `(a, b]` is `(F b - F a).toENNReal`.
* `TauCeti.ERealStieltjes.measure_Ioo`: the mass of `(a, b)` is `(F(b-) - F a).toENNReal`.
* `TauCeti.ERealStieltjes.measure_singleton`, `TauCeti.ERealStieltjes.measure_singleton_eq_top_iff`:
  the mass of a point, and when it is infinite.
* `TauCeti.ERealStieltjes.measure_Icc`, `measure_Ico`, `measure_Iic`, `measure_Iio`, `measure_Ici`,
  `measure_Ioi`, `measure_univ`: the masses of the other intervals.
* `StieltjesFunction.measure_toERealStieltjes`: for a real Stieltjes function, this is Mathlib's
  measure.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/ERealStieltjes.lean` by Rémy Degenne, declarations
`ERealStieltjes.length`, `ERealStieltjes.outer`, `ERealStieltjes.measure` and the masses of
intervals; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds) of Rémy Degenne and Lorenzo Luccioli, and
follows Mathlib's `StieltjesFunction` by Johannes Hölzl, Yury Kudryashov and Sébastien Gouëzel. The
proof of `outer_Ioc` is different: it deduces the lower bound from Mathlib's theorem for real
Stieltjes functions, applied to the truncations of `F`, and so are the proofs for points and for
the other intervals.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal

namespace TauCeti

namespace ERealStieltjes

variable (F : ERealStieltjes)

/-! ### Truncation -/

/-- The truncation of an extended real to `[-n, n]`. -/
private def clamp (n : ℕ) (x : EReal) : ℝ :=
  (max ((-n : ℝ) : EReal) (min ((n : ℝ) : EReal) x)).toReal

private theorem coe_clamp (n : ℕ) (x : EReal) :
    (clamp n x : EReal) = max ((-n : ℝ) : EReal) (min ((n : ℝ) : EReal) x) := by
  refine EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top n) (max_le ?_ (min_le_left _ _)))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_left _ _))
  exact EReal.coe_le_coe (by linarith [n.cast_nonneg (α := ℝ)])

private theorem monotone_clamp (n : ℕ) : Monotone (clamp n) := fun x y hxy ↦ by
  rw [← EReal.coe_le_coe_iff, coe_clamp, coe_clamp]
  gcongr

private theorem continuous_clamp (n : ℕ) : Continuous (clamp n) := by
  rw [← EReal.continuous_coe_iff]
  simp only [coe_clamp]
  fun_prop

private theorem tendsto_clamp (x : EReal) :
    Tendsto (fun n ↦ (clamp n x : EReal)) atTop (𝓝 x) := by
  have h_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)) atTop (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop
  have h_bot : Tendsto (fun n : ℕ ↦ ((-n : ℝ) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simp only [coe_clamp]
  simpa using h_bot.max (h_top.min (tendsto_const_nhds (x := x)))

/-- Truncation does not increase lengths. -/
private theorem ofReal_clamp_sub_le (n : ℕ) (x y : EReal) :
    ENNReal.ofReal (clamp n y - clamp n x) ≤ (y - x).toENNReal := by
  rcases le_total y x with hxy | hxy
  · exact (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (monotone_clamp n hxy))).trans_le zero_le
  rcases eq_or_ne x y with rfl | hne
  · simp
  induction x with
  | bot => simp [EReal.sub_bot hne.symm]
  | top => exact absurd (top_le_iff.1 hxy).symm hne
  | coe x =>
    induction y with
    | bot => simp at hxy
    | top => simp
    | coe y =>
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      have h (z : ℝ) : clamp n z = max (-n : ℝ) (min (n : ℝ) z) := by
        rw [← EReal.coe_eq_coe_iff, coe_clamp, EReal.coe_strictMono.monotone.map_max,
          EReal.coe_strictMono.monotone.map_min]
      rw [h, h]
      refine ENNReal.ofReal_le_ofReal ?_
      have := EReal.coe_le_coe_iff.1 hxy
      grind

/-- The truncation of an extended-real Stieltjes function to `[-n, n]`. -/
private def truncate (n : ℕ) : StieltjesFunction ℝ where
  toFun x := clamp n (F x)
  mono' _ _ hxy := monotone_clamp n (F.mono hxy)
  right_continuous' x :=
    (continuous_clamp n).continuousAt.comp_continuousWithinAt (F.right_continuous x)

private theorem truncate_apply (n : ℕ) (x : ℝ) : F.truncate n x = clamp n (F x) :=
  rfl

private theorem tendsto_ofReal_truncate_sub (a b : ℝ) :
    Tendsto (fun n ↦ ENNReal.ofReal (F.truncate n b - F.truncate n a)) atTop
      (𝓝 (F b - F a).toENNReal) := by
  simp only [truncate_apply]
  rcases lt_or_ge (F a) (F b) with h | h
  · -- subtraction is continuous at `(F b, F a)`
    have h_add : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (F b, -F a) :=
      EReal.continuousAt_add (.inr (by simpa using h.ne_top)) (.inl h.ne_bot)
    refine ((EReal.continuous_toENNReal.tendsto _).comp (h_add.tendsto.comp
      ((tendsto_clamp (F b)).prodMk_nhds
        ((continuous_neg.tendsto _).comp (tendsto_clamp (F a)))))).congr fun n ↦ ?_
    simp [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
  · rw [EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 h)]
    refine tendsto_const_nhds.congr fun n ↦ (ENNReal.ofReal_eq_zero.2 ?_).symm
    exact sub_nonpos.2 (monotone_clamp n h)

/-! ### The outer measure -/

/-- The length of a set for `F`: the infimum of `(F b - F a).toENNReal` over the intervals `(a, b]`
which contain the set. -/
def length (s : Set ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : ℝ) (_ : s ⊆ Ioc a b), (F b - F a).toENNReal

theorem length_def (s : Set ℝ) :
    F.length s = ⨅ (a : ℝ) (b : ℝ) (_ : s ⊆ Ioc a b), (F b - F a).toENNReal :=
  (rfl)

@[gcongr]
theorem length_mono {s t : Set ℝ} (h : s ⊆ t) : F.length s ≤ F.length t :=
  iInf_mono fun _ ↦ biInf_mono fun _ ↦ h.trans

theorem length_le_of_subset {s : Set ℝ} {a b : ℝ} (h : s ⊆ Ioc a b) :
    F.length s ≤ (F b - F a).toENNReal :=
  iInf₂_le_of_le a b (iInf_le _ h)

@[simp]
theorem length_empty : F.length ∅ = 0 :=
  le_antisymm ((F.length_le_of_subset (empty_subset (Ioc 0 0))).trans_eq
    (EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 le_rfl))) zero_le

@[simp]
theorem length_Ioc (a b : ℝ) : F.length (Ioc a b) = (F b - F a).toENNReal := by
  refine le_antisymm (F.length_le_of_subset Subset.rfl)
    (le_iInf₂ fun a' b' ↦ le_iInf fun h ↦ ?_)
  rcases le_or_gt b a with hba | hab
  · simp [EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 (F.mono hba))]
  · obtain ⟨ha, hb⟩ := (Ioc_subset_Ioc_iff hab).1 h
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub (F.mono ha) (F.mono hb))

/-- The outer measure of an extended-real Stieltjes function: the largest one which is at most
`(F b - F a).toENNReal` on `(a, b]`. -/
def outer : OuterMeasure ℝ :=
  OuterMeasure.ofFunction F.length F.length_empty

theorem outer_def : F.outer = OuterMeasure.ofFunction F.length F.length_empty :=
  (rfl)

theorem outer_le_length (s : Set ℝ) : F.outer s ≤ F.length s :=
  OuterMeasure.ofFunction_le _

/-- The measures of the truncations of `F` are at most the outer measure of `F`. -/
private theorem toOuterMeasure_measure_truncate_le (n : ℕ) :
    (F.truncate n).measure.toOuterMeasure ≤ F.outer := by
  refine OuterMeasure.le_ofFunction.2 fun s ↦ le_iInf₂ fun a b ↦ le_iInf fun h ↦ ?_
  calc (F.truncate n).measure s ≤ (F.truncate n).measure (Ioc a b) := measure_mono h
    _ = ENNReal.ofReal (F.truncate n b - F.truncate n a) := StieltjesFunction.measure_Ioc _ a b
    _ ≤ (F b - F a).toENNReal := ofReal_clamp_sub_le n (F a) (F b)

/-- The outer measure of `(a, b]` is its length. -/
@[simp]
theorem outer_Ioc (a b : ℝ) : F.outer (Ioc a b) = (F b - F a).toENNReal := by
  refine le_antisymm ((F.outer_le_length _).trans_eq (F.length_Ioc a b)) ?_
  refine le_of_tendsto' (F.tendsto_ofReal_truncate_sub a b) fun n ↦ ?_
  rw [← StieltjesFunction.measure_Ioc]
  exact F.toOuterMeasure_measure_truncate_le n (Ioc a b)

/-- Borel sets are Carathéodory-measurable for the outer measure of `F`. -/
theorem borel_le_caratheodory_outer : borel ℝ ≤ F.outer.caratheodory := by
  rw [borel_eq_generateFrom_Ioi]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨c, rfl⟩
  refine OuterMeasure.ofFunction_caratheodory fun s ↦ le_iInf₂ fun a b ↦ le_iInf fun h ↦ ?_
  grw [h]
  rw [Ioc_inter_Ioi, Ioc_sdiff_Ioi, length_Ioc, length_Ioc]
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · simp [hac, hbc, EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 (F.mono hbc))]
    · rw [sup_eq_right.2 hac, min_eq_right hcb,
        EReal.toENNReal_sub_add_toENNReal_sub (F.mono hac) (F.mono hcb)]
  · have h0 : F (min b c) ≤ F a := F.mono ((min_le_right _ _).trans hca)
    simp [hca, EReal.toENNReal_eq_zero_iff.2 (EReal.sub_nonpos.2 h0)]

/-! ### The measure -/

/-- The Borel measure of an extended-real Stieltjes function `F`, with mass `(F b - F a).toENNReal`
on `(a, b]`. -/
protected def measure : Measure ℝ :=
  F.outer.toMeasure (BorelSpace.measurable_eq.trans_le F.borel_le_caratheodory_outer)

/-- On measurable sets, the measure of `F` is its outer measure. -/
theorem measure_eq_outer {s : Set ℝ} (hs : MeasurableSet s) : F.measure s = F.outer s :=
  toMeasure_apply _ _ hs

/-- The mass of `(a, b]` is `(F b - F a).toENNReal`, for all `a` and `b`. -/
@[simp]
theorem measure_Ioc (a b : ℝ) : F.measure (Ioc a b) = (F b - F a).toENNReal := by
  rw [F.measure_eq_outer measurableSet_Ioc, outer_Ioc]

/-- For a real Stieltjes function, the measure is that of Mathlib's `StieltjesFunction.measure`. -/
@[simp]
theorem _root_.StieltjesFunction.measure_toERealStieltjes (g : StieltjesFunction ℝ) :
    g.toERealStieltjes.measure = g.measure := by
  refine (Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_).symm
  simp [← EReal.coe_sub]

private theorem iSup_comp_eq_leftLim {u : ℕ → ℝ} {b : ℝ} (hu : Monotone u) (hub : ∀ n, u n < b)
    (h : Tendsto u atTop (𝓝 b)) : ⨆ n, F (u n) = leftLim F b :=
  iSup_eq_of_tendsto (F.mono.comp hu) <| (F.mono.tendsto_leftLim b).comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h (.of_forall hub)

/-- The mass of `(a, b)` is `(F(b-) - F a).toENNReal`, for all `a` and `b`. -/
@[simp]
theorem measure_Ioo (a b : ℝ) : F.measure (Ioo a b) = (leftLim F b - F a).toENNReal := by
  obtain ⟨u, hu, hub, h⟩ := exists_seq_strictMono_tendsto b
  have h_eq : Ioo a b = ⋃ n, Ioc a (u n) := by
    simp only [← Ioi_inter_Iio, ← Ioi_inter_Iic, ← inter_iUnion,
      iUnion_Iic_eq_Iio_of_lt_of_tendsto hub h]
  rw [h_eq, Monotone.measure_iUnion fun m n hmn ↦ Ioc_subset_Ioc_right (hu.monotone hmn),
    ← F.iSup_comp_eq_leftLim hu.monotone hub h, EReal.toENNReal_iSup_sub]
  simp

/-- The mass of `(-∞, x]`, in terms of the limit of `F` at `-∞`. -/
theorem measure_Iic {l : EReal} (hl : Tendsto F atBot (𝓝 l)) (x : ℝ) :
    F.measure (Iic x) = (F x - l).toENNReal := by
  rw [tendsto_nhds_unique hl (tendsto_atBot_iInf F.mono), EReal.toENNReal_sub_iInf,
    ← iUnion_Ioc_left, Antitone.measure_iUnion fun _ _ h ↦ Ioc_subset_Ioc_left h]
  simp

/-- The mass of `(-∞, x)`, in terms of the limit of `F` at `-∞`. -/
theorem measure_Iio {l : EReal} (hl : Tendsto F atBot (𝓝 l)) (x : ℝ) :
    F.measure (Iio x) = (leftLim F x - l).toENNReal := by
  obtain ⟨u, hu, hux, h⟩ := exists_seq_strictMono_tendsto x
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hux h,
    Monotone.measure_iUnion fun m n hmn ↦ Iic_subset_Iic.2 (hu.monotone hmn),
    ← F.iSup_comp_eq_leftLim hu.monotone hux h, EReal.toENNReal_iSup_sub]
  simp only [F.measure_Iic hl]

/-- The mass of `(x, ∞)`, in terms of the limit of `F` at `∞`. -/
theorem measure_Ioi {l : EReal} (hl : Tendsto F atTop (𝓝 l)) (x : ℝ) :
    F.measure (Ioi x) = (l - F x).toENNReal := by
  rw [tendsto_nhds_unique hl (tendsto_atTop_iSup F.mono), EReal.toENNReal_iSup_sub,
    ← iUnion_Ioc_right, Monotone.measure_iUnion fun _ _ h ↦ Ioc_subset_Ioc_right h]
  simp

/-- The total mass, in terms of the limits of `F` at `-∞` and `∞`. -/
theorem measure_univ {l u : EReal} (hl : Tendsto F atBot (𝓝 l)) (hu : Tendsto F atTop (𝓝 u)) :
    F.measure univ = (u - l).toENNReal := by
  rw [tendsto_nhds_unique hu (tendsto_atTop_iSup F.mono), EReal.toENNReal_iSup_sub,
    ← iUnion_Iic, Monotone.measure_iUnion fun _ _ h ↦ Iic_subset_Iic.2 h]
  simp only [F.measure_Iic hl]

/-! ### Points and intervals which contain their left end point -/

/-- The length from a point `x < a` to `c` decreases, as `x` increases to `a`, to its infimum. -/
private theorem leftLim_toENNReal_sub_eq_iInf (c : EReal) (a : ℝ) :
    leftLim (fun x ↦ (c - F x).toENNReal) a = ⨅ x : Iio a, (c - F x).toENNReal := by
  have h : Antitone fun x ↦ (c - F x).toENNReal := fun x y hxy ↦
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (F.mono hxy))
  rw [leftLim_eq_of_tendsto (h.tendsto_nhdsLT a), sInf_image']

/-- The left limit of `c - F` is `c - F(a-)`, unless both `c` and `F(a-)` are `⊤`. In that case the
right side is `0`, but the left side is `∞` if `F` is not `⊤` before `a`. -/
theorem leftLim_toENNReal_sub {c : EReal} {a : ℝ} (h : c ≠ ⊤ ∨ leftLim F a ≠ ⊤) :
    leftLim (fun x ↦ (c - F x).toENNReal) a = (c - leftLim F a).toENNReal := by
  rcases eq_or_ne c ⊥ with rfl | hc
  · simpa using (leftLim_eq_of_tendsto (f := fun _ : ℝ ↦ (0 : ℝ≥0∞)) (a := a) tendsto_const_nhds)
  refine leftLim_eq_of_tendsto ((EReal.continuous_toENNReal.tendsto _).comp ?_)
  simp only [sub_eq_add_neg]
  exact (EReal.continuousAt_add (p := (c, -leftLim F a)) (by simpa using h) (.inl hc)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds ((continuous_neg.tendsto _).comp (F.mono.tendsto_leftLim a)))

/-- The mass of a point `a` is the infimum of the masses of the intervals `(x, a]`. -/
theorem measure_singleton_eq_iInf (a : ℝ) :
    F.measure {a} = ⨅ x : Iio a, (F a - F x).toENNReal := by
  refine le_antisymm (le_iInf fun x ↦ ?_) ?_
  · rw [← measure_Ioc]
    exact measure_mono (singleton_subset_iff.2 ⟨x.property, le_rfl⟩)
  rw [F.measure_eq_outer (measurableSet_singleton a), outer_def, OuterMeasure.ofFunction_apply]
  refine le_iInf₂ fun s hs ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (singleton_subset_iff.1 hs)
  refine le_trans ?_ (le_tsum _ n)
  rw [length_def]
  refine le_iInf₂ fun p q ↦ le_iInf fun h ↦ ?_
  exact iInf_le_of_le ⟨p, (h hn).1⟩
    (EReal.toENNReal_le_toENNReal (EReal.sub_le_sub (F.mono (h hn).2) le_rfl))

/-- The mass of a point `a` is the limit of the masses of the intervals `(x, a]` as `x` increases to
`a`. It is `(F a - F(a-)).toENNReal`, by `leftLim_toENNReal_sub`, if `F(a-) ≠ ⊤`. -/
@[simp]
theorem measure_singleton (a : ℝ) :
    F.measure {a} = leftLim (fun x ↦ (F a - F x).toENNReal) a := by
  rw [measure_singleton_eq_iInf, leftLim_toENNReal_sub_eq_iInf]

/-- A point has infinite mass if and only if every interval `(x, a]` with `x < a` has. -/
theorem measure_singleton_eq_top_iff {a : ℝ} :
    F.measure {a} = ∞ ↔ ∀ x < a, F a - F x = ⊤ := by
  simp [measure_singleton_eq_iInf, iInf_eq_top, -measure_singleton]

/-- A point at which `F` has an infinite jump has infinite mass. -/
theorem measure_singleton_eq_top {a : ℝ} (h : F a - leftLim F a = ⊤) : F.measure {a} = ∞ :=
  F.measure_singleton_eq_top_iff.2 fun _ hx ↦
    top_le_iff.1 (h ▸ EReal.sub_le_sub le_rfl (F.mono.le_leftLim hx))

/-- Adding the point `a` to an interval of length `(c - F a).toENNReal` with left end point `a`. -/
private theorem measure_singleton_add {a : ℝ} {c : EReal} (h : F a ≤ c) :
    F.measure {a} + (c - F a).toENNReal = leftLim (fun x ↦ (c - F x).toENNReal) a := by
  rw [measure_singleton_eq_iInf, leftLim_toENNReal_sub_eq_iInf, ENNReal.iInf_add]
  congr with x
  rw [add_comm, EReal.toENNReal_sub_add_toENNReal_sub (F.mono (le_of_lt x.property)) h]

/-- The mass of `[a, b]` is the limit of the masses of the intervals `(x, b]` as `x` increases to
`a`, for all `a` and `b`. -/
@[simp]
theorem measure_Icc (a b : ℝ) :
    F.measure (Icc a b) = leftLim (fun x ↦ (F b - F x).toENNReal) a := by
  rcases le_or_gt a b with hab | hba
  · rw [← F.measure_singleton_add (F.mono hab), ← F.measure_Ioc a b,
      ← measure_union (by simp) measurableSet_Ioc, singleton_union, insert_left_Ioc hab]
  · rw [Icc_eq_empty hba.not_ge, measure_empty, leftLim_toENNReal_sub_eq_iInf]
    obtain ⟨x, hbx, hxa⟩ := exists_between hba
    exact (nonpos_iff_eq_zero.1 <| iInf_le_of_le ⟨x, hxa⟩ <| (EReal.toENNReal_eq_zero_iff.2
      (EReal.sub_nonpos.2 (F.mono hbx.le))).le).symm

/-- The mass of `[a, b)`. The hypothesis `a < b` cannot be weakened to `a ≤ b`: for `a = b`, the
right side is `∞` if `F` increases to `⊤` at `a` without reaching it before. -/
theorem measure_Ico {a b : ℝ} (hab : a < b) :
    F.measure (Ico a b) = leftLim (fun x ↦ (leftLim F b - F x).toENNReal) a := by
  rw [← F.measure_singleton_add (F.mono.le_leftLim hab), ← F.measure_Ioo a b,
    ← measure_union (by simp) measurableSet_Ioo, singleton_union, insert_left_Ioo hab]

/-- The mass of `[a, ∞)`, in terms of the limit of `F` at `∞`. -/
theorem measure_Ici {l : EReal} (hl : Tendsto F atTop (𝓝 l)) (a : ℝ) :
    F.measure (Ici a) = leftLim (fun x ↦ (l - F x).toENNReal) a := by
  rw [← F.measure_singleton_add (F.mono.ge_of_tendsto hl a), ← F.measure_Ioi hl a,
    ← measure_union (by simp) measurableSet_Ioi, singleton_union, insert_Ioi]

end ERealStieltjes

end TauCeti
