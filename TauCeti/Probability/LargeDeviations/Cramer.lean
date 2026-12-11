/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Chernoff
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Interval
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Data.EReal.Operations

/-!
# The upper bound in Cramér's theorem on the real line

Let `ν` be a probability law on `ℝ`, with no moment assumption, and let `M_n` be the mean of
`n + 1` independent observations from `ν`, with law `ν.sampleMeanLaw n`. Write
`I = legendreRate ν.logMGF` for the Cramér rate. This file proves the upper half of Cramér's
theorem: every closed set `F` satisfies
`limsup (n + 1)⁻¹ log P(M_n ∈ F) ≤ -inf_F I`,
in the form of the closed-set bound of `TauCeti.Probability.HasLDP` at the inverse speed
`(n + 1)⁻¹`. It comes from a bound valid for every `n`: if `I > c` on `F`, then
`P(M_n ∈ F) ≤ 2 exp (-(n + 1) c)`.

## Main results

* `MeasureTheory.Measure.sampleMeanLaw_le_two_mul_ofReal_exp`: if the Cramér rate exceeds `c` on
  a closed set `F`, then `P(M_n ∈ F) ≤ 2 exp (-(n + 1) c)` for every `n`.
* `MeasureTheory.Measure.limsup_coe_mul_log_sampleMeanLaw_le`: the upper bound of Cramér's
  theorem on closed sets.

## Implementation notes

Dembo and Zeitouni split according to the position of the mean, which here may be infinite or
undefined. Instead, for `c > 0`, each point `x` with `I x > c` has a slope `t` with
`t x - ν.logMGF t > c`; the points with such a slope `t ≥ 0` form an open upper set `U`, and those
with a slope `t ≤ 0` an open lower set `V`, so `F ⊆ U ∪ V`. Neither is all of `ℝ`: at a point `m`
with `ν [m, ∞) ≥ exp (-c)`, Chernoff's bound for a single observation gives
`t m - ν.logMGF t ≤ c` for every `t ≥ 0`, and symmetrically for `V`. If `U` and `V` meet at `z`,
each of the two half-lines from `z` has probability at most `exp (-(n + 1) c)` by Chernoff's bound.
Otherwise `F` is the union of the closed sets `F \ V ⊆ U`, which lies above its least point, and
`F \ U ⊆ V`, which lies below its greatest point.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.2.3 and its proof.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}

/-- The points `x` at which some slope `t ∈ S` and some real bound `r` on `ν.logMGF t` give
`c < t x - r`. Chernoff's bound makes the half-lines beyond such a point exponentially
unlikely. -/
private def slopeSet (ν : Measure ℝ) (c : ℝ) (S : Set ℝ) : Set ℝ :=
  {x | ∃ t ∈ S, ∃ r : ℝ, ν.logMGF t ≤ r ∧ c < t * x - r}

omit [IsProbabilityMeasure ν] in
private theorem isOpen_slopeSet (S : Set ℝ) : IsOpen (slopeSet ν c S) := by
  have h : slopeSet ν c S = ⋃ t ∈ S, ⋃ r ∈ {r : ℝ | ν.logMGF t ≤ r}, {x | c < t * x - r} := by
    ext x
    simp [slopeSet]
  rw [h]
  exact isOpen_biUnion fun t _ ↦ isOpen_biUnion fun r _ ↦ isOpen_lt continuous_const
    (by fun_prop)

omit [IsProbabilityMeasure ν] in
/-- Moving away from a point of `slopeSet` in the direction of all its slopes stays inside it. -/
private theorem mem_slopeSet_of_mem {S : Set ℝ} {x y : ℝ} (hx : x ∈ slopeSet ν c S)
    (hxy : ∀ t ∈ S, t * x ≤ t * y) : y ∈ slopeSet ν c S := by
  obtain ⟨t, ht, r, hr, hc⟩ := hx
  exact ⟨t, ht, r, hr, hc.trans_le (by linarith [hxy t ht])⟩

/-- Chernoff's bound beyond a point of `slopeSet`: if `q ∈ slopeSet ν c S` and every point of `A`
lies beyond `q` for all slopes in `S`, then `P(M_n ∈ A) ≤ exp (-(n + 1) c)`. -/
private theorem sampleMeanLaw_le_of_mem_slopeSet {S : Set ℝ} {q : ℝ} (hq : q ∈ slopeSet ν c S)
    {A : Set ℝ} (hA : ∀ t ∈ S, ∀ y ∈ A, t * q ≤ t * y) (n : ℕ) :
    ν.sampleMeanLaw n A ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  obtain ⟨t, ht, r, hr, hc⟩ := hq
  rw [← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]
  refine (log_sampleMeanLaw_le_of_logMGF_le ν hr (hA t ht) n).trans (EReal.coe_le_coe_iff.2 ?_)
  have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (by linarith : r - t * q + c ≤ 0)]

/-- A point `m` beyond which, for all slopes in `S`, `ν` puts mass at least `exp (-c)` is not in
`slopeSet ν c S`: Chernoff's bound for one observation gives `t m - ν.logMGF t ≤ c`. -/
private theorem notMem_slopeSet {S : Set ℝ} {m : ℝ} {A : Set ℝ}
    (hA : ∀ t ∈ S, ∀ y ∈ A, t * m ≤ t * y) (hν : ENNReal.ofReal (Real.exp (-c)) ≤ ν A) :
    m ∉ slopeSet ν c S := by
  rintro ⟨t, ht, r, hr, hc⟩
  have h := log_sampleMeanLaw_le_of_logMGF_le ν hr (hA t ht) 0
  rw [sampleMeanLaw_zero] at h
  replace h := (ENNReal.log_monotone hν).trans h
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.coe_le_coe_iff] at h
  push_cast at h
  linarith

/-- For `c ≥ 0`, every point where the Cramér rate exceeds `c` has a slope of one sign or the
other witnessing it. -/
private theorem mem_slopeSet_union (hc : 0 ≤ c) {x : ℝ}
    (hx : (c : EReal) < legendreRate ν.logMGF x) :
    x ∈ slopeSet ν c (Ici 0) ∪ slopeSet ν c (Iic 0) := by
  by_contra hxU
  refine hx.not_ge (coe_legendreRate_le_iff.2 ⟨EReal.coe_nonneg.2 hc, fun t ↦ ?_⟩)
  rw [RCLike.inner_apply, conj_trivial]
  generalize hΛ : ν.logMGF t = L
  induction L with
  | bot => exact absurd hΛ (logMGF_ne_bot t)
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    by_contra hlt
    refine hxU ?_
    have hmem (S : Set ℝ) (ht : t ∈ S) : x ∈ slopeSet ν c S :=
      ⟨t, ht, r, hΛ.le, by linarith⟩
    rcases le_total 0 t with ht | ht
    · exact .inl (hmem _ ht)
    · exact .inr (hmem _ ht)

/-- A closed set inside the open upper set `slopeSet ν c (Ici 0)`, which misses some point `m`,
lies above its least point, which is in that set; so its probability under the sample mean is at
most `exp (-(n + 1) c)`. -/
private theorem sampleMeanLaw_le_of_subset_slopeSet_Ici {G : Set ℝ} (hG : IsClosed G)
    (hGU : G ⊆ slopeSet ν c (Ici 0)) {m : ℝ} (hm : m ∉ slopeSet ν c (Ici 0)) (n : ℕ) :
    ν.sampleMeanLaw n G ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddBelow G := ⟨m, fun y hy ↦ le_of_not_ge fun hym ↦
    hm (mem_slopeSet_of_mem (hGU hy) fun t ht ↦ mul_le_mul_of_nonneg_left hym ht)⟩
  exact sampleMeanLaw_le_of_mem_slopeSet (hGU (hG.csInf_mem hne hbdd))
    (fun t ht y hy ↦ mul_le_mul_of_nonneg_left (csInf_le hbdd hy) ht) n

/-- A closed set inside the open lower set `slopeSet ν c (Iic 0)`, which misses some point `m`,
lies below its greatest point, which is in that set; so its probability under the sample mean is
at most `exp (-(n + 1) c)`. -/
private theorem sampleMeanLaw_le_of_subset_slopeSet_Iic {G : Set ℝ} (hG : IsClosed G)
    (hGV : G ⊆ slopeSet ν c (Iic 0)) {m : ℝ} (hm : m ∉ slopeSet ν c (Iic 0)) (n : ℕ) :
    ν.sampleMeanLaw n G ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddAbove G := ⟨m, fun y hy ↦ le_of_not_ge fun hmy ↦
    hm (mem_slopeSet_of_mem (hGV hy) fun t ht ↦ mul_le_mul_of_nonpos_left hmy ht)⟩
  exact sampleMeanLaw_le_of_mem_slopeSet (hGV (hG.csSup_mem hne hbdd))
    (fun t ht y hy ↦ mul_le_mul_of_nonpos_left (le_csSup hbdd hy) ht) n

/-- For `c > 0`, neither `slopeSet ν c (Ici 0)` nor `slopeSet ν c (Iic 0)` is all of `ℝ`: the
law `ν` puts mass more than `exp (-c)` on every half-line reaching far enough. -/
private theorem exists_notMem_slopeSet (hc : 0 < c) :
    (∃ m, m ∉ slopeSet ν c (Ici 0)) ∧ ∃ m, m ∉ slopeSet ν c (Iic 0) := by
  have hlt : ENNReal.ofReal (Real.exp (-c)) < ν univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc)
  obtain ⟨m, hm⟩ := ((tendsto_measure_Ici_atBot ν).eventually (lt_mem_nhds hlt)).exists
  obtain ⟨m', hm'⟩ := ((tendsto_measure_Iic_atTop ν).eventually (lt_mem_nhds hlt)).exists
  exact ⟨⟨m, notMem_slopeSet (fun t ht y hy ↦ mul_le_mul_of_nonneg_left (mem_Ici.1 hy) ht) hm.le⟩,
    ⟨m', notMem_slopeSet (fun t ht y hy ↦ mul_le_mul_of_nonpos_left (mem_Iic.1 hy) ht) hm'.le⟩⟩

/-- **Cramér's bound on closed sets for every `n`.** If the Cramér rate `legendreRate ν.logMGF`
exceeds `c` at every point of a closed set `F`, then for every `n` the mean `M_n` of `n + 1`
independent observations from `ν` satisfies `P(M_n ∈ F) ≤ 2 exp (-(n + 1) c)`. No moment
assumption on `ν` is needed. -/
theorem sampleMeanLaw_le_two_mul_ofReal_exp {F : Set ℝ} (hF : IsClosed F)
    (hFc : ∀ x ∈ F, (c : EReal) < legendreRate ν.logMGF x) (n : ℕ) :
    ν.sampleMeanLaw n F ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
  rcases le_or_gt c 0 with hc | hc
  · -- For `c ≤ 0` the right side is at least `2`.
    have hnc : 0 ≤ -((n + 1 : ℕ) * c) :=
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc)
    calc ν.sampleMeanLaw n F ≤ 1 := prob_le_one
      _ ≤ 2 * 1 := by norm_num
      _ ≤ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c))) := by
          gcongr
          exact ENNReal.one_le_ofReal.2 (Real.one_le_exp hnc)
  set U := slopeSet ν c (Ici 0)
  set V := slopeSet ν c (Iic 0)
  set e := ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * c)))
  obtain ⟨⟨m, hmU⟩, ⟨m', hm'V⟩⟩ := exists_notMem_slopeSet (ν := ν) hc
  have hFUV : F ⊆ U ∪ V := fun x hx ↦ mem_slopeSet_union hc.le (hFc x hx)
  by_cases hUV : ∃ z, z ∈ U ∧ z ∈ V
  · -- `F` lies in the two half-lines from a point `z` of `U ∩ V`.
    obtain ⟨z, hzU, hzV⟩ := hUV
    calc ν.sampleMeanLaw n F ≤ ν.sampleMeanLaw n (Ici z ∪ Iic z) :=
          measure_mono fun x _ ↦ (le_total z x).imp id id
      _ ≤ ν.sampleMeanLaw n (Ici z) + ν.sampleMeanLaw n (Iic z) := measure_union_le _ _
      _ ≤ e + e := add_le_add
          (sampleMeanLaw_le_of_mem_slopeSet hzU (fun t ht y hy ↦
            mul_le_mul_of_nonneg_left (mem_Ici.1 hy) ht) n)
          (sampleMeanLaw_le_of_mem_slopeSet hzV (fun t ht y hy ↦
            mul_le_mul_of_nonpos_left (mem_Iic.1 hy) ht) n)
      _ = 2 * e := (two_mul e).symm
  · -- `U` and `V` are disjoint, so `F` splits into `F \ V ⊆ U` and `F \ U ⊆ V`.
    simp only [not_exists, not_and] at hUV
    have hsplit : F ⊆ (F ∩ Vᶜ) ∪ (F ∩ Uᶜ) := fun x hx ↦ by
      rcases hFUV hx with hxU | hxV
      · exact .inl ⟨hx, fun hxV ↦ hUV x hxU hxV⟩
      · exact .inr ⟨hx, fun hxU ↦ hUV x hxU hxV⟩
    calc ν.sampleMeanLaw n F ≤ ν.sampleMeanLaw n ((F ∩ Vᶜ) ∪ (F ∩ Uᶜ)) := measure_mono hsplit
      _ ≤ ν.sampleMeanLaw n (F ∩ Vᶜ) + ν.sampleMeanLaw n (F ∩ Uᶜ) := measure_union_le _ _
      _ ≤ e + e := add_le_add
          (sampleMeanLaw_le_of_subset_slopeSet_Ici (hF.inter (isOpen_slopeSet _).isClosed_compl)
            (fun x hx ↦ (hFUV hx.1).resolve_right hx.2) hmU n)
          (sampleMeanLaw_le_of_subset_slopeSet_Iic (hF.inter (isOpen_slopeSet _).isClosed_compl)
            (fun x hx ↦ (hFUV hx.1).resolve_left hx.2) hm'V n)
      _ = 2 * e := (two_mul e).symm

/-- **The upper bound of Cramér's theorem on `ℝ`.** For every probability law `ν` on `ℝ`, with no
moment assumption, and every closed set `F`, the mean `M_n` of `n + 1` independent observations
from `ν` satisfies `limsup (n + 1)⁻¹ log P(M_n ∈ F) ≤ -inf_F legendreRate ν.logMGF`. This is the
closed-set bound of a large deviation principle at the inverse speed `(n + 1)⁻¹`. -/
theorem limsup_coe_mul_log_sampleMeanLaw_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (ν.sampleMeanLaw n F))
        atTop ≤ -((⨅ x ∈ F, legendreRate ν.logMGF x : ℝ≥0∞) : EReal) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  -- A real `z > -inf_F I` gives the level `c = -z`, below the rate at every point of `F`.
  have hFc : ∀ x ∈ F, ((-z : ℝ) : EReal) < legendreRate ν.logMGF x := fun x hx ↦ by
    rw [EReal.coe_neg]
    exact (EReal.neg_lt_comm.1 hz).trans_le
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hx))
  calc limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log (ν.sampleMeanLaw n F)) atTop
      ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * -z))))) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_mono
          (.of_forall (sampleMeanLaw_le_two_mul_ofReal_exp hF hFc))
    _ = limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) * -z))))) atTop :=
        TauCeti.ENNReal.limsup_coe_mul_log_const_mul hε two_ne_zero ENNReal.ofNat_ne_top _
    _ = z := by
        refine (limsup_congr (.of_forall fun n ↦ ?_)).trans (limsup_const (z : EReal))
        rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
          NNReal.coe_inv, NNReal.coe_natCast, EReal.coe_eq_coe_iff]
        field_simp

end MeasureTheory.Measure
