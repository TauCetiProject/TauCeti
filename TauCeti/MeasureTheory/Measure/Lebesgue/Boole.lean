/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.LinearAlgebra.Lagrange.PartialFraction

/-!
# Boole's equality for the level sets of a sum of simple fractions

For weights `c i ≥ 0`, real poles `t i` and `y > 0`,

`|{x | y < ∑ᵢ c i / (x - t i)}| = (∑ᵢ c i) / y = |{x | ∑ᵢ c i / (x - t i) < -y}|`.

The measure depends on the weights only through their sum, and not at all on the poles.

The quotient `∏ᵢ (x - u i) / ∏ᵢ (x - v i)` attached to finitely many intervals `(u i, v i)` with
disjoint interiors is `1` plus such a sum, whose weights add up to the total length `ℓ` of the
intervals. Hence its level sets also depend only on `ℓ`: for `L > 1`,

`|{x | L < |∏ᵢ (x - u i) / ∏ᵢ (x - v i)|}| = ℓ / (L - 1) + ℓ / (L + 1)`,

and the same holds for the inverse quotient.

Division by zero follows the convention `a / 0 = 0`; it affects only the finitely many poles.

## Main results

* `Real.volume_setOf_lt_sum_div_sub`, `Real.volume_setOf_sum_div_sub_lt_neg`: Boole's equality.
* `Real.volume_setOf_lt_abs_prod_sub_div_prod_sub` and
  `Real.volume_setOf_lt_abs_prod_sub_div_prod_sub'`: the level sets of the quotient attached to
  finitely many intervals and of its inverse.

## References

* G. Boole, *On the comparison of transcendents, with certain applications to the theory of
  definite integrals*, Philos. Trans. Roy. Soc. London 147 (1857), 745–803.
-/

public section

open Filter Finset MeasureTheory Set Topology

namespace Real

/-! ### One root to the right of each pole -/

section Roots

variable {P : Finset ℝ} {c : ℝ → ℝ} {y : ℝ}

/-- With positive weights, `∑ c p / (x - p)` is strictly decreasing between poles. -/
private theorem sum_div_sub_lt_sum_div_sub (hP : P.Nonempty) (hc : ∀ p ∈ P, 0 < c p) {a b : ℝ}
    (hab : a < b) (h : ∀ p ∈ P, p ∉ Icc a b) :
    ∑ p ∈ P, c p / (b - p) < ∑ p ∈ P, c p / (a - p) := by
  refine sum_lt_sum_of_nonempty hP fun p hp ↦ ?_
  rw [div_eq_mul_one_div, div_eq_mul_one_div (c p) (a - p)]
  refine mul_lt_mul_of_pos_left ?_ (hc p hp)
  rcases lt_or_ge p a with hpa | hpa
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · have hbp : b < p := not_le.1 fun hpb ↦ h p hp ⟨hpa, hpb⟩
    exact one_div_lt_one_div_of_neg_of_lt (by linarith) (by linarith)

/-- At a pole `p`, the sum tends to `∞` from the right and to `-∞` from the left. -/
private theorem tendsto_sum_div_sub {p : ℝ} (hp : p ∈ P) (hc : 0 < c p) :
    Tendsto (fun x ↦ ∑ q ∈ P, c q / (x - q)) (𝓝[>] p) atTop ∧
      Tendsto (fun x ↦ ∑ q ∈ P, c q / (x - q)) (𝓝[<] p) atBot := by
  -- The other terms have finite limits at `p`.
  have hl := tendsto_finsetSum (P.erase p) fun q hq ↦
    (tendsto_const_nhds (x := c q)).div (tendsto_id.sub_const q)
      (sub_ne_zero.2 (ne_of_mem_erase hq).symm)
  have hsum (x : ℝ) : c p * (x - p)⁻¹ + ∑ q ∈ P.erase p, c q / (x - q) =
      ∑ q ∈ P, c q / (x - q) := by
    rw [← div_eq_mul_inv, add_sum_erase P (fun q ↦ c q / (x - q)) hp]
  have hsub : Tendsto (fun x ↦ x - p) (𝓝 p) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  constructor
  · have h : Tendsto (fun x ↦ x - p) (𝓝[>] p) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨hsub.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.2 hx⟩
    exact ((h.inv_tendsto_nhdsGT_zero.const_mul_atTop hc).atTop_add
      (hl.mono_left nhdsWithin_le_nhds)).congr hsum
  · have h : Tendsto (fun x ↦ x - p) (𝓝[<] p) (𝓝[<] 0) := tendsto_nhdsWithin_iff.2
      ⟨hsub.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx ↦ sub_neg.2 hx⟩
    exact ((h.inv_tendsto_nhdsLT_zero.const_mul_atBot hc).atBot_add
      (hl.mono_left nhdsWithin_le_nhds)).congr hsum

/-- To the right of each pole `p`, before the next one, the sum takes a value below `y`. -/
private theorem exists_sum_div_sub_lt (hc : ∀ p ∈ P, 0 < c p) (hy : 0 < y) (p : ℝ) :
    ∃ v, p < v ∧ ∑ q ∈ P, c q / (v - q) < y ∧ ∀ q ∈ P, q ∉ Ioc p v := by
  rcases (P.filter (p < ·)).eq_empty_or_nonempty with hN | hN
  · -- There is no further pole, and the sum tends to `0` at infinity.
    have h₀ : Tendsto (fun x ↦ ∑ q ∈ P, c q / (x - q)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_finsetSum P fun q _ ↦
        (tendsto_atTop_add_const_right atTop (-q) tendsto_id).const_div_atTop (c q)
    obtain ⟨v, hv, hpv⟩ := ((h₀.eventually (gt_mem_nhds hy)).and (eventually_gt_atTop p)).exists
    exact ⟨v, hpv, hv, fun q hq hqv ↦ (filter_eq_empty_iff.1 hN hq) hqv.1⟩
  · -- At the next pole `q` the sum tends to `-∞` from the left.
    obtain ⟨hqP, hpq⟩ := mem_filter.1 (min'_mem _ hN)
    set q := (P.filter (p < ·)).min' hN
    obtain ⟨v, hv, hpv⟩ := (((tendsto_sum_div_sub hqP (hc q hqP)).2.eventually
      (eventually_lt_atBot y)).and (Ioo_mem_nhdsLT hpq)).exists
    exact ⟨v, hpv.1, hv, fun q' hq' hqv ↦
      (hqv.2.trans_lt hpv.2).not_ge (min'_le _ _ (mem_filter.2 ⟨hq', hqv.1⟩))⟩

/-- To the right of each pole `p`, before the next one, the sum takes the value `y > 0`. -/
private theorem exists_sum_div_sub_eq (hc : ∀ p ∈ P, 0 < c p) (hy : 0 < y) {p : ℝ} (hp : p ∈ P) :
    ∃ r, p < r ∧ ∑ q ∈ P, c q / (r - q) = y ∧ ∀ q ∈ P, q ∉ Ioc p r := by
  obtain ⟨v, hpv, hv, hP⟩ := exists_sum_div_sub_lt hc hy p
  obtain ⟨u, hu, hpu, huv⟩ := (((tendsto_sum_div_sub hp (hc p hp)).1.eventually
    (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT hpv)).exists
  have hcont : ContinuousOn (fun x ↦ ∑ q ∈ P, c q / (x - q)) (Icc u v) :=
    continuousOn_finsetSum _ fun q hq ↦ continuousOn_const.div (by fun_prop) fun x hx ↦
      sub_ne_zero.2 fun hxq ↦ hP q hq ⟨hxq ▸ hpu.trans_le hx.1, hxq ▸ hx.2⟩
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc' huv.le hcont ⟨hv.le, hu.le⟩
  exact ⟨r, hpu.trans_le hr.1, hry, fun q hq hqr ↦ hP q hq ⟨hqr.1, hqr.2.trans hr.2⟩⟩

/-- Boole's equality for positive weights and distinct poles. -/
private theorem volume_setOf_lt_sum_of_pos (hc : ∀ p ∈ P, 0 < c p) (hy : 0 < y) :
    volume {x | y < ∑ p ∈ P, c p / (x - p)} = ENNReal.ofReal ((∑ p ∈ P, c p) / y) := by
  choose! r hr using fun p (hp : p ∈ P) ↦ exists_sum_div_sub_eq hc hy hp
  -- The intervals `(p, r p)` are disjoint and lie in order.
  have hlt : ∀ p ∈ P, ∀ q ∈ P, p < q → r p < q := fun p hp q hq hpq ↦
    not_le.1 fun h ↦ (hr p hp).2.2 q hq ⟨hpq, h⟩
  have hdisj : (P : Set ℝ).PairwiseDisjoint fun p ↦ Ioo p (r p) := by
    have h : ∀ p ∈ P, ∀ q ∈ P, p < q → Disjoint (Ioo p (r p)) (Ioo q (r q)) :=
      fun p hp q hq hpq ↦ Set.disjoint_left.2 fun x hx hx' ↦
        (hx.2.trans (hlt p hp q hq hpq)).not_gt hx'.1
    intro p hp q hq hpq
    rcases hpq.lt_or_gt with hpq | hpq
    · exact h p hp q hq hpq
    · exact (h q hq p hp hpq).symm
  -- Off the poles, the level set is the union of these intervals.
  have hset : {x | y < ∑ p ∈ P, c p / (x - p)} =ᵐ[volume] ⋃ p ∈ P, Ioo p (r p) := by
    refine eventuallyEqSet_iff.2 ((P.countable_toSet.ae_notMem volume).mono fun x hx ↦ ?_)
    rw [mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hne : (P.filter (· < x)).Nonempty := by
        by_contra hN
        rw [Finset.not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hN
        exact (hy.trans h).not_ge (sum_nonpos fun p hp ↦
          div_nonpos_of_nonneg_of_nonpos (hc p hp).le (sub_nonpos.2 (not_lt.1 (hN hp))))
      obtain ⟨hpP, hpx⟩ := mem_filter.1 (max'_mem _ hne)
      set p := (P.filter (· < x)).max' hne
      refine mem_biUnion hpP ⟨hpx, not_le.1 fun hrx ↦ ?_⟩
      have hle : ∀ q ∈ P, q ∉ Icc (r p) x := fun q hq hqx ↦
        ((hr p hpP).1.trans_le hqx.1).not_ge (le_max' _ _ (mem_filter.2
          ⟨hq, hqx.2.lt_of_ne fun h ↦ hx (h ▸ hq)⟩))
      rcases hrx.eq_or_lt with hrx | hrx
      · exact h.ne' (hrx ▸ (hr p hpP).2.1)
      · exact (h.trans (sum_div_sub_lt_sum_div_sub ⟨p, hpP⟩ hc hrx hle)).ne' (hr p hpP).2.1
    · obtain ⟨p, hp, hpx, hxr⟩ := mem_iUnion₂.1 h
      exact (hr p hp).2.1.symm.trans_lt (sum_div_sub_lt_sum_div_sub ⟨p, hp⟩ hc hxr
        fun q hq hqx ↦ (hr p hp).2.2 q hq ⟨hpx.trans_le hqx.1, hqx.2⟩)
  -- The numbers `r p` solve a secular equation, which gives the total length.
  have hsum : ∑ p ∈ P, r p - ∑ p ∈ P, p = ∑ p ∈ P, c p / y := by
    refine Lagrange.sum_sub_sum_eq_of_sum_div_sub_eq_one (v := id) rfl ?_ ?_ ?_
    · have hinj : StrictMonoOn r (P : Set ℝ) := fun p hp q hq hpq ↦
        (hlt p hp q hq hpq).trans (hr q hq).1
      exact hinj.injOn
    · exact fun p hp q hq h ↦ (hr p hp).2.2 q hq ⟨(hr p hp).1.trans_eq h, h.ge⟩
    · intro p hp
      simp only [id, div_right_comm _ y, ← sum_div]
      rw [(hr p hp).2.1, div_self hy.ne']
  rw [measure_congr hset, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
  simp only [volume_Ioo]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p hp ↦ (sub_pos.2 (hr p hp).1).le, sum_sub_distrib,
    hsum, sum_div]

end Roots

/-! ### Boole's equality -/

section Boole

variable {ι : Type*} {s : Finset ι} {c t : ι → ℝ} {y : ℝ}

/-- **Boole's equality.** For weights `c i ≥ 0`, any real poles `t i` and `y > 0`, the set where
`∑ᵢ c i / (x - t i)` exceeds `y` has measure `(∑ᵢ c i) / y`. -/
theorem volume_setOf_lt_sum_div_sub (hc : ∀ i ∈ s, 0 ≤ c i) (hy : 0 < y) :
    volume {x | y < ∑ i ∈ s, c i / (x - t i)} = ENNReal.ofReal ((∑ i ∈ s, c i) / y) := by
  -- Drop the zero weights and add up the weights at each pole.
  set s' := s.filter (0 < c ·)
  have hs' (f : ι → ℝ) (hf : ∀ i, c i = 0 → f i = 0) : ∑ i ∈ s, f i = ∑ i ∈ s', f i :=
    (sum_filter_of_ne fun i hi hfi ↦ (hc i hi).lt_of_ne fun h ↦ hfi (hf i h.symm)).symm
  have hmaps : ∀ i ∈ s', t i ∈ s'.image t := fun i hi ↦ mem_image_of_mem t hi
  have hsum (x : ℝ) : ∑ i ∈ s, c i / (x - t i) =
      ∑ p ∈ s'.image t, (∑ i ∈ s' with t i = p, c i) / (x - p) := by
    rw [hs' _ fun i h ↦ by rw [h, zero_div], ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_div]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
  simp only [hsum]
  rw [volume_setOf_lt_sum_of_pos (fun p hp ↦ ?_) hy, sum_fiberwise_of_maps_to hmaps,
    ← hs' c fun _ h ↦ h]
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
  exact sum_pos (fun j hj ↦ (mem_filter.1 (mem_filter.1 hj).1).2) ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩

/-- **Boole's equality**, for the negative values: for weights `c i ≥ 0`, any real poles `t i` and
`y > 0`, the set where `∑ᵢ c i / (x - t i)` is less than `-y` has measure `(∑ᵢ c i) / y`. -/
theorem volume_setOf_sum_div_sub_lt_neg (hc : ∀ i ∈ s, 0 ≤ c i) (hy : 0 < y) :
    volume {x | ∑ i ∈ s, c i / (x - t i) < -y} = ENNReal.ofReal ((∑ i ∈ s, c i) / y) := by
  rw [← volume_setOf_lt_sum_div_sub (t := fun i ↦ -t i) hc hy, ← Measure.measure_neg]
  congr 1
  ext x
  have h : ∑ i ∈ s, c i / (-x - t i) = -∑ i ∈ s, c i / (x - -t i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [← div_neg]; congr 1; ring
  rw [Set.mem_neg, mem_ofPred_eq, mem_ofPred_eq, h, neg_lt_neg_iff]

end Boole

/-! ### The quotient attached to finitely many intervals -/

section Intervals

variable {ι : Type*} {s : Finset ι} {u v : ι → ℝ} {L : ℝ}

/-- For disjoint intervals `(u i, v i)`, the residue of `∏ᵢ (x - u i) / ∏ᵢ (x - v i)` at each `v i`
is nonnegative. -/
private theorem nodalWeight_mul_eval_nodal_nonneg [DecidableEq ι] (huv : ∀ i ∈ s, u i ≤ v i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (u i) (v i)) {i : ι} (hi : i ∈ s) :
    0 ≤ Lagrange.nodalWeight s v i * (Lagrange.nodal s u).eval (v i) := by
  rw [Lagrange.nodalWeight, Lagrange.eval_nodal, ← mul_prod_erase s _ hi, mul_left_comm,
    ← prod_mul_distrib]
  rcases (huv i hi).eq_or_lt with hui | hui
  · rw [hui, sub_self, zero_mul]
  refine mul_nonneg (sub_nonneg.2 hui.le) (prod_nonneg fun j hj ↦ ?_)
  obtain ⟨hji, hj⟩ := mem_erase.1 hj
  rcases le_total (v i) (v j) with hv | hv
  · have h := Ioo_disjoint_Ioo.1 (hdisj hi hj hji.symm)
    rw [min_eq_left hv, le_max_iff] at h
    have hle : v i ≤ u j := h.resolve_left hui.not_ge
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hv)) (sub_nonpos.2 hle)
  · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hv)) (sub_nonneg.2 ((huv j hj).trans hv))

/-- The level sets of the quotient attached to disjoint nonempty intervals. -/
private theorem volume_setOf_lt_abs_prod_sub_div_prod_sub_of_lt (huv : ∀ i ∈ s, u i < v i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (u i) (v i)) (hL : 1 < L) :
    volume {x | L < |(∏ i ∈ s, (x - u i)) / ∏ i ∈ s, (x - v i)|} =
      ENNReal.ofReal ((∑ i ∈ s, (v i - u i)) / (L - 1) + (∑ i ∈ s, (v i - u i)) / (L + 1)) := by
  classical
  have hv : InjOn v s := fun i hi j hj hij ↦ by
    by_contra hne
    have h := Ioo_disjoint_Ioo.1 (hdisj hi hj hne)
    rw [← hij, min_self, le_max_iff] at h
    exact h.elim (huv i hi).not_ge (hij ▸ (huv j hj)).not_ge
  set c : ι → ℝ := fun i ↦ Lagrange.nodalWeight s v i * (Lagrange.nodal s u).eval (v i)
  have hc : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦
    nodalWeight_mul_eval_nodal_nonneg (fun i hi ↦ (huv i hi).le) hdisj hi
  have hsum : ∑ i ∈ s, c i = ∑ i ∈ s, (v i - u i) := by
    rw [sum_sub_distrib, Lagrange.sum_nodalWeight_mul_eval_nodal_of_card_eq hv rfl]
  have hℓ : 0 ≤ ∑ i ∈ s, c i := sum_nonneg hc
  have hset : {x | L < |(∏ i ∈ s, (x - u i)) / ∏ i ∈ s, (x - v i)|} =ᵐ[volume]
      ({x | L - 1 < ∑ i ∈ s, c i / (x - v i)} ∪ {x | ∑ i ∈ s, c i / (x - v i) < -(L + 1)} :
        Set ℝ) := by
    refine eventuallyEqSet_iff.2
      (((s.image v).countable_toSet.ae_notMem volume).mono fun x hx ↦ ?_)
    have hx' : ∀ i ∈ s, x ≠ v i := fun i hi h ↦ hx (h ▸ mem_image_of_mem v hi)
    rw [mem_ofPred_eq, Lagrange.prod_sub_div_prod_sub_eq_one_add_sum hv rfl u hx', lt_abs,
      Set.mem_union, mem_ofPred_eq, mem_ofPred_eq, sub_lt_iff_lt_add', lt_neg, neg_add_rev,
      lt_neg_add_iff_add_lt, add_comm, ← lt_sub_iff_add_lt]
  have hdisj' : Disjoint {x | L - 1 < ∑ i ∈ s, c i / (x - v i)}
      {x | ∑ i ∈ s, c i / (x - v i) < -(L + 1)} :=
    Set.disjoint_left.2 fun x (hx : L - 1 < _) (hx' : _ < -(L + 1)) ↦ by linarith
  rw [measure_congr hset, measure_union hdisj' (measurableSet_lt (by fun_prop) (by fun_prop)),
    volume_setOf_lt_sum_div_sub hc (sub_pos.2 hL),
    volume_setOf_sum_div_sub_lt_neg hc (by linarith), hsum,
    ENNReal.ofReal_add (div_nonneg (hsum ▸ hℓ) (by linarith))
      (div_nonneg (hsum ▸ hℓ) (by linarith))]

/-- **Level sets of the quotient attached to finitely many intervals.** Let `(u i, v i)`,
`u i ≤ v i`, be finitely many pairwise disjoint open intervals of total length `ℓ`. For `L > 1`,
the set where `|∏ᵢ (x - u i) / ∏ᵢ (x - v i)|` exceeds `L` has measure
`ℓ / (L - 1) + ℓ / (L + 1)`. -/
theorem volume_setOf_lt_abs_prod_sub_div_prod_sub (huv : ∀ i ∈ s, u i ≤ v i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (u i) (v i)) (hL : 1 < L) :
    volume {x | L < |(∏ i ∈ s, (x - u i)) / ∏ i ∈ s, (x - v i)|} =
      ENNReal.ofReal ((∑ i ∈ s, (v i - u i)) / (L - 1) + (∑ i ∈ s, (v i - u i)) / (L + 1)) := by
  -- Empty intervals contribute the factor `1` away from their endpoint.
  have hne : ∀ i ∈ s, ¬u i < v i → u i = v i := fun i hi h ↦ (huv i hi).antisymm (not_lt.1 h)
  have hℓ : ∑ i ∈ s, (v i - u i) = ∑ i ∈ s with u i < v i, (v i - u i) :=
    (sum_filter_of_ne fun i hi h ↦ by_contra fun h' ↦ h (by rw [hne i hi h', sub_self])).symm
  rw [hℓ, ← volume_setOf_lt_abs_prod_sub_div_prod_sub_of_lt (fun i hi ↦ (mem_filter.1 hi).2)
    (hdisj.subset (coe_subset.2 (filter_subset _ _))) hL]
  refine measure_congr (eventuallyEqSet_iff.2
    (((s.image v).countable_toSet.ae_notMem volume).mono fun x hx ↦ ?_))
  have hx' : ∀ i ∈ s, x ≠ v i := fun i hi h ↦ hx (h ▸ mem_image_of_mem v hi)
  have h : (∏ i ∈ s, (x - u i)) / ∏ i ∈ s, (x - v i) =
      (∏ i ∈ s with u i < v i, (x - u i)) / ∏ i ∈ s with u i < v i, (x - v i) := by
    rw [← prod_div_distrib, ← prod_div_distrib]
    refine (prod_filter_of_ne fun i hi h ↦ by_contra fun h' ↦ h ?_).symm
    rw [hne i hi h', div_self (sub_ne_zero.2 (hx' i hi))]
  rw [mem_ofPred_eq, mem_ofPred_eq, h]

/-- **Level sets of the inverse quotient attached to finitely many intervals.** Let `(u i, v i)`,
`u i ≤ v i`, be finitely many pairwise disjoint open intervals of total length `ℓ`. For `L > 1`,
the set where `|∏ᵢ (x - v i) / ∏ᵢ (x - u i)|` exceeds `L` has measure
`ℓ / (L - 1) + ℓ / (L + 1)`. -/
theorem volume_setOf_lt_abs_prod_sub_div_prod_sub' (huv : ∀ i ∈ s, u i ≤ v i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (u i) (v i)) (hL : 1 < L) :
    volume {x | L < |(∏ i ∈ s, (x - v i)) / ∏ i ∈ s, (x - u i)|} =
      ENNReal.ofReal ((∑ i ∈ s, (v i - u i)) / (L - 1) + (∑ i ∈ s, (v i - u i)) / (L + 1)) := by
  -- The reflection `x ↦ -x` exchanges the left and the right endpoints.
  have hdisj' : (s : Set ι).PairwiseDisjoint fun i ↦ Ioo (-v i) (-u i) := by
    intro i hi j hj hij
    simpa only [Function.onFun, Set.neg_preimage, Set.neg_Ioo] using
      (hdisj hi hj hij).preimage (Neg.neg : ℝ → ℝ)
  have h := volume_setOf_lt_abs_prod_sub_div_prod_sub (fun i hi ↦ neg_le_neg (huv i hi)) hdisj' hL
  simp only [neg_sub_neg] at h
  rw [← h, ← Measure.measure_neg]
  congr 1
  ext x
  have hprod (w : ι → ℝ) : |∏ i ∈ s, (-x - w i)| = |∏ i ∈ s, (x - -w i)| := by
    simp only [abs_prod]
    exact prod_congr rfl fun i _ ↦ by rw [← abs_neg]; congr 1; ring
  rw [Set.mem_neg, mem_ofPred_eq, mem_ofPred_eq, abs_div, abs_div, hprod, hprod]

end Intervals

end Real
