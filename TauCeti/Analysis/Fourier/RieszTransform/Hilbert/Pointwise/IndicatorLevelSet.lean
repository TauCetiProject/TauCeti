/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.ElementaryPairs
import TauCeti.MeasureTheory.Measure.Lebesgue.Boole
import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalUnion

/-!
# The distribution of the Hilbert transform of a finite union of intervals

Let `E ⊆ ℝ` be a union of finitely many intervals, of finite measure `|E|`. The level-set law of
Stein and Weiss says that for `α > 0`

`|{x | H 1_E (x) > α}| = |{x | H 1_E (x) < -α}| = |E| / sinh (π α)`,

so the distribution of `H 1_E` depends on `E` only through its measure.

If `E` is the union of disjoint intervals with endpoints `u i < v i`, then
`H 1_E = π⁻¹ log |∏ᵢ (x - u i) / ∏ᵢ (x - v i)|` almost everywhere, and the level sets of the
quotient are measured by Boole's equality
(`Real.volume_setOf_lt_abs_prod_sub_div_prod_sub`).

The intervals are given as order-connected sets: they may be open, closed, half-open, degenerate or
empty, and they may overlap. If one of them has infinite measure, no truncated integral of
`1_E` converges absolutely, so `TauCeti.hilbertTransform` takes its default value `0`, and both
sides of each identity are `0`.

## Main results

* `TauCeti.volume_lt_hilbertTransform_indicator_iUnion` and
  `TauCeti.volume_hilbertTransform_indicator_iUnion_lt_neg`: the one-sided laws.
* `TauCeti.volume_lt_abs_hilbertTransform_indicator_iUnion`: the law
  `|{x | |H 1_E (x)| > α}| = 2 |E| / sinh (π α)`.

## References

* E. M. Stein and G. Weiss, *An extension of a theorem of Marcinkiewicz and some of its
  applications*, J. Math. Mech. 8 (1959), 263–284.
* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Exercise 5.1.4, p. 330.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ι : Type*} [Finite ι] {s : ι → Set ℝ} {α : ℝ}

/-! ### Unions of infinite measure -/

/-- If `s` contains a half-line, no truncated integral of `1_s` converges absolutely. -/
private theorem not_integrableOn_inv_sub_smul_indicator {s : Set ℝ} {a : ℝ}
    (hs : Ici a ⊆ s ∨ Iic a ⊆ s) (ε x : ℝ) :
    ¬IntegrableOn (fun y ↦ (x - y)⁻¹ • s.indicator (1 : ℝ → ℝ) y) {y : ℝ | ε < |x - y|} := by
  rw [integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel]
  -- An integrand equal to `(π t)⁻¹` for large `t` is not integrable.
  have key {g : ℝ → ℝ} {b : ℝ} (hg : ∀ t, b < t → g t = (Real.pi * t)⁻¹) :
      ¬IntegrableOn g {t : ℝ | ε < |t|} := fun h ↦ by
    refine not_integrableOn_Ioi_inv (a := max ε b) ?_
    refine IntegrableOn.congr_fun ((h.mono_set (s := Ioi (max ε b)) fun t ht ↦
      ((le_max_left ε b).trans_lt ht).trans_le (le_abs_self t)).const_mul Real.pi)
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [hg t ((le_max_right ε b).trans_lt ht), mul_inv, mul_inv_cancel_left₀ Real.pi_ne_zero]
  rcases hs with hs | hs
  · intro h
    refine key (b := a - x) (fun t ht ↦ ?_) (by simpa using h.comp_neg.neg)
    rw [indicator_of_mem (hs (by rw [mem_Ici]; linarith))]
    simp
  · refine key (b := x - a) fun t ht ↦ ?_
    rw [indicator_of_mem (hs (by rw [mem_Iic]; linarith)), Pi.one_apply, smul_eq_mul, mul_one]

/-- For a finite union of intervals of infinite measure, `TauCeti.hilbertTransform` of the
indicator vanishes identically. -/
private theorem hilbertTransform_indicator_iUnion_eq_zero (hs : ∀ i, (s i).OrdConnected)
    (h : volume (⋃ i, s i) = ⊤) (x : ℝ) :
    hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x = 0 := by
  -- One of the intervals is unbounded, so it contains a half-line.
  obtain ⟨a, ha⟩ : ∃ a, Ici a ⊆ ⋃ i, s i ∨ Iic a ⊆ ⋃ i, s i := by
    obtain ⟨i, hi⟩ : ∃ i, volume (s i) = ⊤ := by
      by_contra! hne
      rw [← biUnion_univ] at h
      exact (measure_biUnion_lt_top finite_univ fun i _ ↦ (hne i).lt_top).ne h
    obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero (hi ▸ ENNReal.top_ne_zero)
    refine ⟨a, or_iff_not_and_not.2 fun hn ↦ ?_⟩
    have hb : BddBelow (s i) ∧ BddAbove (s i) := by
      constructor <;> by_contra hb
      · refine hn.2 fun y (hy : y ≤ a) ↦ mem_iUnion_of_mem i ?_
        obtain ⟨z, hz, hzy⟩ := not_bddBelow_iff.1 hb y
        exact (hs i).out hz ha ⟨hzy.le, hy⟩
      · refine hn.1 fun y (hy : a ≤ y) ↦ mem_iUnion_of_mem i ?_
        obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.1 hb y
        exact (hs i).out ha hz ⟨hy, hyz.le⟩
    exact (isBounded_iff_bddBelow_bddAbove.2 hb).measure_lt_top.ne hi
  refine HasHilbertTransformAt.hilbertTransform_eq ?_
  rw [hasHilbertTransformAt_iff_tendsto]
  refine tendsto_const_nhds.congr fun ε ↦ ?_
  rw [hilbertTruncated_def, integral_undef (not_integrableOn_inv_sub_smul_indicator ha ε x),
    smul_zero]

/-! ### Unions of finite measure -/

/-- For disjoint intervals with endpoints `u i ≤ v i`, the Hilbert transform of the indicator of
their union is almost everywhere `π⁻¹ log |∏ᵢ (x - u i) / ∏ᵢ (x - v i)|`. -/
private theorem hilbertTransform_indicator_biUnion_Ioo {κ : Type*} {C : Finset κ} {u v : κ → ℝ}
    (huv : ∀ i ∈ C, u i ≤ v i) (hd : (C : Set κ).PairwiseDisjoint fun i ↦ Ioo (u i) (v i)) :
    ∀ᵐ x : ℝ, hilbertTransform ((⋃ i ∈ C, Ioo (u i) (v i)).indicator (1 : ℝ → ℝ)) x =
      Real.pi⁻¹ * Real.log |(∏ i ∈ C, (x - u i)) / ∏ i ∈ C, (x - v i)| := by
  have hae : (⋃ i ∈ C, Ioo (u i) (v i)).indicator (1 : ℝ → ℝ) =ᵐ[volume]
      ∑ i ∈ C, (Icc (u i) (v i)).indicator fun _ ↦ (1 : ℝ) := by
    have h : ∀ i ∈ C, (Ioo (u i) (v i)).indicator (1 : ℝ → ℝ) =ᵐ[volume]
        (Icc (u i) (v i)).indicator fun _ ↦ (1 : ℝ) := fun i _ ↦
      indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc
    filter_upwards [(eventually_all_finset C).2 h] with y hy
    rw [Finset.indicator_biUnion_apply C _ hd, Finset.sum_apply]
    exact Finset.sum_congr rfl hy
  filter_upwards [(eventually_all_finset C).2 fun i _ ↦ volume.ae_ne (u i),
    (eventually_all_finset C).2 fun i _ ↦ volume.ae_ne (v i)] with x hxu hxv
  rw [hilbertTransform_congr_ae hae]
  have h := HasHilbertTransformAt.sum (s := C) (x := x)
    (fun i hi ↦ hasHilbertTransformAt_indicator_Icc (huv i hi) (hxu i hi) (hxv i hi) (1 : ℝ))
    fun i _ ↦ ((integrable_indicator_iff measurableSet_Icc).2
      integrableOn_const).eventually_integrableOn_inv_sub_smul x
  rw [h.hilbertTransform_eq, abs_div, Finset.abs_prod, Finset.abs_prod, ← Finset.prod_div_distrib,
    Real.log_prod fun i hi ↦ div_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 (hxu i hi)))
      (abs_ne_zero.2 (sub_ne_zero.2 (hxv i hi))), Finset.mul_sum]
  simp only [smul_eq_mul, mul_one]

/-! ### The level-set law -/

/-- The two one-sided level sets agree almost everywhere with measurable sets of measure
`|E| / sinh (π α)`. -/
private theorem exists_ae_eq_levelSets (hs : ∀ i, (s i).OrdConnected) (hα : 0 < α) :
    ∃ A B : Set ℝ, MeasurableSet B ∧
      {x | α < hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x} =ᵐ[volume] A ∧
      {x | hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x < -α} =ᵐ[volume] B ∧
      volume A = ENNReal.ofReal (volume.real (⋃ i, s i) / Real.sinh (Real.pi * α)) ∧
      volume B = ENNReal.ofReal (volume.real (⋃ i, s i) / Real.sinh (Real.pi * α)) := by
  by_cases h : volume (⋃ i, s i) = ⊤
  · refine ⟨∅, ∅, .empty, ?_⟩
    simp [hilbertTransform_indicator_iUnion_eq_zero hs h, hα.not_gt, measureReal_def, h]
  obtain ⟨C, hC, hd, hU⟩ := Real.exists_finset_iUnion_ae_eq_biUnion_Ioo hs h
  have huv : ∀ p ∈ C, p.1 ≤ p.2 := fun p hp ↦ (hC p hp).le
  have hπα : 0 < Real.pi * α := mul_pos Real.pi_pos hα
  have hL : 1 < Real.exp (Real.pi * α) := Real.one_lt_exp_iff.2 hπα
  have hℓ : volume.real (⋃ i, s i) = ∑ p ∈ C, (p.2 - p.1) := by
    rw [measureReal_congr hU, measureReal_biUnion_finset hd fun _ _ ↦ measurableSet_Ioo]
    exact Finset.sum_congr rfl fun p hp ↦ Real.volume_real_Ioo_of_le (huv p hp)
  have hsinh (ℓ : ℝ) : ℓ / (Real.exp (Real.pi * α) - 1) + ℓ / (Real.exp (Real.pi * α) + 1) =
      ℓ / Real.sinh (Real.pi * α) := by
    have : 0 < Real.exp (Real.pi * α) - 1 := sub_pos.2 hL
    have : Real.exp (Real.pi * α) ^ 2 - 1 ≠ 0 := by nlinarith
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
    ring
  have hne (f : ℝ × ℝ → ℝ) : ∀ᵐ x : ℝ, ∏ p ∈ C, (x - f p) ≠ 0 :=
    ((eventually_all_finset C).2 fun p _ ↦ volume.ae_ne (f p)).mono fun x hx ↦
      Finset.prod_ne_zero_iff.2 fun p hp ↦ sub_ne_zero.2 (hx p hp)
  have hH := hilbertTransform_indicator_biUnion_Ioo huv hd
  refine ⟨{x | Real.exp (Real.pi * α) < |(∏ p ∈ C, (x - p.1)) / ∏ p ∈ C, (x - p.2)|},
    {x | Real.exp (Real.pi * α) < |(∏ p ∈ C, (x - p.2)) / ∏ p ∈ C, (x - p.1)|},
    measurableSet_lt (by fun_prop) (by fun_prop), eventuallyEqSet_iff.2 ?_,
    eventuallyEqSet_iff.2 ?_, ?_, ?_⟩
  · filter_upwards [hH, hne Prod.fst, hne Prod.snd] with x hx hu hv
    rw [hilbertTransform_congr_ae (indicator_ae_eq_of_ae_eq_set hU), hx,
      lt_inv_mul_iff₀ Real.pi_pos, Real.lt_log_iff_exp_lt (abs_pos.2 (div_ne_zero hu hv))]
  · filter_upwards [hH, hne Prod.fst, hne Prod.snd] with x hx hu hv
    rw [hilbertTransform_congr_ae (indicator_ae_eq_of_ae_eq_set hU), hx, lt_neg, ← mul_neg,
      ← Real.log_inv, ← abs_inv, inv_div, lt_inv_mul_iff₀ Real.pi_pos,
      Real.lt_log_iff_exp_lt (abs_pos.2 (div_ne_zero hv hu))]
  · rw [Real.volume_setOf_lt_abs_prod_sub_div_prod_sub huv hd hL, hℓ, hsinh]
  · rw [Real.volume_setOf_lt_abs_prod_sub_div_prod_sub' huv hd hL, hℓ, hsinh]

/-- **The one-sided level-set law for the Hilbert transform of an indicator**: for a union `E` of
finitely many intervals and `α > 0`, the set `{x | H 1_E (x) > α}` has measure
`|E| / sinh (π α)`. If `E` has infinite measure, then `TauCeti.hilbertTransform` is `0` by
convention, and so are both sides. -/
theorem volume_lt_hilbertTransform_indicator_iUnion (hs : ∀ i, (s i).OrdConnected) (hα : 0 < α) :
    volume {x | α < hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x} =
      ENNReal.ofReal (volume.real (⋃ i, s i) / Real.sinh (Real.pi * α)) := by
  obtain ⟨A, B, -, hA, -, hA', -⟩ := exists_ae_eq_levelSets hs hα
  rw [measure_congr hA, hA']

/-- **The one-sided level-set law for the Hilbert transform of an indicator**, for negative
values: for a union `E` of finitely many intervals and `α > 0`, the set `{x | H 1_E (x) < -α}` has
measure `|E| / sinh (π α)`. If `E` has infinite measure, then `TauCeti.hilbertTransform` is `0` by
convention, and so are both sides. -/
theorem volume_hilbertTransform_indicator_iUnion_lt_neg (hs : ∀ i, (s i).OrdConnected)
    (hα : 0 < α) :
    volume {x | hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x < -α} =
      ENNReal.ofReal (volume.real (⋃ i, s i) / Real.sinh (Real.pi * α)) := by
  obtain ⟨A, B, -, -, hB, -, hB'⟩ := exists_ae_eq_levelSets hs hα
  rw [measure_congr hB, hB']

/-- **The level-set law for the Hilbert transform of an indicator** (Stein and Weiss): for a union
`E` of finitely many intervals and `α > 0`, the set `{x | |H 1_E (x)| > α}` has measure
`2 |E| / sinh (π α)`. The intervals may overlap. If `E` has infinite measure, then
`TauCeti.hilbertTransform` is `0` by convention, and so are both sides. -/
theorem volume_lt_abs_hilbertTransform_indicator_iUnion (hs : ∀ i, (s i).OrdConnected)
    (hα : 0 < α) :
    volume {x | α < |hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x|} =
      ENNReal.ofReal (2 * volume.real (⋃ i, s i) / Real.sinh (Real.pi * α)) := by
  have hset : {x | α < |hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x|} =
      {x | α < hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x} ∪
        {x | hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x < -α} := by
    ext x
    rw [Set.mem_union, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, lt_abs, lt_neg]
  have hnull : NullMeasurableSet
      {x | hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x < -α} := by
    obtain ⟨A, B, hB, -, hB', -, -⟩ := exists_ae_eq_levelSets hs hα
    exact hB.nullMeasurableSet.congr hB'.symm
  have hdisj : Disjoint {x | α < hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x}
      {x | hilbertTransform ((⋃ i, s i).indicator (1 : ℝ → ℝ)) x < -α} :=
    Set.disjoint_left.2 fun x (hx : α < _) (hx' : _ < -α) ↦ by linarith
  have hnonneg : 0 ≤ volume.real (⋃ i, s i) / Real.sinh (Real.pi * α) :=
    div_nonneg measureReal_nonneg (Real.sinh_nonneg_iff.2 (mul_pos Real.pi_pos hα).le)
  rw [hset, measure_union₀ hnull hdisj.aedisjoint,
    volume_lt_hilbertTransform_indicator_iUnion hs hα,
    volume_hilbertTransform_indicator_iUnion_lt_neg hs hα,
    ← ENNReal.ofReal_add hnonneg hnonneg, ← two_mul, mul_div_assoc]

end TauCeti
