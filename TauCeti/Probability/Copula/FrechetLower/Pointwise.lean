/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.GameTheory.FairDivision.CutSet
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The lower Fréchet-Hoeffding bound is attained at each point

The lower Fréchet-Hoeffding bound `W(u) = max (∑ i, u i - (d - 1)) 0` is at most `C(u)` for every
copula `C` on `d` coordinates and every point `u` of the cube `[0, 1]^d`. For `d ≥ 3` no copula has
distribution function `W` on the whole cube
(`MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower`). This file shows that `W` is
nevertheless the best lower bound at each single point: for every `u` some copula `C`, depending on
`u`, has `C(u) = W(u)`, in every dimension.

The copula is the law of a vector `U` whose coordinates are rotations of one uniform variable `V`
on `[0, 1)`. Cut `[0, ∑ i, (1 - u i))` into consecutive intervals `[c i, c i + (1 - u i))` and put
`U i = fract (V + (u i - c i))`. Rotations of `[0, 1)` preserve the uniform law, so the law of `U`
is a copula. If `V` lies in the interior of the `i`-th interval, then `V + (u i - c i)` lies in
`(u i, 1)`, so `U i > u i`. Hence `U ≤ u` forces `V ≥ ∑ i, (1 - u i)` or `V = c i` for some `i`, an
event of probability at most `max (1 - ∑ i, (1 - u i)) 0 = W(u)`.

## Main statements

* `TauCeti.isCopula_map_fract_add`: for `V` uniform on `[0, 1)`, the joint law of the rotations
  `fract (V + s i)` is a copula;
* `TauCeti.exists_isCopula_real_Iic_eq_frechetLower`: for every `u` with all coordinates at most
  `1`, some copula `C` has `C.real (Iic u) = W(u)`.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf), Thm 2.4, p. 5, for `d ≥ 3` and `u` in the
  cube. The construction by rotations given here covers every `d`, and points with negative
  coordinates, where both sides vanish.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*}

/-- The vector of rotations `fract (v + s i)` depends measurably on `v`. -/
private theorem measurable_fract_add_pi (s : ι → ℝ) :
    Measurable fun (v : ℝ) (i : ι) ↦ Int.fract (v + s i) :=
  Measurable.of_eval fun i ↦ (measurePreserving_fract_add_restrict_Ico (s i)).measurable

/-- **Rotations of one uniform variable.** For `V` uniform on `[0, 1)` and any real shifts `s i`,
the joint law of the fractional parts `fract (V + s i)` is a copula. -/
theorem isCopula_map_fract_add [Finite ι] (s : ι → ℝ) :
    IsCopula ((volume.restrict (Ico (0 : ℝ) 1)).map fun v i ↦ Int.fract (v + s i)) := by
  have hU := measurable_fract_add_pi s
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  refine isCopula_iff.2
    ⟨(Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance, fun i ↦ ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) hU, Function.comp_def,
    (measurePreserving_fract_add_restrict_Ico (s i)).map_eq,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

variable [Fintype ι]

/-- **The lower Fréchet-Hoeffding bound is attained at each point.** For every point `u` with all
coordinates at most `1`, in particular for every `u` in the cube `[0, 1]^ι`, some copula `C` has
`C.real (Iic u) = W(u)`. The copula depends on `u`: for at least three coordinates no single one
serves the whole cube (`MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower`). -/
theorem exists_isCopula_real_Iic_eq_frechetLower {u : ι → ℝ} (hu : u ≤ 1) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧ C.real (Iic u) = frechetLower u := by
  -- Consecutive intervals `[c i, c i + (1 - u i))` that cover `[0, ∑ i, (1 - u i))`.
  let e := Fintype.equivFin ι
  let c : ι → ℝ := fun i ↦ FairDivision.cutPoint (fun k ↦ 1 - u (e.symm k)) (e i)
  have hc : Ico 0 (∑ i, (1 - u i)) ⊆ ⋃ i, Ico (c i) (c i + (1 - u i)) := by
    have hx (k : Fin (Fintype.card ι)) : 0 ≤ 1 - u (e.symm k) := sub_nonneg.2 (hu _)
    rw [← e.symm.sum_comp, ← FairDivision.iUnion_piece hx, ← e.symm.surjective.iUnion_comp]
    simp only [c, FairDivision.piece_eq_Ico_add, e.apply_symm_apply, subset_refl]
  let U : ℝ → ι → ℝ := fun v i ↦ Int.fract (v + (u i - c i))
  have hU : Measurable U := measurable_fract_add_pi fun i ↦ u i - c i
  -- Off the points `c i`, the vector `U v` is below `u` only for `v` beyond all the intervals.
  have hsub : U ⁻¹' Iic u ∩ Ico 0 1 ⊆ Ico (∑ i, (1 - u i)) 1 ∪ range c := by
    rintro v ⟨hv, hv0, hv1⟩
    by_contra h
    simp only [mem_union, mem_Ico, hv1, and_true, mem_range, not_or, not_le, not_exists] at h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ⟨hv0, h.1⟩)
    have hlt : c i < v := lt_of_le_of_ne hi.1 (h.2 i)
    have hfloor : (⌊v + (u i - c i)⌋ : ℝ) ≤ 0 :=
      Int.cast_nonpos.2 (Int.floor_le_iff.2 (by rw [Int.cast_zero]; linarith [hi.2]))
    simp only [U, mem_preimage, mem_Iic, Pi.le_def] at hv
    linarith [hv i, Int.self_sub_floor (v + (u i - c i))]
  have hC := isCopula_map_fract_add fun i ↦ u i - c i
  refine ⟨_, hC, le_antisymm ?_ (hC.frechetLower_le_measureReal_Iic hu)⟩
  have hvol : volume (U ⁻¹' Iic u ∩ Ico 0 1) ≤ ENNReal.ofReal (1 - ∑ i, (1 - u i)) :=
    calc volume (U ⁻¹' Iic u ∩ Ico 0 1)
      _ ≤ volume (Ico (∑ i, (1 - u i)) 1) + volume (range c) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal (1 - ∑ i, (1 - u i)) := by
        rw [(finite_range c).measure_zero, add_zero, Real.volume_Ico]
  rw [measureReal_def, Measure.map_apply hU measurableSet_Iic,
    Measure.restrict_apply (hU measurableSet_Iic)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq ?_
  rw [ENNReal.toReal_ofReal', frechetLower_def, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  ring

/-! ### Examples -/

/-- At `u = (1/2, 1/2)` the lower bound is `W(u) = 0`. -/
example : frechetLower (fun _ : Fin 2 ↦ 1 / 2) = 0 := by
  norm_num [frechetLower_fin_two]

/-- The countermonotone copula, the law of `(V, 1 - V)`, attains `W(1/2, 1/2) = 0`. -/
example : ((volume.restrict (Icc (0 : ℝ) 1)).countermonotoneLaw
    (volume.restrict (Icc (0 : ℝ) 1))).real (Iic fun _ ↦ 1 / 2) = 0 := by
  rw [Measure.measureReal_countermonotoneLaw_Iic,
    Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)]
  norm_num

/-- The comonotone copula has the value `1/2` at `(1/2, 1/2)`. -/
example : (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)).real
    (Iic fun _ ↦ 1 / 2) = 1 / 2 := by
  rw [measureReal_comonotoneLaw_Iic, Finset.inf'_const,
    Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)]

/-- The independence copula has the value `1/4` at `(1/2, 1/2)`. -/
example : (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)).real
    (Iic fun _ ↦ 1 / 2) = 1 / 4 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [← pi_univ_Iic, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, ← cdf_eq_real]
  rw [Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)]
  norm_num

/-- In three coordinates some copula has the value `W(u) = 1/2` at `u = (5/6, 5/6, 5/6)`. -/
example : ∃ C : Measure (Fin 3 → ℝ), IsCopula C ∧ C.real (Iic fun _ ↦ 5 / 6) = 1 / 2 := by
  obtain ⟨C, hC, h⟩ := exists_isCopula_real_Iic_eq_frechetLower (u := fun _ : Fin 3 ↦ 5 / 6)
    fun _ ↦ by norm_num
  refine ⟨C, hC, h.trans ?_⟩
  rw [frechetLower_def, Fin.sum_univ_three, Fintype.card_fin]
  norm_num

/-- The coordinates have to be at most `1`: in one coordinate `W(2) = 2`, which is not the value of
a copula. -/
example (C : Measure (Fin 1 → ℝ)) (hC : IsCopula C) :
    C.real (Iic fun _ ↦ 2) ≠ frechetLower fun _ : Fin 1 ↦ 2 := by
  have := hC.isProbabilityMeasure
  have h : frechetLower (fun _ : Fin 1 ↦ 2) = 2 := by norm_num [frechetLower_def]
  rw [h]
  exact (measureReal_le_one.trans_lt one_lt_two).ne

end TauCeti
