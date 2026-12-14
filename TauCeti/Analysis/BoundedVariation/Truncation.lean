/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar truncation and total variation

Clipping a locally integrable real function to an interval retains exactly the part of its
coarea integral over that interval. In particular, clipping cannot increase distributional
total variation. Splitting at a level is additive in variation, even if the variation is
infinite. Clipping also splits variation exactly between the clipped function and the discarded
part. For integer-valued functions, clipping to a unit interval isolates the perimeter of a
superlevel set. These identities control truncation in approximation arguments without assuming
smoothness or excluding jumps. For finite variation, the discarded upper and lower tails
have variation tending to zero; symmetric bounded truncations therefore converge in the
variation seminorm.

All variations and perimeters are the variational quantities `TauCeti.totalVariationOn` and
`TauCeti.perimeter` on an arbitrary open set, against an additive Haar measure. The proofs
use the scalar coarea formula `TauCeti.totalVariationOn_eq_lintegral_perimeter`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Theorem 3.40 and the scalar truncation consequences of the coarea formula.
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → ℝ}

/-- Truncating below at `a` retains the coarea integral over levels at least `a`. -/
theorem totalVariationOn_max_const_eq_lintegral_perimeter
    (hu : LocallyIntegrableOn u Ω μ) (a : ℝ) :
    totalVariationOn μ Ω (fun x => max (u x) a) =
      ∫⁻ t in Ici a, perimeter μ Ω {x | t < u x} := by
  have hmax : LocallyIntegrableOn (fun x => max (u x) a) Ω μ := by
    simpa only [Pi.sup_def] using hu.sup (locallyIntegrableOn_const a)
  rw [totalVariationOn_eq_lintegral_perimeter hmax]
  rw [← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : a ≤ t
  · simp [ht, not_lt.mpr ht]
  · have hset : {x | t < max (u x) a} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (lt_of_not_ge ht).trans_le (le_max_right _ _)
    rw [hset, perimeter_univ]
    simp [ht]

/-- Truncating above at `b` retains the coarea integral over levels below `b`. -/
theorem totalVariationOn_min_const_eq_lintegral_perimeter
    (hu : LocallyIntegrableOn u Ω μ) (b : ℝ) :
    totalVariationOn μ Ω (fun x => min (u x) b) =
      ∫⁻ t in Iio b, perimeter μ Ω {x | t < u x} := by
  have hmin : LocallyIntegrableOn (fun x => min (u x) b) Ω μ := by
    simpa only [Pi.inf_def] using hu.inf (locallyIntegrableOn_const b)
  rw [totalVariationOn_eq_lintegral_perimeter hmin]
  rw [← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro t
  by_cases ht : t < b
  · simp [ht]
  · have hset : {x | t < min (u x) b} = ∅ := by
      ext x
      simp [lt_min_iff, ht]
    rw [hset, perimeter_empty]
    simp [ht]

/-- Variation splits exactly into the lower and upper truncations at any level.
Both sides may be infinite. -/
theorem totalVariationOn_min_const_add_max_const (hu : LocallyIntegrableOn u Ω μ) (a : ℝ) :
    totalVariationOn μ Ω (fun x => min (u x) a) +
      totalVariationOn μ Ω (fun x => max (u x) a) = totalVariationOn μ Ω u := by
  rw [totalVariationOn_min_const_eq_lintegral_perimeter hu,
    totalVariationOn_max_const_eq_lintegral_perimeter hu,
    totalVariationOn_eq_lintegral_perimeter hu, ← compl_Iio]
  exact lintegral_add_compl _ measurableSet_Iio

/-- Clipping to `[a,b]` retains precisely the coarea integral over `[a,b)`.
If `b ≤ a`, both the clipped function's variation and this integral vanish. -/
theorem totalVariationOn_max_min_const_eq_lintegral_perimeter
    (hu : LocallyIntegrableOn u Ω μ) (a b : ℝ) :
    totalVariationOn μ Ω (fun x => max a (min (u x) b)) =
      ∫⁻ t in Ico a b, perimeter μ Ω {x | t < u x} := by
  simp_rw [max_comm a]
  have hmin : LocallyIntegrableOn (fun x => min (u x) b) Ω μ := by
    simpa only [Pi.inf_def] using hu.inf (locallyIntegrableOn_const b)
  rw [totalVariationOn_max_const_eq_lintegral_perimeter hmin]
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ha : a ≤ t
  · by_cases hb : t < b
    · simp [ha, hb]
    · have hset : {x | t < min (u x) b} = ∅ := by
        ext x
        simp [lt_min_iff, hb]
      simp only [ha, mem_Ici, indicator_of_mem, mem_Ico, hb, and_false,
        not_false_eq_true, indicator_of_notMem, hset, perimeter_empty]
  · simp [ha]

/-- Clipping a locally integrable function to an interval does not increase its variation. -/
theorem totalVariationOn_max_min_const_le (hu : LocallyIntegrableOn u Ω μ) (a b : ℝ) :
    totalVariationOn μ Ω (fun x => max a (min (u x) b)) ≤ totalVariationOn μ Ω u := by
  rw [totalVariationOn_max_min_const_eq_lintegral_perimeter hu,
    totalVariationOn_eq_lintegral_perimeter hu]
  exact setLIntegral_le_lintegral _ _

/-- Total variation splits into the variation retained by clipping and the variation of the
discarded part. The identity also holds for infinite variation and for reversed thresholds. -/
theorem totalVariationOn_sub_max_min_const_add_max_min_const
    (hu : LocallyIntegrableOn u Ω μ) (a b : ℝ) :
    totalVariationOn μ Ω (fun x ↦ u x - max a (min (u x) b)) +
        totalVariationOn μ Ω (fun x ↦ max a (min (u x) b)) = totalVariationOn μ Ω u := by
  by_cases hab : a ≤ b
  · have hmin : LocallyIntegrableOn (fun x ↦ min (u x) b) Ω μ :=
      hu.inf (locallyIntegrableOn_const b)
    have hclip : LocallyIntegrableOn (fun x ↦ max a (min (u x) b)) Ω μ :=
      (locallyIntegrableOn_const a).sup hmin
    have hlow : LocallyIntegrableOn (fun x ↦ min (u x) a) Ω μ :=
      hu.inf (locallyIntegrableOn_const a)
    have hsplit : totalVariationOn μ Ω (fun x ↦ min (u x) a) +
        totalVariationOn μ Ω (fun x ↦ max a (min (u x) b)) =
        totalVariationOn μ Ω (fun x ↦ min (u x) b) := by
      simpa only [min_assoc, min_eq_right hab, max_comm a] using
        totalVariationOn_min_const_add_max_const hmin a
    have htails : (fun x ↦ u x - max a (min (u x) b)) =
        fun x ↦ ((fun y ↦ min (u y) a) + (fun y ↦ max (u y) b)) x + -(a + b) := by
      funext x
      simp only [Pi.add_apply, min_def, max_def]
      split_ifs <;> linarith
    refine le_antisymm ?_ ?_
    · rw [htails, totalVariationOn_add_const]
      refine (add_le_add (totalVariationOn_add_le hlow) le_rfl).trans_eq ?_
      rw [add_right_comm, hsplit, totalVariationOn_min_const_add_max_const hu]
    · have hsum : (fun x ↦ u x - max a (min (u x) b)) + (fun x ↦ max a (min (u x) b)) = u :=
        funext fun _ ↦ sub_add_cancel _ _
      calc
        totalVariationOn μ Ω u = totalVariationOn μ Ω
            ((fun x ↦ u x - max a (min (u x) b)) + (fun x ↦ max a (min (u x) b))) :=
          congrArg (totalVariationOn μ Ω) hsum.symm
        _ ≤ _ := totalVariationOn_add_le (hu.sub hclip)
  · have hconst (x : E) : max a (min (u x) b) = a :=
      max_eq_left ((min_le_right _ _).trans (le_of_not_ge hab))
    simp only [hconst, sub_eq_add_neg, totalVariationOn_add_const, totalVariationOn_const, add_zero]

/-- Removing the indicator of an integer superlevel set splits off exactly that set's
perimeter from the total variation. -/
theorem totalVariationOn_sub_indicator_add_perimeter_setOf_lt_int {m : E → ℤ}
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω μ) (j : ℤ) :
    totalVariationOn μ Ω (fun x ↦ (m x : ℝ) - {y | j < m y}.indicator (1 : E → ℝ) x) +
        perimeter μ Ω {y | j < m y} = totalVariationOn μ Ω (fun x ↦ (m x : ℝ)) := by
  let L : Set E := {x | j < m x}
  have hclip (x : E) : max (j : ℝ) (min (m x : ℝ) ((j : ℝ) + 1)) =
      L.indicator (1 : E → ℝ) x + j := by
    simp only [L, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    by_cases hx : j < m x
    · have h : (j : ℝ) + 1 ≤ (m x : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.2 hx)
      simp only [ite_eq_left hx, min_def, max_def]
      split_ifs <;> linarith
    · have h : (m x : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (le_of_not_gt hx)
      simp only [ite_eq_right hx, min_def, max_def]
      split_ifs <;> linarith
  have hrem : (fun x ↦ (m x : ℝ) - (L.indicator (1 : E → ℝ) x + j)) =
      fun x ↦ ((m x : ℝ) - L.indicator (1 : E → ℝ) x) + -(j : ℝ) := by
    funext x
    ring
  simpa only [hclip, hrem, totalVariationOn_add_const, perimeter_def] using
    totalVariationOn_sub_max_min_const_add_max_min_const hm (j : ℝ) ((j : ℝ) + 1)

/-- For finite variation, the variation of the upper tail tends to zero as its level
tends to positive infinity. Subtracting the level does not change this variation. -/
theorem tendsto_totalVariationOn_max_const_atTop (hu : LocallyIntegrableOn u Ω μ)
    (hfin : totalVariationOn μ Ω u ≠ ∞) :
    Tendsto (fun a : ℝ => totalVariationOn μ Ω (fun x => max (u x) a)) atTop (𝓝 0) := by
  simp_rw [totalVariationOn_max_const_eq_lintegral_perimeter hu,
    ← lintegral_indicator measurableSet_Ici]
  have hm := measurable_perimeter_setOf_lt hu.aestronglyMeasurable.aemeasurable
  have hlim := tendsto_lintegral_filter_of_dominated_convergence
    (μ := volume) (l := (atTop : Filter ℝ))
    (F := fun a => (Ici a).indicator (fun t => perimeter μ Ω {x | t < u x}))
    (f := fun _ : ℝ => (0 : ℝ≥0∞))
    (fun t => perimeter μ Ω {x | t < u x})
    (.of_forall fun a => hm.indicator measurableSet_Ici)
    (.of_forall fun a => .of_forall fun t => (indicator_le_self _ _) t)
    (by rwa [← totalVariationOn_eq_lintegral_perimeter hu]) ?_
  · simpa using hlim
  · refine .of_forall fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop t] with a ha
    simp [not_le.mpr ha]

/-- For finite variation, the variation of the lower tail tends to zero as its level
tends to negative infinity. Subtracting the level does not change this variation. -/
theorem tendsto_totalVariationOn_min_const_atBot (hu : LocallyIntegrableOn u Ω μ)
    (hfin : totalVariationOn μ Ω u ≠ ∞) :
    Tendsto (fun a : ℝ => totalVariationOn μ Ω (fun x => min (u x) a)) atBot (𝓝 0) := by
  have h := (tendsto_totalVariationOn_max_const_atTop hu.neg
    (by simpa only [totalVariationOn_neg] using hfin)).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, Pi.neg_apply, max_neg_neg, ← Pi.neg_def,
    totalVariationOn_neg] using h

/-- Symmetric bounded truncations approximate a function of finite variation in the
variation seminorm. Only local integrability is required, even on an unbounded open set. -/
theorem tendsto_totalVariationOn_sub_max_min_const (hu : LocallyIntegrableOn u Ω μ)
    (hfin : totalVariationOn μ Ω u ≠ ∞) :
    Tendsto (fun a : ℝ => totalVariationOn μ Ω
      (fun x => u x - max (-a) (min (u x) a))) atTop (𝓝 0) := by
  have hlim := ((tendsto_totalVariationOn_min_const_atBot hu hfin).comp
    tendsto_neg_atTop_atBot).add (tendsto_totalVariationOn_max_const_atTop hu hfin)
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have hdecomp : (fun x => u x - max (-a) (min (u x) a)) =
      (fun x => min (u x) (-a) - (-a)) + (fun x => max (u x) a - a) := by
    ext x
    simp only [Pi.add_apply]
    grind
  have hlo : LocallyIntegrableOn (fun x => min (u x) (-a) - (-a)) Ω μ := by
    simpa only [Pi.inf_def, Pi.sub_def] using
      (hu.inf (locallyIntegrableOn_const (-a))).sub (locallyIntegrableOn_const (-a))
  rw [hdecomp]
  simpa only [sub_eq_add_neg, totalVariationOn_add_const, Function.comp_apply] using
    totalVariationOn_add_le (v := fun x => max (u x) a - a) hlo

end TauCeti
