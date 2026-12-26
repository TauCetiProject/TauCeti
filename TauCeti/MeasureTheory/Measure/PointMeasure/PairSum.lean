/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.PairSum
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Pair sums of point measures

On a σ-compact Hausdorff space with a standard Borel structure containing the open sets,
compact truncations give measurability of pair sums.

## Main results

* `TauCeti.PointMeasure.pairSum_indicator_mul`: the rectangle formula for a point measure.
* `TauCeti.PointMeasure.measurable_pairSum`: the pair sum of a measurable `f` is a measurable
  function of the point measure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 4.1 (sums over pairs of distinct points).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.5)–(4.7), p. 28 (the factorial measure of order two).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure.IsIntegerValued

open TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Truncating the function to `K × K` for a set `K` of finite mass and to a finite level makes
the pair sum the difference of a double integral and a diagonal integral. -/
private theorem pairSum_truncate_eq (hμ : μ.IsIntegerValued) {K : Set X} (hK : MeasurableSet K)
    (hKf : μ K ≠ ∞) (f : X → X → ℝ≥0∞) (n : ℕ) :
    pairSum μ (fun x y ↦ K.indicator (fun x ↦ K.indicator (fun y ↦ f x y ⊓ n) y) x) =
      ∫⁻ x, ∫⁻ y, f x y ⊓ n ∂μ.restrict K ∂μ.restrict K -
        ∫⁻ x, f x x ⊓ n ∂μ.restrict K := by
  have hdiag : ∫⁻ x, f x x ⊓ n ∂μ.restrict K ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hKf) ?_
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono fun x ↦ inf_le_right
  refine ENNReal.eq_sub_of_add_eq hdiag ?_
  have hdiag' : ∫⁻ x, K.indicator (fun x' ↦ K.indicator (fun y ↦ f x' y ⊓ n) x) x ∂μ =
      ∫⁻ x, f x x ⊓ n ∂μ.restrict K := by
    rw [← lintegral_indicator hK]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ K <;> simp [hx]
  have hdouble : ∫⁻ x, ∫⁻ y, K.indicator (fun x ↦ K.indicator (fun y ↦ f x y ⊓ n) y) x ∂μ ∂μ =
      ∫⁻ x, ∫⁻ y, f x y ⊓ n ∂μ.restrict K ∂μ.restrict K := by
    rw [← lintegral_indicator hK]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ K <;> simp [hx, lintegral_indicator hK]
  rw [← hdiag', ← hdouble, hμ.pairSum_add_lintegral_diag]

end MeasureTheory.Measure.IsIntegerValued

namespace TauCeti.PointMeasure

/-- **Pair sums of a point measure over rectangles**: for measurable `A`, `B` with `ξ(A ∩ B)`
finite, the number of ordered pairs of distinct occurrences of `ξ` in `A × B` is
`ξ(A) ξ(B) - ξ(A ∩ B)`. -/
theorem pairSum_indicator_mul {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [StandardBorelSpace S] (ξ : PointMeasure S) [SigmaFinite (ξ : Measure S)] {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : (ξ : Measure S) (A ∩ B) < ∞) :
    pairSum (ξ : Measure S) (fun x y ↦ A.indicator 1 x * B.indicator 1 y) =
      (ξ : Measure S) A * (ξ : Measure S) B - (ξ : Measure S) (A ∩ B) :=
  ξ.isIntegerValued.pairSum_indicator_mul hA hB hAB

section Measurable

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SigmaCompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [StandardBorelSpace S]

/-- The pair sum of the truncation of a jointly measurable function to `K × K`, for a compact
`K`, and to a finite level is a measurable function of the point measure. -/
private theorem measurable_pairSum_truncate {f : S → S → ℝ≥0∞} (hf : Measurable (uncurry f))
    {K : Set S} (hK : IsCompact K) (n : ℕ) :
    Measurable fun ξ : PointMeasure S ↦ pairSum (ξ : Measure S)
      fun x y ↦ K.indicator (fun x ↦ K.indicator (fun y ↦ f x y ⊓ n) y) x := by
  have hμ : Measurable fun ξ : PointMeasure S ↦ (ξ : Measure S).restrict K :=
    (Measure.measurable_restrict hK.measurableSet).comp measurable_toMeasure
  have hfin (ξ : PointMeasure S) : (ξ : Measure S).restrict K univ ≠ ∞ := by
    simpa using hK.measure_lt_top.ne
  have hfn : Measurable (uncurry fun x y ↦ f x y ⊓ n) := hf.min measurable_const
  simp_rw [(isIntegerValued _).pairSum_truncate_eq hK.measurableSet hK.measure_lt_top.ne]
  refine .sub (.lintegral_measure ?_ hμ hfin)
    ((Measure.measurable_lintegral (hfn.comp (measurable_id.prodMk measurable_id))).comp hμ)
  exact .lintegral_measure (hfn.comp (measurable_fst.snd.prodMk measurable_snd))
    (hμ.comp measurable_fst) fun p ↦ hfin p.1

/-- The pair sum of a jointly measurable function is a measurable function of the point measure.
-/
theorem measurable_pairSum {f : S → S → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    Measurable fun ξ : PointMeasure S ↦ pairSum (ξ : Measure S) f := by
  set K := compactCovering S
  -- The truncations of `f` to `Kₙ × Kₙ` and to the level `n` increase to `f`.
  let g (n : ℕ) (x y : S) : ℝ≥0∞ :=
    (K n).indicator (fun x ↦ (K n).indicator (fun y ↦ f x y ⊓ n) y) x
  have hgm : Monotone g := fun m n hmn x y ↦ by
    have hsub : K m ⊆ K n := compactCovering_subset S hmn
    have hmn' : f x y ⊓ m ≤ f x y ⊓ n := inf_le_inf_left _ (Nat.cast_le.2 hmn)
    by_cases hxy : x ∈ K m ∧ y ∈ K m
    · simp only [g, indicator_of_mem hxy.1, indicator_of_mem hxy.2, indicator_of_mem (hsub hxy.1),
        indicator_of_mem (hsub hxy.2), hmn']
    · have : g m x y = 0 := by
        by_cases hx : x ∈ K m <;> simp_all [g]
      simp [this]
  have hg (x y : S) : ⨆ n, g n x y = f x y := by
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((iUnion_compactCovering S).symm ▸ mem_univ x)
    obtain ⟨b, hb⟩ := mem_iUnion.1 ((iUnion_compactCovering S).symm ▸ mem_univ y)
    refine le_antisymm (iSup_le fun n ↦ (indicator_le_self _ _ x).trans
      ((indicator_le_self _ _ y).trans inf_le_left)) ?_
    calc f x y = ⨆ n : ℕ, f x y ⊓ n := by rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
      _ ≤ ⨆ n, g n x y := iSup_mono' fun n ↦ ⟨max n (max a b), by
          have hx : x ∈ K (max n (max a b)) :=
            compactCovering_subset S ((le_max_left a b).trans (le_max_right _ _)) ha
          have hy : y ∈ K (max n (max a b)) :=
            compactCovering_subset S ((le_max_right a b).trans (le_max_right _ _)) hb
          simp only [g, indicator_of_mem hx, indicator_of_mem hy]
          exact inf_le_inf_left _ (Nat.cast_le.2 (le_max_left _ _))⟩
  have hsup : (fun ξ : PointMeasure S ↦ pairSum (ξ : Measure S) f) =
      fun ξ : PointMeasure S ↦ ⨆ n, pairSum (ξ : Measure S) (g n) := funext fun ξ ↦ by
    simp_rw [← ξ.isIntegerValued.pairSum_iSup hgm, hg]
  rw [hsup]
  exact .iSup fun n ↦ measurable_pairSum_truncate hf (isCompact_compactCovering S n) n

end Measurable

end TauCeti.PointMeasure
