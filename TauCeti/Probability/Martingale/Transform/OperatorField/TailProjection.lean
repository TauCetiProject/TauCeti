/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.Probability.RandomSums.RademacherSpan
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Probability.Martingale.OnCover.OperatorField

/-!
# Stopping the coordinates of a finite Rademacher sum

A martingale transform with coordinate tail projections telescopes separately in each
coordinate. On a martingale the resulting coefficients are relative conditional expectations
of the terminal coefficients. This gives the coordinate identity used in Stein's inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.2.23–4.2.24, pp. 298–300.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The transform by tail projections stops each coefficient of the input path at its
assigned time, clamped to the test window. This identity holds for arbitrary paths and
arbitrary assignments, including repeated times. -/
theorem martingaleTransform_rademacherTailProjection (τ : ι → ℤ) (a b : ℤ)
    (f : ℤ → Ω → ι → E) (ω : Ω) :
    martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun j _ ↦ rademacherTailProjection q E τ j) a
      (fun k u ↦ rademacherSpanEquiv q ι E (f k u)) b ω =
      rademacherSpanEquiv q ι E (fun i ↦ f (max a (min (τ i) b)) ω i) := by
  simp only [martingaleTransform_apply, ContinuousLinearMap.id_apply, ← map_sub,
    rademacherTailProjection_apply, ← _root_.map_sum, ← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply]
  rw [sum_Ioc_ite_le_sub_sub_one (fun j ↦ f j ω i), add_sub_cancel]

variable {m : MeasurableSpace Ω} {μ : Measure Ω}

variable [CompleteSpace E]

variable {F : Filtration ℤ m}
  {a b : ℤ} {f : ℤ → Ω → rademacherSpan q ι E}

/-- At the end of the window, each coordinate of the tail transform is the relative
conditional expectation of the corresponding terminal coefficient at its clamped time.
This identification needs no randomized bound on the coefficient space. -/
theorem MartingaleOnCover.isRelativeCondExp_martingaleTransform_rademacherTailProjection
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b) (τ : ι → ℤ) (i : ι) :
    IsRelativeCondExp (F.le (max a (min (τ i) b))) μ
      (fun ω ↦ (rademacherSpanEquiv q ι E).symm (f b ω) i)
      (fun ω ↦ (rademacherSpanEquiv q ι E).symm (martingaleTransform
        (fun _ ↦ ContinuousLinearMap.id ℝ _) (fun j _ ↦ rademacherTailProjection q E τ j)
        a f b ω) i) := by
  let L := (ContinuousLinearMap.proj i).comp (rademacherSpanEquiv q ι E).symm.toContinuousLinearMap
  have hi : max a (min (τ i) b) ≤ b := max_le hab (min_le_right _ _)
  have hid (ω : Ω) := martingaleTransform_rademacherTailProjection (q := q)
    τ a b (fun k u ↦ (rademacherSpanEquiv q ι E).symm (f k u)) ω
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hid
  simpa only [hid, ContinuousLinearEquiv.symm_apply_apply, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe] using
    (hf.continuousLinearMap_comp L).isRelativeCondExp hi

end TauCeti
