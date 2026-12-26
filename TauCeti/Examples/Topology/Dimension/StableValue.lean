/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Topology.Dimension.StableValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stable values and essential maps on the unit interval

The half circle `t ↦ (cos πt, sin πt)` on `[0, 1]` ends at the two points `(1, 0)` and `(-1, 0)` of
the equator `S⁰` of `S¹`. A map with values in `S⁰` cannot join them, so the half circle is
essential relative to the equator, although it is null-homotopic because `[0, 1]` is contractible.
This is the essential map showing that `[0, 1]` has dimension at least one. Vaserstein's
stable-value dimension of `[0, 1]` is `1`.

## Main results

* `TauCeti.isEssentialRel_halfCircle`: the half circle is essential relative to the equator.
* `TauCeti.stableValueDimension_unitInterval`: `[0, 1]` has stable-value dimension `1`.

## References

* L. N. Vaserstein, *Stable rank of rings and dimensionality of topological spaces*, Funct. Anal.
  Appl. 5 (1971), 102–110, §2.
-/

public section

open Metric Set
open scoped unitInterval

namespace TauCeti

/-- The half circle `t ↦ (cos πt, sin πt)` in the unit circle of the Euclidean plane. -/
noncomputable def halfCircle : C(I, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun t := ⟨!₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_halfCircle_apply (t : I) :
    (halfCircle t : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)] :=
  (rfl)

/-- The half circle is essential relative to the equator `{(1, 0), (-1, 0)}` of the unit circle. -/
theorem isEssentialRel_halfCircle :
    halfCircle.IsEssentialRel (sphereEquator (EuclideanSpace.single 1 1)) := by
  rw [ContinuousMap.isEssentialRel_iff]
  rintro ⟨b, hb, hba⟩
  -- The first coordinate of `b` goes from `1` to `-1`, so it vanishes somewhere, where both
  -- coordinates of the unit vector `b t` vanish.
  have hb1 (t : I) : (b t : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    simpa [EuclideanSpace.inner_single_right] using mem_sphereEquator.1 (hb t)
  have h0 : (b 0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    rw [hba 0 (by simp [EuclideanSpace.inner_single_right])]
    simp
  have h1 : (b 1 : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by
    rw [hba 1 (by simp [EuclideanSpace.inner_single_right])]
    simp
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t ↦ (b t : EuclideanSpace ℝ (Fin 2)) 0 :=
    mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨1, by simp [h1]⟩ ⟨0, by simp [h0]⟩
  refine ne_zero_of_mem_unit_sphere (b t) (PiLp.ext fun i ↦ ?_)
  fin_cases i
  · exact ht
  · exact hb1 t

/-- The unit interval has stable-value dimension `1`. -/
theorem stableValueDimension_unitInterval : stableValueDimension I = 1 := by
  exact_mod_cast (stableValueDimension_eq_coveringDimension (X := I)).trans
    unitInterval.coveringDimension_eq_one

end TauCeti
