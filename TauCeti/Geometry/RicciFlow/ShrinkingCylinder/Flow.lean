/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The round shrinking cylinder as a smooth Ricci flow

The round shrinking cylinder solves the native Ricci-flow equation on the full interval
before extinction at time one.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

/-- The shrinking round cylinder solves Ricci flow on the whole interval before extinction. -/
theorem isRicciFlowOn_shrinkingCylinderMetric (hn : 2 ≤ n) :
    IsRicciFlowOn (shrinkingCylinderMetric (E := E) hn) (Iio 1) := by
  refine ⟨?_, fun t ht p v w ↦ ?_⟩
  · rw [isSmoothMetricFamilyOn_iff]
    let g := shrinkingCylinderMetric (E := E) hn
    -- The sphere coefficient is affine in time and the line coefficient is fixed.
    have ht : ContMDiffOn (𝓘(ℝ).prod P) 𝓘(ℝ) ∞ Prod.fst
        (Iio (1 : ℝ) ×ˢ (univ : Set (S × ℝ))) := contMDiffOn_fst
    have hcoeff : ContMDiffOn (𝓘(ℝ).prod P) 𝓘(ℝ) ∞ (fun q : ℝ × (S × ℝ) ↦ 1 + q.1)
        (Iio (1 : ℝ) ×ˢ univ) := contMDiffOn_const.add ht
    have h0 := (isSmoothMetricFamilyOn_const (g 0) (Iio 1)).contMDiffOn
    have h₁ := (isSmoothMetricFamilyOn_const (g (-1)) (Iio 1)).contMDiffOn
    have hinner (q : ℝ × (S × ℝ)) (hq : q.1 < 1) :
        (g q.1).inner q.2 = (1 + q.1) • (g 0).inner q.2 + (-q.1) • (g (-1)).inner q.2 := by
      ext v w
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [shrinkingCylinderMetric_inner hn hq,
        shrinkingCylinderMetric_inner hn (by norm_num : (0 : ℝ) < 1),
        shrinkingCylinderMetric_inner hn (by norm_num : (-1 : ℝ) < 1)]
      ring
    have ha := hcoeff.smul_totalSpace h0
    have hb := ht.neg.smul_totalSpace h₁
    exact (ha.add_sectionAlong (t := fun q ↦ (-q.1) • (g (-1)).inner q.2) hb).congr
      fun q hq ↦ by rw [hinner q hq.1]
  · simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
      (hasDerivAt_inner_shrinkingCylinderMetric hn ht p v w).hasDerivWithinAt (s := Iio 1)

end TauCeti
