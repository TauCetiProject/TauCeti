/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# The part of the pair of pants beyond the circle `s = 0` of the end at `0`

The circle `s = 0` of the end at `0` of the pair of pants `S = ℂ ∖ {0, 1}` is the circle
`‖w‖ = 1/2`. This file records, in the real coordinates of `S`, that the part of `S` beyond it is
the punctured disc `0 < ‖w‖ < 1/2`
(`TauCeti.Floer.thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_zero`).
-/

public section

open Set TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

/-- **The part of the pair of pants beyond the height `0` of the end at `0` is a punctured disc.**
It is the punctured disc `0 < ‖w‖ < 1/2` bounded by the circle `s = 0` of that end. -/
theorem thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_zero :
    thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord zero z).1} =
      Complex.equivRealProdCLM.symm ⁻¹' (Metric.ball 0 (1 / 2) \ {0}) := by
  ext z
  simp only [mem_inter_iff, mem_thricePuncturedSphereReal_iff, mem_ofPred_eq,
    fst_positiveEndCoord, endSign_zero, one_mul, mem_preimage, Set.mem_sdiff,
    Metric.mem_ball, dist_zero_right, mem_singleton_iff]
  -- Off the centre, the coordinate `s` of the end at `0` is positive exactly on `‖w‖ < 1/2`.
  have hiff (h0 : Complex.equivRealProdCLM.symm z ≠ 0) :
      0 < (zero.endCoord (Complex.equivRealProdCLM.symm z)).re ↔
        ‖Complex.equivRealProdCLM.symm z‖ < 1 / 2 := by
    have h := re_endCoord_le_iff (q := zero) (by decide) (r := 0)
      (w := Complex.equivRealProdCLM.symm z) (by rwa [endCenter_zero])
    rw [endCenter_zero, sub_zero, mul_zero, neg_zero, Real.exp_zero] at h
    rw [← not_le, h, not_le]
  constructor
  · rintro ⟨⟨h0, -⟩, hpos⟩
    exact ⟨(hiff h0).1 hpos, h0⟩
  · rintro ⟨hlt, h0⟩
    refine ⟨⟨h0, fun h1 ↦ ?_⟩, (hiff h0).2 hlt⟩
    rw [h1, norm_one] at hlt
    norm_num at hlt

end TauCeti.Floer
