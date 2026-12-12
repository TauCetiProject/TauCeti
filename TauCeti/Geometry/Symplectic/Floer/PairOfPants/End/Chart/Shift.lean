/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Shift
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# Translations along the ends of the pair of pants in real coordinates

The translation `TauCeti.ThricePuncturedSphere.Puncture.endShift q ℓ` by `ℓ ≥ 0` along the end `q`
of the pair of pants `S = ℂ ∖ {0, 1}` moves points further out along that end. This file reads it
in the real coordinates `ℝ × ℝ ≃ ℂ` of `TauCeti.Floer.thricePuncturedSphereReal`, for every family
of data whose necks are moved along the ends.

## Main results

* `TauCeti.ThricePuncturedSphere.Puncture.realChart_endShift_mem_thricePuncturedSphereReal`: a
  point of positive signed longitudinal coordinate on `q`, translated along `q` by `ℓ ≥ 0`, lies
  in `S`.
-/

public section

open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)
open _root_.Complex (equivRealProdCLM)

namespace TauCeti.ThricePuncturedSphere.Puncture

/-- A point of positive signed longitudinal coordinate on the end `q`, translated along `q` by
`ℓ ≥ 0`, lies in the pair of pants `S` in real coordinates. -/
theorem realChart_endShift_mem_thricePuncturedSphereReal (q : Puncture) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {w : ℝ × ℝ} (hw : 0 < q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) :
    realChart (q.endShift ℓ) w ∈ Floer.thricePuncturedSphereReal := by
  rw [Floer.mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
  exact q.endShift_ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos hℓ hw

end TauCeti.ThricePuncturedSphere.Puncture
