/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The height chart of a PSS plane

The end lift `φ(s + i t) = exp (2π ε (s + i t))` of a PSS plane parametrises its end by the part
`ε s > 0` of the cylinder. The height chart `θ(r, t) = φ(ε r + i t)` parametrises it by the height
`r = ε s` and the angle `t`, in the real coordinates `ℝ × ℝ` of `ℂ`, so that for both planes the end
is `r → ∞`. This file defines `θ` and records its first properties.

## Main definitions

* `TauCeti.Floer.PSSPlane.heightChart`: the parametrisation `(r, t) ↦ φ(ε r + i t)` of the end by
  the height `r` and the angle `t`.

## Main results

* `TauCeti.Floer.PSSPlane.contDiff_heightChart`: the height chart is smooth.
* `TauCeti.Floer.PSSPlane.norm_symm_heightChart`: the point at height `r` has the norm
  `exp (2π r)`.
* `TauCeti.Floer.PSSPlane.tendsto_heightChart_atBot`: the height chart tends to the pole `0` as
  `r → -∞`, jointly with the angle.
-/

public section

noncomputable section

open Filter Topology
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti.Floer.PSSPlane

/-- The **height chart** of the end of a PSS plane: the parametrisation `(r, t) ↦ φ(ε r + i t)` of
the end by the height `r` and the angle `t`, in real coordinates, for the end lift `φ` and the sign
`ε` of the plane. For both planes `r → ∞` along the end. -/
def heightChart (p : PSSPlane) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2)

theorem heightChart_apply (p : PSSPlane) (ζ : ℝ × ℝ) :
    p.heightChart ζ = realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2) :=
  (rfl)

/-- The height chart at the height `ε s` is the end lift at the longitudinal coordinate `s`. -/
@[simp]
theorem heightChart_endSign_mul (p : PSSPlane) (s t : ℝ) :
    p.heightChart (p.endSign * s, t) = realChart p.cylindricalEndLift (s, t) := by
  rw [heightChart_apply, ← mul_assoc, endSign_mul_endSign, one_mul]

/-- The height chart is smooth. -/
theorem contDiff_heightChart (p : PSSPlane) {n : WithTop ℕ∞} : ContDiff ℝ n p.heightChart :=
  (contDiff_realChart p.contDiff_cylindricalEndLift).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- The point at height `r` has the norm `exp (2π r)`. -/
theorem norm_symm_heightChart (p : PSSPlane) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (p.heightChart ζ)‖ = Real.exp (2 * Real.pi * ζ.1) := by
  rw [heightChart_apply, norm_symm_realChart_cylindricalEndLift, ← mul_assoc p.endSign,
    endSign_mul_endSign, one_mul]

/-- As the height `r` tends to `-∞`, the points `φ(ε r + i t)` of the height chart shrink to the
pole `0`, jointly with the angular coordinate. -/
theorem tendsto_heightChart_atBot (p : PSSPlane) (l : Filter ℝ) :
    Tendsto p.heightChart (atBot ×ˢ l) (𝓝 0) := by
  -- The norm of the point at height `r` is `exp (2π r)`, which tends to `0`.
  have hnorm : Tendsto (fun z ↦ Complex.equivRealProdCLM.symm (p.heightChart z))
      (atBot ×ˢ l) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_symm_heightChart]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atBot (by positivity)).comp tendsto_fst)
  have h := (Complex.equivRealProdCLM.continuous.tendsto 0).comp hnorm
  rw [map_zero] at h
  exact h.congr fun z ↦ Complex.equivRealProdCLM.apply_symm_apply _

end TauCeti.Floer.PSSPlane
