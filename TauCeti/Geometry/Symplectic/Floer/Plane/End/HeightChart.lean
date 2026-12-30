/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd.Chart
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.HeightChart.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.RealChart.LocalInverse
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The end of a PSS plane is a cylindrical end

The end lift `φ(s + i t) = exp (2π ε (s + i t))` of a PSS plane parametrises its end by the part
`ε s > 0` of the cylinder, which is the outgoing part for the positive plane and the incoming one
for the negative plane. The height chart `θ(r, t) = φ(ε r + i t)`
(`TauCeti.Floer.PSSPlane.heightChart`) parametrises it by the height `r = ε s` and the angle `t`, so
that for both planes the end is `r → ∞`. This file shows that `θ` parametrises a cylindrical end.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `isCylindricalEndChart_heightChart`: `θ` parametrises a cylindrical end of the plane with the
  cylindrical weight `ρ(w) = (1 + |w|²)⁻¹`, in the sense of `TauCeti.Floer.IsCylindricalEndChart`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Filter Function Set
open TauCeti.Complex (realChart realChart_mk contDiff_realChart)
open scoped ContDiff Topology Real

namespace TauCeti.Floer.PSSPlane

/-- **The end of a PSS plane is a cylindrical end.** The height chart parametrises a cylindrical end
of the plane with the cylindrical weight `ρ`: at a point `w` of positive height its derivative
multiplies lengths by `2π |w|`, while `ρ(w)^{-1/2} ≤ 2 |w|`. -/
theorem isCylindricalEndChart_heightChart (p : PSSPlane) :
    IsCylindricalEndChart univ cylindricalWeight p.heightChart where
  contDiff := p.contDiff_heightChart
  mem _ _ := mem_univ _
  exists_localInverse ζ hζ := by
    set w := Complex.equivRealProdCLM.symm (p.heightChart ζ) with hw
    have hw1 : 1 ≤ ‖w‖ := by
      rw [hw, norm_symm_heightChart]
      exact Real.one_le_exp (by positivity)
    have hw' : p.cylindricalEndLift (Complex.equivRealProdCLM.symm (p.endSign * ζ.1, ζ.2)) = w := by
      rw [hw, heightChart_apply, TauCeti.Complex.equivRealProdCLM_symm_realChart]
    have hd := (p.contDiff_cylindricalEndLift (n := 1)).contDiffAt.hasStrictDerivAt
      (p.hasDerivAt_cylindricalEndLift (Complex.equivRealProdCLM.symm (p.endSign * ζ.1, ζ.2)))
      one_ne_zero
    have hn : ‖((2 * π * p.endSign : ℝ) : ℂ) * w‖ = 2 * π * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_endSign, mul_one,
        abs_of_pos Real.two_pi_pos]
    rw [hw'] at hd
    obtain ⟨ψ, hψ, hψr, L, hL, hLe⟩ := TauCeti.Complex.exists_localInverse_realChart_abs_le hd
      (norm_pos_iff.1 (hn ▸ by positivity))
    rw [hn, ← stdComplexLineReal_eq, ← stdComplexLineImag_eq] at hLe
    rw [← heightChart_apply] at hψ hψr hL
    refine ⟨p.heightReflection ∘ ψ, ?_, hψr.mono fun y hy ↦ ?_, p.heightReflection ∘L L,
      p.heightReflection.hasFDerivAt.comp _ hL, fun e he ↦ ?_⟩
    · rw [comp_apply, hψ, heightReflection_apply, ← mul_assoc, endSign_mul_endSign, one_mul]
    · rw [comp_apply, heightReflection_apply, heightChart_endSign_mul, hy]
    have hρ : (√(cylindricalWeight (p.heightChart ζ)))⁻¹ ≤ 2 * ‖w‖ := by
      linarith [inv_sqrt_cylindricalWeight_le (p.heightChart ζ)]
    have key {c : ℝ} (hc : |c| ≤ (2 * π * ‖w‖)⁻¹) :
        |(√(cylindricalWeight (p.heightChart ζ)))⁻¹ * c| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul hρ hc (abs_nonneg _) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [ContinuousLinearMap.comp_apply, heightReflection_apply]
    refine ⟨key ?_, key (hLe e he).2⟩
    rw [abs_mul, abs_endSign, one_mul]
    exact (hLe e he).1

end TauCeti.Floer.PSSPlane
