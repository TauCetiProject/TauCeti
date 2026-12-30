/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.CylindricalEnds
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.HeightChart.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RealChart.LocalInverse
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The end of a PSS plane parametrised by height and angle

The end lift `φ(s + i t) = exp (2π ε (s + i t))` of a PSS plane parametrises its end by the part
`ε s > 0` of the cylinder, which is the outgoing part for the positive plane and the incoming one
for the negative plane. The height chart `θ(r, t) = φ(ε r + i t)`
(`TauCeti.Floer.PSSPlane.heightChart`) parametrises it by the height `r = ε s` and the angle `t`, so
that for both planes the end is `r → ∞`. This file shows that `θ` parametrises a cylindrical end.
The end loops of a map `u` of the plane are the loops of `u ∘ θ`. For the
negative plane `θ` reverses the orientation, but it keeps the angle, so that a perturbation which is
`H(t) dt` in the end coordinates pulls back along `θ` to `H(t) dt` for both planes.

## Main results

In the namespace `TauCeti.Floer.PSSPlane`:

* `isCylindricalEndChart_heightChart`: `θ` parametrises a cylindrical end of the plane with the
  cylindrical weight `ρ(w) = (1 + |w|²)⁻¹`, in the sense of `TauCeti.Floer.IsCylindricalEndChart`.
* `exists_isCompact_univ_subset_union_image_heightChart`: for every height `T` the plane is the
  union of a compact set and the part of the end of height more than `T`.
* `perturbationPullback_heightChart_of_le`: the pullback along `θ` of a perturbation which is
  `H(t) dt` on the end.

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

/-- The linear map `(r, t) ↦ (ε r, t)`, which is the identity for the positive plane and reflects
the longitudinal coordinate for the negative plane. The height chart is the end lift after it. -/
private def heightReflection (p : PSSPlane) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p.endSign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem heightReflection_apply (p : PSSPlane) (v : ℝ × ℝ) :
    p.heightReflection v = (p.endSign * v.1, v.2) := by
  simp [heightReflection]

private theorem heightChart_eq_comp_heightReflection (p : PSSPlane) :
    p.heightChart = realChart p.cylindricalEndLift ∘ p.heightReflection := by
  ext1 ζ
  rw [comp_apply, heightReflection_apply, heightChart_apply]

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

/-- For every height `T` the plane is the union of a compact set, the disc of radius `exp (2π T)`,
and the image under the height chart of the points of height more than `T` with angle in
`[0, 1)`. -/
theorem exists_isCompact_univ_subset_union_image_heightChart (p : PSSPlane) (T : ℝ) :
    ∃ A : Set (ℝ × ℝ), IsCompact A ∧ univ ⊆ A ∪ p.heightChart '' (Ioi T ×ˢ Ico 0 1) := by
  refine ⟨_, TauCeti.isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T)),
    fun z _ ↦ ?_⟩
  by_cases hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)
  · exact Or.inl hz
  · obtain ⟨ζ, h1, h2, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
    exact Or.inr ⟨(p.endSign * ζ.1, ζ.2), ⟨h1, h2⟩, p.heightChart_endSign_mul _ _⟩

/-- **A perturbation that is `H(t) dt` far out on the end, in the height chart.** Let `K` be
`H(t) dt` on the part of the end of height at least `T₀`, for a period-one `H`. At a point `(r, t)`
with `r ≥ T₀`, the pullback of `K` along the height chart sends a tangent vector `v` to
`H(t) v₂`. -/
theorem perturbationPullback_heightChart_of_le {X : Type*} (p : PSSPlane)
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℝ × ℝ) (x : X) :
    perturbationPullback p.heightChart
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x =
      H ζ.2 x * v.2 := by
  have hR : T₀ ≤ p.endSign * (p.heightReflection ζ).1 := by
    rwa [heightReflection_apply, ← mul_assoc, endSign_mul_endSign, one_mul]
  have hd : fderiv ℝ p.heightChart ζ =
      (fderiv ℝ (realChart p.cylindricalEndLift) (p.heightReflection ζ)).comp
        p.heightReflection := by
    rw [heightChart_eq_comp_heightReflection]
    exact ((((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable
      one_ne_zero _).hasFDerivAt).comp ζ p.heightReflection.hasFDerivAt).fderiv
  have h := p.perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH hR
    (p.heightReflection v) x
  simp only [perturbationPullback_apply, heightReflection_apply] at h hd ⊢
  simpa [hd, heightChart_apply, heightReflection_apply, mul_comm] using h

end TauCeti.Floer.PSSPlane
