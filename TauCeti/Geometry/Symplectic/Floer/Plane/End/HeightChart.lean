/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.CylindricalEnds
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RealChart.LocalInverse
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The end of a PSS plane parametrised by height and angle

The end lift `φ(s + i t) = exp (2π ε (s + i t))` of a PSS plane parametrises its end by the part
`ε s > 0` of the cylinder, which is the outgoing part for the positive plane and the incoming one
for the negative plane. This file introduces the parametrisation `θ(r, t) = φ(ε r + i t)` by the
height `r = ε s` and the angle `t` (`TauCeti.Floer.PSSPlane.heightChart`), so that for both planes
the end is `r → ∞`. The end loops of a map `u` of the plane are the loops of `u ∘ θ`. For the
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

/-- The end loops of a map of the plane are its composite with the height chart. -/
theorem endLoopMap_eq_comp_heightChart {X : Type*} (p : PSSPlane) (u : ℝ × ℝ → X) :
    p.endLoopMap u = u ∘ p.heightChart :=
  funext fun ζ ↦ by rw [endLoopMap_apply, comp_apply, heightChart_apply, realChart_mk]

/-- The height chart is smooth. -/
theorem contDiff_heightChart (p : PSSPlane) {n : WithTop ℕ∞} : ContDiff ℝ n p.heightChart :=
  (contDiff_realChart p.contDiff_cylindricalEndLift).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- The point at height `r` has the norm `exp (2π r)`. -/
theorem norm_symm_heightChart (p : PSSPlane) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (p.heightChart ζ)‖ = Real.exp (2 * π * ζ.1) := by
  rw [heightChart_apply, norm_symm_realChart_cylindricalEndLift, ← mul_assoc p.endSign,
    endSign_mul_endSign, one_mul]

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
    obtain ⟨ψ, hψ, hψr, L, hL, hLn⟩ := TauCeti.Complex.exists_localInverse_realChart hd
      (norm_pos_iff.1 (hn ▸ by positivity))
    rw [← heightChart_apply] at hψ hψr hL
    -- The reflection of the longitudinal coordinate, for the negative plane.
    let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (p.endSign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hRa (v : ℝ × ℝ) : R v = (p.endSign * v.1, v.2) := rfl
    refine ⟨R ∘ ψ, ?_, hψr.mono fun y hy ↦ ?_, R ∘L L, R.hasFDerivAt.comp _ hL, fun e he ↦ ?_⟩
    · rw [comp_apply, hψ, hRa, ← mul_assoc, endSign_mul_endSign, one_mul]
    · rw [comp_apply, hRa, heightChart_endSign_mul, hy]
    have he1 : ‖Complex.equivRealProdCLM.symm e‖ = 1 := by
      rcases he with rfl | rfl <;> simp
    have hρ : (√(cylindricalWeight (p.heightChart ζ)))⁻¹ ≤ 2 * ‖w‖ := by
      linarith [inv_sqrt_cylindricalWeight_le (p.heightChart ζ)]
    have key {c : ℝ} (hc : |c| ≤ ‖Complex.equivRealProdCLM.symm (L e)‖) :
        |(√(cylindricalWeight (p.heightChart ζ)))⁻¹ * c| ≤ 1 := by
      rw [hLn, he1, mul_one, hn] at hc
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul hρ hc (abs_nonneg _) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [ContinuousLinearMap.comp_apply, hRa]
    refine ⟨key ?_, key ?_⟩
    · rw [abs_mul, abs_endSign, one_mul]
      simpa using Complex.abs_re_le_norm (Complex.equivRealProdCLM.symm (L e))
    · simpa using Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm (L e))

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
  let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (p.endSign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hRa (v : ℝ × ℝ) : R v = (p.endSign * v.1, v.2) := rfl
  have hR : T₀ ≤ p.endSign * (R ζ).1 := by
    rwa [hRa, ← mul_assoc, endSign_mul_endSign, one_mul]
  have hd : fderiv ℝ p.heightChart ζ = (fderiv ℝ (realChart p.cylindricalEndLift) (R ζ)).comp R :=
    ((((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 1))).differentiable
      one_ne_zero (R ζ)).hasFDerivAt).comp ζ R.hasFDerivAt).fderiv
  have h := p.perturbationPullback_realChart_cylindricalEndLift_of_le hKH hH hR (R v) x
  rw [perturbationPullback_apply] at h ⊢
  rw [hd, ContinuousLinearMap.comp_apply, heightChart_apply, ← hRa, h, hRa, hRa, mul_comm]

end TauCeti.Floer.PSSPlane
