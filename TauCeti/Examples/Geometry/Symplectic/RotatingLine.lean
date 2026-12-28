/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Liouville.LagrangianIsotopy.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Geometry.Symplectic.Liouville.Radial.Rotation
import TauCeti.Topology.Maps.Proper.LocallyCompact
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Checks: rotating a line in the plane is positive or negative at infinity

Let `ℂ` carry the standard symplectic form and its radial Liouville form `λ`, with Liouville field
`z / 2`. Rotating a real line `ℝ v` through the origin by the angle `a t` at time `t` is an isotopy
of cylindrical Lagrangians. The value of `λ` on the time derivative at the point `s v` is
`a |s v|² / 2`. So the isotopy is positive at infinity exactly for `a > 0`, when the rotation is
anticlockwise, and negative at infinity exactly for `a < 0`. This applies to the imaginary axis,
`v = i`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 3.22.
-/

public noncomputable section

open Filter Module Set
open scoped Manifold ContDiff Topology

namespace TauCeti.Examples.RotatingLine

variable {v : ℂ} (hv : v ≠ 0) (a : ℝ)

/-- The parametrization `s ↦ s v` of a real line in `ℂ`. -/
def line (v : ℂ) : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun s ↦ s • v, (contDiff_id.smul contDiff_const).contMDiff⟩

@[simp]
theorem line_apply (v : ℂ) (s : ℝ) : line v s = s • v :=
  (rfl)

/-- The parametrization of a line spanned by a nonzero vector is a smooth embedding. -/
theorem isSmoothEmbedding_line {v : ℂ} (hv : v ≠ 0) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ ↦ s • v := by
  have hL : ⇑(ContinuousLinearMap.toSpanSingleton ℝ v) = fun s : ℝ ↦ s • v :=
    funext (ContinuousLinearMap.toSpanSingleton_apply ℝ v)
  exact hL ▸ (ContinuousLinearMap.toSpanSingleton ℝ v).isSmoothEmbedding_of_injective
    (hL ▸ smul_left_injective ℝ hv)

/-- The rotation of the line `ℝ v` by the angle `a t` at time `t`. -/
def rotatingLine : SmoothIsotopy (line v) (line (circleMap 0 1 a * v)) :=
  .ofContDiff (fun p : ℝ × ℝ ↦ p.2 • (circleMap 0 1 (a * p.1) * v))
    (contDiff_snd.smul (((contDiff_circleMap 0 1).comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const))
    (fun s ↦ by simp [circleMap]) (fun s ↦ by simp) fun t _ ↦
      isSmoothEmbedding_line (v := circleMap 0 1 (a * t) * v)
        (mul_ne_zero (circleMap_ne_center one_ne_zero) hv)

@[simp]
theorem rotatingLine_apply (p : unitInterval × ℝ) :
    rotatingLine hv a p = p.2 • (circleMap 0 1 (a * p.1) * v) :=
  SmoothIsotopy.ofContDiff_apply ..

/-- Rotating a line in the plane is an isotopy of cylindrical Lagrangians. -/
theorem isCylindricalLagrangian_rotatingLine :
    (rotatingLine hv a).IsCylindricalLagrangian
      (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm)
      fun z : ℂ ↦ (2⁻¹ : ℝ) • z where
  isLagrangianMap t := (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_of_finrank_eq_one
    ((rotatingLine hv a).isSmoothEmbedding t) (finrank_self ℝ)
    Complex.finrank_real_complex).isLagrangianMap
  isProperMap := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨(rotatingLine hv a).contMDiff.continuous, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    simp only [rotatingLine_apply, norm_smul, norm_mul, norm_circleMap_zero, abs_one, one_mul]
    exact ((tendsto_norm_cocompact_atTop.comp
      isProperMap_snd_of_compactSpace.tendsto_cocompact).atTop_mul_const (norm_pos_iff.2 hv))
  eventually_flowOf_mem_iff := .of_forall fun z t s _ ↦ by
    simp only [flowOf_dilation, rotatingLine_apply]
    -- The line is a linear subspace, and the flow of `z / 2` rescales it.
    rw [← Submodule.span_singleton_eq_range]
    exact Submodule.smul_mem_iff _ (Real.exp_ne_zero _)

/-- The Liouville form on the time derivative of the rotation at the point `s v` is
`a |s v|² / 2`. -/
theorem contactVelocity_rotatingLine (t : unitInterval) (s : ℝ) :
    (rotatingLine hv a).contactVelocity stdComplexSymplecticForm.radialPrimitive t s =
      a * ‖s • v‖ ^ 2 / 2 := by
  have hθ : HasDerivAt (fun r : ℝ ↦ a * r) a t := by
    simpa using (hasDerivAt_id (t : ℝ)).const_mul a
  let g : ℝ → ℂ := fun r ↦ circleMap 0 1 (a * r) • (s • v)
  have hg : HasDerivAt g (deriv g t) t :=
    (((differentiable_circleMap 0 1 _).comp (t : ℝ) hθ.differentiableAt).smul_const
      (s • v)).hasDerivAt
  have hcurve : (fun r : unitInterval ↦ rotatingLine hv a (r, s)) = g ∘ Subtype.val :=
    funext fun r ↦ (rotatingLine_apply hv a (r, s)).trans (by simp [g, mul_left_comm])
  have hd : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) (fun r : unitInterval ↦ rotatingLine hv a (r, s)) t 1 =
      deriv g t := by
    rw [hcurve]
    exact hg.mvfderiv_comp_subtypeVal_Icc_one
  have hval := hθ.radialPrimitive_imInnerSymplecticForm_apply_deriv_circleMap_smul
    (differentiableAt_const (s • v))
  rw [deriv_const, imInnerSymplecticForm_complex] at hval
  have hzero : stdComplexSymplecticForm.radialPrimitive.val (s • v) ![(0 : ℂ)] = 0 :=
    (stdComplexSymplecticForm.radialPrimitive.val (s • v)).map_coord_zero 0 rfl
  rw [SmoothIsotopy.contactVelocity_def]
  -- The radial form is `ω(x, v) / 2`, for which the base point and the vector can be rewritten.
  refine (SymplecticForm.radialPrimitive_apply _ _ _).trans <|
    (congrArg (2⁻¹ * ·) (congrArg₂ (fun x w : ℂ ↦ stdComplexSymplecticForm x w)
      (congrFun hcurve t) hd)).trans ?_
  refine (SymplecticForm.radialPrimitive_apply _ (g t) (deriv g t)).symm.trans (hval.trans ?_)
  rw [hzero, zero_add]

/-- A condition on `a |s v|² / 2` holds outside a compact set exactly when it holds for `a`, if it
is invariant under positive rescaling. -/
private theorem eventually_iff {P : ℝ → Prop} (hP : ∀ c : ℝ, 0 < c → (P (a * c) ↔ P a)) :
    (∀ᶠ p in cocompact (unitInterval × ℝ), P ((rotatingLine hv a).contactVelocity
      stdComplexSymplecticForm.radialPrimitive p.1 p.2)) ↔ P a := by
  rw [← eventually_const (f := cocompact (unitInterval × ℝ)) (p := P a)]
  refine eventually_congr ?_
  filter_upwards [(isProperMap_snd_of_compactSpace (X := unitInterval) (Y := ℝ)).tendsto_cocompact
    isCompact_singleton.compl_mem_cocompact] with p hp
  rw [contactVelocity_rotatingLine, mul_div_assoc]
  exact hP _ (by have := smul_ne_zero hp hv; positivity)

/-- **A rotation of a line is positive at infinity exactly when it is anticlockwise.** -/
theorem isPositiveAtInfinity_rotatingLine_iff :
    (rotatingLine hv a).IsPositiveAtInfinity stdComplexSymplecticForm.radialPrimitive ↔ 0 < a :=
  ((rotatingLine hv a).isPositiveAtInfinity_iff _).trans
    (eventually_iff hv a (P := (0 < ·)) fun _ ↦ mul_pos_iff_of_pos_right)

/-- **A rotation of a line is negative at infinity exactly when it is clockwise.** -/
theorem isNegativeAtInfinity_rotatingLine_iff :
    (rotatingLine hv a).IsNegativeAtInfinity stdComplexSymplecticForm.radialPrimitive ↔ a < 0 :=
  ((rotatingLine hv a).isNegativeAtInfinity_iff _).trans
    (eventually_iff hv a (P := (· < 0)) fun _ hc ↦ by
      simpa only [not_le] using (mul_nonneg_iff_of_pos_right hc).not)

end TauCeti.Examples.RotatingLine
