/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Trivialization

/-!
# The `∂bar`-derivative of a complex function in a chart

For a function `N : V → F` from a real vector space with a field `J` of endomorphisms to a complex
normed space, `TauCeti.dbarFunctionInChart N J (y, η) = (dN_y (η) + i dN_y (J_y η)) / 2` is the
`∂bar`-derivative
of `N` at `y` in the direction `η`, as a function of the pair `(y, η)`. Read in the chart of an
almost complex manifold `(X, J)` at `q`, it is
`TauCeti.SmoothAlmostComplexStructure.dbarFunction` of a function on `X`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunctionInChart_extChartAt_eq_dbarFunction`).

As a function of the pair it is `C¹` where `N` is `C²` and `J` is `C¹`
(`TauCeti.contDiffAt_dbarFunctionInChart`), and its derivative is given by the product rule
(`TauCeti.hasFDerivAt_dbarFunctionInChart`). At the velocity `(u z, du_z (1))` of a holomorphic
curve `u`, where `dN` is complex linear at `u z` (`dN (J η) = i dN (η)`), its derivative in the
direction `(ξ z, 0)` of a field `ξ` on which `dN` is constant is `-(i / 2) dN (L ξ)`, where `L` is
the linearized Cauchy–Riemann operator at `u`
(`TauCeti.fderiv_dbarFunctionInChart_eq_cauchyRiemannLinearization`). This is the first-order term
of `∂bar N` along a family of maps moving off `u` in the direction `ξ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator).
-/

public section

noncomputable section

open Bundle Complex Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

section Calculus

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The `∂bar`-derivative `(dN_y (η) + I dN_y (J_y η)) / 2` of a function `N` on a vector space, as
a function of the point `y` and the velocity `η`. It is the reading in a chart of
`TauCeti.SmoothAlmostComplexStructure.dbarFunction`
(`TauCeti.SmoothAlmostComplexStructure.dbarFunctionInChart_extChartAt_eq_dbarFunction`). -/
def dbarFunctionInChart (N : V → F) (J : V → V →L[ℝ] V) (p : V × V) : F :=
  (2⁻¹ : ℝ) • (fderiv ℝ N p.1 p.2 + I • fderiv ℝ N p.1 (J p.1 p.2))

variable {N : V → F} {J : V → V →L[ℝ] V} {y₀ η₀ : V}

theorem dbarFunctionInChart_apply (N : V → F) (J : V → V →L[ℝ] V) (y η : V) :
    dbarFunctionInChart N J (y, η) = (2⁻¹ : ℝ) • (fderiv ℝ N y η + I • fderiv ℝ N y (J y η)) := by
  rw [dbarFunctionInChart]

/-- `dbarFunctionInChart` is `C¹` where the function is `C²` and the structure is `C¹`. -/
theorem contDiffAt_dbarFunctionInChart (hN : ContDiffAt ℝ 2 N y₀) (hJ : ContDiffAt ℝ 1 J y₀) :
    ContDiffAt ℝ 1 (dbarFunctionInChart N J) (y₀, η₀) := by
  have h1 : ContDiffAt ℝ 1 (fun p : V × V ↦ fderiv ℝ N p.1) (y₀, η₀) :=
    (hN.fderiv_right (m := 1) (by norm_num)).comp (y₀, η₀) contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun p : V × V ↦ J p.1) (y₀, η₀) := hJ.comp (y₀, η₀) contDiffAt_fst
  unfold dbarFunctionInChart
  exact contDiffAt_const.smul ((h1.clm_apply contDiffAt_snd).add
    (contDiffAt_const.smul (h1.clm_apply (h2.clm_apply contDiffAt_snd))))

/-- The derivative of `dbarFunctionInChart` at `(y₀, η₀)`, by the product rule. -/
theorem hasFDerivAt_dbarFunctionInChart (hN : DifferentiableAt ℝ (fderiv ℝ N) y₀)
    (hJ : DifferentiableAt ℝ J y₀) :
    HasFDerivAt (dbarFunctionInChart N J) ((2⁻¹ : ℝ) •
      ((fderiv ℝ N y₀ ∘L .snd ℝ V V + (fderiv ℝ (fderiv ℝ N) y₀ ∘L .fst ℝ V V).flip η₀) +
        I • (fderiv ℝ N y₀ ∘L (J y₀ ∘L .snd ℝ V V + (fderiv ℝ J y₀ ∘L .fst ℝ V V).flip η₀) +
          (fderiv ℝ (fderiv ℝ N) y₀ ∘L .fst ℝ V V).flip (J y₀ η₀)))) (y₀, η₀) := by
  have h1 := hN.hasFDerivAt.comp (y₀, η₀) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := hJ.hasFDerivAt.comp (y₀, η₀) (hasFDerivAt_fst (𝕜 := ℝ))
  have h3 := hasFDerivAt_snd (𝕜 := ℝ) (p := (y₀, η₀))
  unfold dbarFunctionInChart
  exact ((h1.clm_apply h3).add ((h1.clm_apply (h2.clm_apply h3)).const_smul I)).const_smul
    (2⁻¹ : ℝ)

/-- The derivative of `dbarFunctionInChart` at the velocity of a holomorphic curve `u`, at a point
`u z` where `dN` is complex linear (`dN (J η) = I • dN η`), along a field `ξ` on which `dN` is
constant, is minus `I / 2` times `dN` of the linearized Cauchy–Riemann operator. -/
theorem fderiv_dbarFunctionInChart_eq_cauchyRiemannLinearization {u ξ : ℂ → V} {z : ℂ} {c : F}
    (hN : ContDiffAt ℝ 2 N (u z)) (hJ : DifferentiableAt ℝ J (u z))
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z)
    (hNξ : ∀ᶠ w in 𝓝 z, fderiv ℝ N (u w) (ξ w) = c)
    (hNJ : ∀ η, fderiv ℝ N (u z) (J (u z) η) = I • fderiv ℝ N (u z) η)
    {j : ℂ →L[ℝ] ℂ} (hj : j 1 = I) (hhol : cauchyRiemannOperator j J u z = 0) :
    fderiv ℝ (dbarFunctionInChart N J) (u z, fderiv ℝ u z 1) (ξ z, 0) =
      -((2⁻¹ : ℝ) • I • fderiv ℝ N (u z) (cauchyRiemannLinearization j J u ξ z 1)) := by
  have hdN : DifferentiableAt ℝ (fderiv ℝ N) (u z) :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hN.isSymmSndFDerivAt (by simp)
  -- Differentiate `dN (ξ) = c` along the curve.
  have hξ' (h : ℂ) : fderiv ℝ (fderiv ℝ N) (u z) (ξ z) (fderiv ℝ u z h) =
      -fderiv ℝ N (u z) (fderiv ℝ ξ z h) := by
    have h1 := ((hdN.hasFDerivAt.comp z hu.hasFDerivAt).clm_apply hξ.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun w ↦ (fderiv ℝ N ∘ u) w (ξ w)) z = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun w ↦ (fderiv ℝ N ∘ u) w (ξ w))
        (f := fun _ ↦ c) hNξ, fderiv_const_apply]
    have h3 := congrArg (· h) (h1.symm.trans h2)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Function.comp_apply, zero_apply] at h3
    rw [hsymm]
    linear_combination (norm := module) h3
  have hhol' : J (u z) (fderiv ℝ u z 1) = fderiv ℝ u z I := by
    rw [← hj, fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol]
  rw [(hasFDerivAt_dbarFunctionInChart hdN hJ).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, zero_add, cauchyRiemannLinearization_apply, map_sub, hj, hNJ, hhol', hξ', smul_sub,
    smul_smul, I_mul_I, neg_one_smul]
  module

end Calculus

namespace SmoothAlmostComplexStructure

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : X → F} {q p : X}

/-- `TauCeti.dbarFunctionInChart` in the chart at `q` is the `∂bar`-derivative of functions on `X`:
at the chart image of a point `p` near `q`, in the direction of a model vector `η`, it is
`∂bar N` at `p` applied to the tangent vector that `η` represents in the chart at `q`. -/
theorem dbarFunctionInChart_extChartAt_eq_dbarFunction (J : SmoothAlmostComplexStructure I' X)
    (hp : p ∈ (extChartAt I' q).source) (η : W) :
    dbarFunctionInChart (N ∘ (extChartAt I' q).symm) (J.inChart q) (extChartAt I' q p, η) =
      J.dbarFunction N p ((trivializationAt W (TangentSpace I') q).symm p η) := by
  rw [dbarFunctionInChart, fderiv_comp_extChartAt_symm_apply q hp,
    fderiv_comp_extChartAt_symm_apply q hp, J.inChart_extChartAt_apply q hp,
    Trivialization.symm_proj_apply _ ⟨p, _⟩
      (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hp),
    J.dbarFunction_apply]

end SmoothAlmostComplexStructure

end TauCeti
