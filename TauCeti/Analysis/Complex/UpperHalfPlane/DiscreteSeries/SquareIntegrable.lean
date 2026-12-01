/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SpecialLinearTwo
import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic

/-!
# Square integrability of the holomorphic discrete series

Let `π_n` be the weight-`n` action of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of the upper
half-plane (`TauCeti.holomorphicDiscreteSeries`), and let `K_i ∈ A²_n` be the reproducing kernel
vector of the point `i`, so that `⟪K_i, u⟫ = u(i)`. For the Haar measure on `SL(2, ℝ)` normalized
as in `Matrix.SpecialLinearGroup.instMeasureSpaceSL2R` (hyperbolic area on `ℍ` and mass one on the
stabilizer of `i`), the matrix coefficient `g ↦ ⟪K_i, π_n(g) u⟫` is square integrable with

`∫ |⟪K_i, π_n(g) u⟫|² dg = ‖u‖²`

for every `u ∈ A²_n` (`TauCeti.eLpNorm_inner_discreteSeriesKernelI`). So the matrix
coefficients of `π_n` against `K_i` are square integrable, and the coefficient map
`u ↦ ⟪K_i, π_n(·) u⟫` is an isometry into `L²`. For `n ≤ 1` the space `A²_n` is zero, so the
statement is empty there; nonvanishing of `A²_n` and irreducibility of `π_n` for `n ≥ 2`, and
square integrability of the general coefficients `⟪v, π_n(·) u⟫`, are not proved here.

The proof is a change of variables. Since `Im(g • i) = |j(g, i)| ^ (-2)`, the value
`(π_n(g⁻¹) u)(i) = j(g, i) ^ (-n) u(g • i)` satisfies
`|(π_n(g⁻¹) u)(i)|² = Im(g • i) ^ n |u(g • i)|²`, a function of `g • i` alone. The orbit map
`g ↦ g • i` carries the Haar measure to the hyperbolic area `y ^ (-2) dx dy`
(`Matrix.SpecialLinearGroup.measurePreserving_smul_I`), so the integral over `SL(2, ℝ)` is
`∫_ℍ y ^ n |u|² y ^ (-2) dx dy = ‖u‖²`; the Haar measure is inversion invariant, which
turns `π_n(g⁻¹)` into `π_n(g)`.

## Main results

* `TauCeti.lintegral_enorm_discreteSeriesFun_inv_I_sq`: for `f` continuous on `ℍ`,
  `∫ |(π_n(g⁻¹) f)(i)|² dg = ∫ |f|² y ^ (n - 2) dx dy`.
* `TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq` and
  `TauCeti.eLpNorm_inner_discreteSeriesKernelI`: `‖⟪K_i, π_n(·) u⟫‖_{L²} = ‖u‖`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Set Matrix.SpecialLinearGroup
open scoped ENNReal InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- At the point `i`, `|(π_n(g⁻¹) f)(i)|² = Im(g • i) ^ n |f(g • i)|²`. -/
theorem enorm_discreteSeriesFun_inv_I_sq (g : SL(2, ℝ)) (f : ℂ → ℂ) :
    ‖discreteSeriesFun n g⁻¹ f (UpperHalfPlane.I : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((g • UpperHalfPlane.I).im ^ n) * ‖f ↑(g • UpperHalfPlane.I)‖ₑ ^ 2 := by
  simpa using ofReal_im_pow_mul_enorm_discreteSeriesFun_sq (n := n) g⁻¹ f UpperHalfPlane.I

/-- **Change of variables to the upper half-plane.** For `f` continuous on `ℍ`,
`∫ |(π_n(g⁻¹) f)(i)|² dg = ∫ |f|² y ^ (n - 2) dx dy`, for the Haar measure of `SL(2, ℝ)` that the
orbit map `g ↦ g • i` carries to the hyperbolic area. -/
theorem lintegral_enorm_discreteSeriesFun_inv_I_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f UpperHalfPlane.upperHalfPlaneSet) :
    ∫⁻ g : SL(2, ℝ), ‖discreteSeriesFun n g⁻¹ f (UpperHalfPlane.I : ℂ)‖ₑ ^ 2 =
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure (n - 2) := by
  have hcont : Continuous fun τ : UpperHalfPlane ↦ f τ :=
    hf.comp_continuous UpperHalfPlane.continuous_coe fun τ ↦ τ.im_pos
  simp_rw [enorm_discreteSeriesFun_inv_I_sq]
  rw [lintegral_upperHalfPlaneWeightedMeasure, sub_add_cancel]
  simp_rw [Real.rpow_natCast]
  exact measurePreserving_smul_I.lintegral_comp
    (f := fun τ : UpperHalfPlane ↦ ENNReal.ofReal (τ.im ^ n) * ‖f τ‖ₑ ^ 2)
    (((UpperHalfPlane.continuous_im.pow n).measurable.ennreal_ofReal).mul
      (hcont.measurable.eNorm.pow_const 2))

/-- The reproducing kernel vector `K_i ∈ A²_n` of the point `i`, characterized by
`⟪K_i, u⟫ = u(i)` (`TauCeti.inner_discreteSeriesKernelI`). -/
def discreteSeriesKernelI (n : ℕ) : discreteSeriesSpace n :=
  RKHS.kerFun (discreteSeriesSpace n) ⟨Complex.I, mem_upperHalfPlaneOpens.2 (by simp)⟩ 1

/-- Unfolding lemma for `TauCeti.discreteSeriesKernelI`. -/
theorem discreteSeriesKernelI_def (n : ℕ) :
    discreteSeriesKernelI n =
      RKHS.kerFun (discreteSeriesSpace n) ⟨Complex.I, mem_upperHalfPlaneOpens.2 (by simp)⟩ 1 :=
  (rfl)

/-- The reproducing property of `K_i`: `⟪K_i, u⟫ = u(i)`. -/
theorem inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    ⟪discreteSeriesKernelI n, u⟫_ℂ = WeightedBergmanSpace.representative u Complex.I :=
  WeightedBergmanSpace.kerFun_one_inner _ u

/-- **Square integrability of the `K_i` matrix coefficients**, integral form: for the kernel
vector `K_i` of the point `i`, `∫ |⟪K_i, π_n(g) u⟫|² dg = ∫ |u|² y ^ (n - 2) dx dy`. -/
theorem lintegral_enorm_inner_discreteSeriesKernelI_sq (u : discreteSeriesSpace n) :
    ∫⁻ g : SL(2, ℝ),
        ‖⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ z, ‖WeightedBergmanSpace.representative u z‖ₑ ^ 2
        ∂upperHalfPlaneWeightedMeasure (n - 2) := by
  have hrep (g : SL(2, ℝ)) :
      ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ =
        discreteSeriesFun n g (WeightedBergmanSpace.representative u)
          (UpperHalfPlane.I : ℂ) := by
    rw [inner_discreteSeriesKernelI, discreteSeriesFun_coe]
    exact representative_holomorphicDiscreteSeries g u UpperHalfPlane.I
  simp_rw [hrep]
  rw [← lintegral_inv_eq_self]
  exact lintegral_enorm_discreteSeriesFun_inv_I_sq
    (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn

/-- The matrix coefficient `g ↦ ⟪K_i, π_n(g) u⟫ = j(g⁻¹, i) ^ (-n) u(g⁻¹ • i)` is continuous. -/
private theorem continuous_inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦
      ⟪discreteSeriesKernelI n,
        holomorphicDiscreteSeries n g u⟫_ℂ := by
  simp_rw [inner_discreteSeriesKernelI]
  have h (g : SL(2, ℝ)) := representative_holomorphicDiscreteSeries (n := n) g u UpperHalfPlane.I
  simp only [UpperHalfPlane.coe_I] at h
  simp_rw [h]
  have hdenom : Continuous fun g : SL(2, ℝ) ↦ UpperHalfPlane.denom (mapGL ℝ g⁻¹) Complex.I := by
    simp only [UpperHalfPlane.denom, mapGL_coe_matrix]
    fun_prop
  have hsmul : Continuous fun g : SL(2, ℝ) ↦ g⁻¹ • UpperHalfPlane.I :=
    continuous_inv.smul continuous_const
  refine ((hdenom.pow n).inv₀ fun g ↦ pow_ne_zero n ?_).mul ?_
  · simpa using UpperHalfPlane.denom_ne_zero (mapGL ℝ g⁻¹) UpperHalfPlane.I
  exact (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn
    |>.comp_continuous (UpperHalfPlane.continuous_coe.comp hsmul)
      fun g ↦ (g⁻¹ • UpperHalfPlane.I).im_pos

/-- **Square integrability of the `K_i` matrix coefficients**: for the kernel vector `K_i` of the
point `i`, the matrix coefficient `g ↦ ⟪K_i, π_n(g) u⟫` has `L²` norm `‖u‖` for the Haar measure of
`SL(2, ℝ)` normalized by the hyperbolic area of `ℍ` and mass one on the stabilizer of `i`. So the
coefficient map `u ↦ ⟪K_i, π_n(·) u⟫` is an isometry of `A²_n` into `L²(SL(2, ℝ))`; this is
trivial when `A²_n = 0`, and nonvanishing of `A²_n` is not proved here. -/
theorem eLpNorm_inner_discreteSeriesKernelI (u : discreteSeriesSpace n) :
    eLpNorm (fun g : SL(2, ℝ) ↦
        ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g u⟫_ℂ) 2
      volume = ENNReal.ofReal ‖u‖ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (continuous_inner_discreteSeriesKernelI u).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_enorm_inner_discreteSeriesKernelI_sq,
    ← WeightedBergmanSpace.eLpNorm_representative,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_upperHalfPlaneWeightedMeasure
        (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

end TauCeti
