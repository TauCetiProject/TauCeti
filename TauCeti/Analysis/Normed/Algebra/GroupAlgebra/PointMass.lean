/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
public import TauCeti.MeasureTheory.Measure.Count.Topology
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Point masses in the convolution algebra of a discrete group

For a discrete group `G` the convolution algebra `ℓ¹(G)` is `TauCeti.L1GroupAlgebra 𝕜 count`, for
the counting measure on `G`. This file defines the point mass `δ_g`, the indicator function of
`{g}`, as the element `TauCeti.L1GroupAlgebra.pointMass 𝕜 g` of this algebra. It has norm `1`
(`TauCeti.L1GroupAlgebra.norm_pointMass`) and integral `1`
(`TauCeti.L1GroupAlgebra.integral_pointMass`).

Convolution with `δ_g` on the left is left translation by `g`
(`TauCeti.L1GroupAlgebra.pointMass_mul`), and on the right it is right translation by `g⁻¹`
(`TauCeti.L1GroupAlgebra.mul_pointMass`). Hence `δ_g * δ_h = δ_(g * h)`
(`TauCeti.L1GroupAlgebra.pointMass_mul_pointMass`), and `δ_1` is a two-sided identity of `ℓ¹(G)`
(`TauCeti.L1GroupAlgebra.pointMass_one_mul`, `TauCeti.L1GroupAlgebra.mul_pointMass_one`). The
involution sends `δ_g` to `δ_(g⁻¹)` (`TauCeti.L1GroupAlgebra.star_pointMass`).

The underlying element of `L¹` is Mathlib's `MeasureTheory.indicatorConstLp`
(`TauCeti.L1GroupAlgebra.ofConv_pointMass`), whose API gives the integral over any measurable set.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, Clarendon Press (2000), §3.3.
-/

public section

open MeasureTheory MeasureTheory.Measure Set

namespace TauCeti.L1GroupAlgebra

variable {G 𝕜 : Type*} [MeasurableSpace G]

section MeasurableSingletonClass

variable [MeasurableSingletonClass G] [NormedAddCommGroup 𝕜] [One 𝕜]

variable (𝕜) in
/-- The point mass `δ_g` in `ℓ¹(G)`: the class of the indicator function of `{g}`. -/
noncomputable def pointMass (g : G) : L1GroupAlgebra 𝕜 (count : Measure G) :=
  toConv (indicatorConstLp 1 (measurableSet_singleton g) (by simp) 1)

/-- The point mass at `g` as an element of `L¹`. -/
theorem ofConv_pointMass (g : G) : (pointMass 𝕜 g).ofConv =
    indicatorConstLp 1 (measurableSet_singleton g) (by simp : count {g} ≠ ⊤) 1 := by
  rw [pointMass, ofConv_toConv]

/-- The point mass at `g` is the indicator function of `{g}`. This is an equality of functions, as
only the empty set is null for the counting measure. -/
@[simp]
theorem coeFn_ofConv_pointMass (g : G) : ⇑(pointMass 𝕜 g).ofConv = indicator {g} 1 := by
  rw [ofConv_pointMass]
  exact funext (ae_count_iff.1 indicatorConstLp_coeFn)

/-- Point masses have norm `1`. -/
@[simp]
theorem norm_pointMass [NormOneClass 𝕜] (g : G) : ‖pointMass 𝕜 g‖ = 1 := by
  simp [norm_def, ofConv_pointMass, norm_indicatorConstLp]

/-- Point masses have integral `1`. -/
theorem integral_pointMass [NormedSpace ℝ 𝕜] [CompleteSpace 𝕜] (g : G) :
    ∫ x, (pointMass 𝕜 g).ofConv x ∂count = 1 := by
  simp [ofConv_pointMass, integral_indicatorConstLp, -coeFn_ofConv_pointMass]

end MeasurableSingletonClass

variable [Group G] [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]

section NormedField

variable [NormedField 𝕜]

/-- Left translation by `g` moves the point mass at `h` to `g * h`. -/
@[simp]
theorem leftTranslation_pointMass (g h : G) :
    leftTranslation 𝕜 count g (pointMass 𝕜 h) = pointMass 𝕜 (g * h) := by
  ext1
  refine Lp.ext ((coeFn_ofConv_leftTranslation _ _).trans (.of_forall fun x ↦ ?_))
  classical simp [indicator_apply, inv_mul_eq_iff_eq_mul]

variable [NormedSpace ℝ 𝕜]

/-- Weighted right translation by `g` moves the point mass at `h` to `h * g⁻¹`. -/
@[simp]
theorem rightTranslation_pointMass (g h : G) :
    rightTranslation 𝕜 count g (pointMass 𝕜 h) = pointMass 𝕜 (h * g⁻¹) := by
  ext1
  refine Lp.ext ((coeFn_ofConv_rightTranslation _ _).trans (.of_forall fun x ↦ ?_))
  classical
  simp [modularCharacter_eq_one_of_discreteTopology, indicator_apply, eq_mul_inv_iff_mul_eq]

/-- The involution sends the point mass at `g` to the point mass at `g⁻¹`. -/
@[simp]
theorem star_pointMass [StarRing 𝕜] [NormedStarGroup 𝕜] (g : G) :
    star (pointMass 𝕜 g) = pointMass 𝕜 g⁻¹ := by
  ext1
  refine Lp.ext ((coeFn_ofConv_star _).trans (.of_forall fun x ↦ ?_))
  classical
  simp [modularCharacter_eq_one_of_discreteTopology, indicator_apply, inv_eq_iff_eq_inv, apply_ite]

end NormedField

section Convolution

variable [NormedField 𝕜] [NormedSpace ℝ 𝕜] in
-- The convolution formula needs completeness. The real scalar action makes `𝕜` a normed algebra.
local instance : CompleteSpace 𝕜 := by
  have := NonUnitalNonAssocRing.isScalarTower_real 𝕜
  have := NonUnitalNonAssocRing.smulCommClass_real 𝕜
  let : NormedAlgebra ℝ 𝕜 :=
    { Algebra.ofModule smul_mul_assoc mul_smul_comm with
      norm_smul_le := _root_.norm_smul_le }
  exact NormedAlgebra.Real.completeSpace 𝕜

variable [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]

/-- Convolution on the left with the point mass at `g` is left translation by `g`. -/
theorem pointMass_mul (g : G) (f : L1GroupAlgebra 𝕜 (count : Measure G)) :
    pointMass 𝕜 g * f = leftTranslation 𝕜 count g f := by
  ext1
  refine Lp.ext (((ofConv_mul_ae_eq _ _).trans (.of_forall fun x ↦ ?_)).trans
    (coeFn_ofConv_leftTranslation g f).symm)
  beta_reduce
  rw [integral_count_eq_single g fun y hy ↦ by simp [hy]]
  simp

/-- Convolution on the right with the point mass at `g` is right translation by `g⁻¹`. -/
theorem mul_pointMass (f : L1GroupAlgebra 𝕜 (count : Measure G)) (g : G) :
    f * pointMass 𝕜 g = rightTranslation 𝕜 count g⁻¹ f := by
  ext1
  refine Lp.ext (((ofConv_mul_ae_eq _ _).trans (.of_forall fun x ↦ ?_)).trans
    (coeFn_ofConv_rightTranslation g⁻¹ f).symm)
  beta_reduce
  -- Only `y = x * g⁻¹` contributes, as the second factor is supported at `y⁻¹ * x = g`.
  have hsupp (y : G) (hy : y ≠ x * g⁻¹) : f.ofConv y * (pointMass 𝕜 g).ofConv (y⁻¹ * x) = 0 := by
    have hx : x ≠ y * g := fun h ↦ hy (eq_mul_inv_of_mul_eq h.symm)
    simp [inv_mul_eq_iff_eq_mul, hx]
  rw [integral_count_eq_single (x * g⁻¹) hsupp]
  simp [modularCharacter_eq_one_of_discreteTopology]

/-- The convolution of the point masses at `g` and `h` is the point mass at `g * h`. -/
@[simp]
theorem pointMass_mul_pointMass (g h : G) :
    pointMass 𝕜 g * pointMass 𝕜 h = pointMass 𝕜 (g * h) := by
  rw [pointMass_mul, leftTranslation_pointMass]

/-- The point mass at `1` is a left identity of `ℓ¹(G)`. -/
@[simp]
theorem pointMass_one_mul (f : L1GroupAlgebra 𝕜 (count : Measure G)) :
    pointMass 𝕜 1 * f = f := by
  simp [pointMass_mul]

/-- The point mass at `1` is a right identity of `ℓ¹(G)`. -/
@[simp]
theorem mul_pointMass_one (f : L1GroupAlgebra 𝕜 (count : Measure G)) :
    f * pointMass 𝕜 1 = f := by
  simp [mul_pointMass]

end Convolution

end TauCeti.L1GroupAlgebra
