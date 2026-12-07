/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# The Fourier transform and Euclidean motions

The Fourier transform intertwines the action of the motion group `ℝⁿ ⋊ SO(n)` on functions with
multiplication by a character and a rotation of the frequency: for `g = (a, k)`,
`𝓕 (f ∘ g⁻¹) ξ = e^{−2π i ⟪a, ξ⟫} 𝓕 f (k⁻¹ ξ)`. This is the starting point of the
Fourier-Hankel description of the representations of the motion group.

## Main results

* `TauCeti.MotionGroup.fourier_comp_motionApply`: the formula above, for functions with values in
  any complex normed space.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.1 and §4.4; Vol. 2, 1993, §9.1.
* B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Hankel.lean` (`fourier_comp_motionApply`),
  <https://github.com/bjbraams/lean-SFVK>: the proof by translation and rotation invariance is
  adapted from there.
-/

public section

noncomputable section

open Complex Real
open scoped FourierTransform RealInnerProductSpace

namespace TauCeti

namespace MotionGroup

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The Fourier transform of a moved function.** For a motion `g = (a, k)`, the Fourier
transform of `x ↦ f (g⁻¹ x)` at `ξ` is `e^{−2π i ⟪a, ξ⟫} 𝓕 f (k⁻¹ ξ)`. -/
theorem fourier_comp_motionApply (g : MotionGroup n) (f : EuclideanSpace ℝ (Fin n) → F)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x => f (motionApply g⁻¹ x)) ξ =
      Complex.exp (-(2 * π * ⟪g.left.toAdd, ξ⟫ : ℝ) * I) •
        𝓕 f ((↑(g.right⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ξ) := by
  set K := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g.right⁻¹)
  have hK (y : EuclideanSpace ℝ (Fin n)) :
      K y = (↑(g.right⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Submonoid.coe_inclusion,
      Matrix.toLpLin_apply]
  have hfun : (fun x => f (motionApply g⁻¹ x)) = fun x => (f ∘ K) (x - g.left.toAdd) := by
    ext x
    rw [motionApply_inv, Function.comp_apply, hK]
  rw [hfun, fourier_comp_sub_const, Real.fourier_comp_linearIsometry, hK, Circle.smul_def,
    Real.fourierChar_apply]
  -- The two sides differ only in the exponent of the character.
  congr 1
  push_cast
  congr 1
  ring

end MotionGroup

end TauCeti
