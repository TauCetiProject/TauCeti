/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.CommonPerpendicular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPointVieta

/-!
# Matrix formula for the height of a common perpendicular

If a real invertible matrix `A` fixes both finite ideal endpoints of a geodesic and its
off-diagonal entries have opposite signs, the geodesic and the imaginary axis admit a common
perpendicular. Its foot on the imaginary axis has height `Real.sqrt (-A 0 1 / A 1 0)`.

## Main declaration

* `TauCeti.UpperHalfPlane.exists_commonPerpendicular_imaginaryAxis_im_eq_matrix_iff`
  characterizes the heights realized by common perpendiculars.

## References

* The gpt-lean-low-dimensional-topology authors give the common foot height in matrix entries.
  [HyperbolicCommonFootParameter.lean][foot], [Apache License, Version 2.0][license].

[foot]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L32-L91
[license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

/-- If `A` fixes the two finite ideal endpoints of `geodesicLine g` and has off-diagonal
entries of opposite signs, a common perpendicular with imaginary-axis foot height `h`
exists exactly when `h = Real.sqrt (-A 0 1 / A 1 0)`. -/
theorem exists_commonPerpendicular_imaginaryAxis_im_eq_matrix_iff {g : PSL(2, ℝ)}
    {A : GL (Fin 2) ℝ} {a b h : ℝ} (hA : A 0 1 * A 1 0 < 0)
    (hg₀ : g • ((0 : ℝ) : OnePoint ℝ) = a) (hg₁ : g • (∞ : OnePoint ℝ) = b)
    (ha : A • (a : OnePoint ℝ) = a) (hb : A • (b : OnePoint ℝ) = b) :
    (∃ (n : PSL(2, ℝ)) (p q : ℍ), GeodesicPerpendicularAt 1 n p ∧
      GeodesicPerpendicularAt n g q ∧ p.im = h) ↔ h = Real.sqrt (-A 0 1 / A 1 0) := by
  have hab : a ≠ b := by
    rintro rfl
    exact OnePoint.coe_ne_infty 0 (smul_left_cancel g (hg₀.trans hg₁.symm))
  have hratio := (A.add_mul_eq_of_smul_eq_self (right_ne_zero_of_mul hA.ne) hab ha hb).2
  have hprod : 0 < a * b := by
    rwa [hratio, neg_div, neg_pos, div_neg_iff, ← mul_neg_iff]
  rw [← hratio]
  constructor
  · rintro ⟨n, p, q, hp, hq, rfl⟩
    exact im_eq_sqrt_mul_of_commonPerpendicular_imaginaryAxis hprod hg₀ hg₁ hp hq
  · rintro rfl
    exact exists_commonPerpendicular_imaginaryAxis hprod hg₀ hg₁

end TauCeti.UpperHalfPlane
