/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Integer units acting on the real line

The integer units act by smooth maps, and the derivative of multiplication by `1` or `-1`
preserves the product of tangent coordinates.

## References

* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open scoped ContDiff Manifold

/-- Each integer unit acts smoothly on the real line through scalar multiplication. -/
instance TauCeti.instContMDiffConstSMulIntUnitsReal (m : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℝ) m ℤˣ ℝ :=
  IsScalarTower.contMDiffConstSMul ℝ

/-- The differential of an integer unit acting on the real line preserves the product of
the two tangent coordinates. -/
theorem Units.mul_mfderiv_real_smul (u : ℤˣ) (z : ℝ)
    (v w : TangentSpace 𝓘(ℝ) z) :
    NormedSpace.fromTangentSpace (u • z) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (u • ·) z v) *
        NormedSpace.fromTangentSpace (u • z) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (u • ·) z w) =
      NormedSpace.fromTangentSpace z v * NormedSpace.fromTangentSpace z w := by
  rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.mvfderiv_smul_left,
    TauCeti.mvfderiv_smul_left, Int.units_smul_eq_cast_mul, Int.units_smul_eq_cast_mul]
  exact Int.cast_units_mul_mul_cast u (NormedSpace.fromTangentSpace z v)
    (NormedSpace.fromTangentSpace z w)
