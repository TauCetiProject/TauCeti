/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.Basis
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Siegel coefficients and their central characters

In Lie-frame coordinates the Siegel Levi is `GL₂ × 𝔾ₘ`. A change of frame `(g, u)`
acts on the polarized Hodge factor by `u g⁻ᵀ`. Thus the natural action on
`Sym^{a-b} ⊗ det^b` in a Hodge frame includes a factor `u^{a+b}`.
We keep the power of the multiplier independent to track changes of Hecke linearization.

* `TauCeti.siegelCoefficientRep` realizes the local action of `W_(a,b;c)` on
  `GL2CoefficientSpace`, with multiplier factor `u^{-c}`. Inverse transpose acts on
  the input matrix, so this construction never dualizes a symmetric power.
* `TauCeti.siegelCoefficientRep_natural_apply` identifies the natural action on every
  Levi element. `TauCeti.siegelCoefficientRep_diagGL_apply_basis` gives all torus weights.
* `TauCeti.charTwist_siegelCoefficientRep` computes arbitrary multiplier twists.
  On scalars the arithmetic twist by `ν⁻³` changes the exponent from `a+b` to `a+b-6`.

These are statements about algebraic representations on frames. Comparing the associated
automorphic bundles with analytic realizations also requires adelic transport.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular symplectic
  representations*, §5.3, pp. 23 and 26–27 (coefficient and normalization conventions).
* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §4.3.1
  (polarized frames).
-/

public section

noncomputable section

open Matrix GeneralLinearGroup

namespace TauCeti

variable (R : Type) [CommRing R] (a b c : ℤ)

/-- The Siegel Levi coefficient `W_(a,b;c)` for `a ≥ b`, using the inverse transpose
on the Lie block and the `-c` power of the multiplier. As for `gl2CoefficientRep`,
the symmetric degree is truncated to zero outside the dominant range. -/
def siegelCoefficientRep :
    Representation R (GL (Fin 2) R × Rˣ) (GL2CoefficientSpace R a b) :=
  Representation.charTwist (MonoidHom.snd _ _ ^ (-c))
    ((gl2CoefficientRep R a b).comp (inverseTranspose.toMonoidHom.comp (MonoidHom.fst _ _)))

variable {R a b c}

/-- Action in Lie-frame coordinates. -/
@[simp]
theorem siegelCoefficientRep_apply (p : GL (Fin 2) R × Rˣ) :
    siegelCoefficientRep R a b c p =
      ((p.2 ^ (-c) : Rˣ) : R) • gl2CoefficientRep R a b (inverseTranspose p.1) := by
  simp [siegelCoefficientRep]

/-- At the natural central coordinate the coefficient is exactly the symmetric power
with determinant twist evaluated on the polarized Hodge frame change. -/
theorem siegelCoefficientRep_natural_apply (hab : b ≤ a) (g : GL (Fin 2) R) (u : Rˣ)
    (v : GL2CoefficientSpace R a b) :
    siegelCoefficientRep R a b (-a - b) (g, u) v =
      gl2CoefficientRep R a b (scalar (Fin 2) u * inverseTranspose g) v := by
  simp only [siegelCoefficientRep_apply, LinearMap.smul_apply]
  rw [map_mul, mul_apply_eq_comp,
    gl2CoefficientRep_scalar hab, show -(-a - b) = a + b by omega]

/-- On the monomial indexed by `i` the two Lie exponents are `-b-i` and `i-a`.
In particular the first monomial has derived weight `(-b,-a)`. -/
theorem siegelCoefficientRep_diagGL_apply_basis (hab : b ≤ a) (t : Fin 2 → Rˣ) (u : Rˣ)
    (i : Fin ((a - b).toNat + 1)) :
    siegelCoefficientRep R a b c (GeneralLinearGroup.diagonal t, u)
        (gl2CoefficientBasis R a b i) =
      ((u ^ (-c) * (t 0 ^ (-b - i) * t 1 ^ (i - a)) : Rˣ) : R) •
        gl2CoefficientBasis R a b i := by
  simp only [siegelCoefficientRep_apply, LinearMap.smul_apply]
  rw [inverseTranspose_diagGL,
    gl2CoefficientRep_diagGL_apply_basis hab, smul_smul]
  simp only [_root_.inv_zpow', neg_neg, neg_add_rev, sub_eq_add_neg, Units.val_mul, add_comm]

/-- A twist by `ν^t` subtracts `t` from the central coordinate, on the same carrier. -/
theorem charTwist_siegelCoefficientRep (t : ℤ) :
    Representation.charTwist (MonoidHom.snd _ _ ^ t) (siegelCoefficientRep R a b c) =
      siegelCoefficientRep R a b (c - t) := by
  rw [siegelCoefficientRep, Representation.charTwist_charTwist, siegelCoefficientRep,
    show -(c - t) = t + -c by omega]
  congr 1
  ext p
  simp [_root_.zpow_add]

/-- The scalar matrix `x I₄` has Lie block `x I₂` and multiplier `x²`.
Its exponent is the negative of the central parameter `a+b+2c`. -/
theorem siegelCoefficientRep_scalar (hab : b ≤ a) (x : Rˣ) (v : GL2CoefficientSpace R a b) :
    siegelCoefficientRep R a b c (scalar (Fin 2) x, x ^ 2) v =
      ((x ^ (-(a + b + 2 * c)) : Rˣ) : R) • v := by
  have hx : inverseTranspose (scalar (Fin 2) x) = scalar (Fin 2) x⁻¹ := by
    rw [← diagGL_const, inverseTranspose_diagGL, diagGL_const]
  have hpow : (x ^ 2) ^ (-c) * x⁻¹ ^ (a + b) = x ^ (-(a + b + 2 * c)) := by
    rw [← zpow_natCast x 2, ← _root_.zpow_mul, _root_.inv_zpow', ← _root_.zpow_add]
    congr 1
    omega
  simp only [siegelCoefficientRep_apply, LinearMap.smul_apply]
  rw [hx, gl2CoefficientRep_scalar hab,
    smul_smul, ← Units.val_mul, hpow]

/-- On the natural Hodge coefficient the scalar exponent is the sum of the two weights. -/
theorem siegelCoefficientRep_natural_scalar (hab : b ≤ a) (x : Rˣ)
    (v : GL2CoefficientSpace R a b) :
    siegelCoefficientRep R a b (-a - b) (scalar (Fin 2) x, x ^ 2) v =
      ((x ^ (a + b) : Rˣ) : R) • v := by
  rw [siegelCoefficientRep_scalar hab, show -(a + b + 2 * (-a - b)) = a + b by omega]

/-- The arithmetic normalization of the natural coefficient has coordinate `3-a-b`. -/
theorem charTwist_siegelCoefficientRep_natural :
    Representation.charTwist (MonoidHom.snd _ _ ^ (-3 : ℤ))
        (siegelCoefficientRep R a b (-a - b)) =
      siegelCoefficientRep R a b (3 - a - b) := by
  rw [charTwist_siegelCoefficientRep, show -a - b - -3 = 3 - a - b by omega]

/-- Scalar action on the arithmetically normalized coefficient. -/
theorem siegelCoefficientRep_arithmetic_scalar (hab : b ≤ a) (x : Rˣ)
    (v : GL2CoefficientSpace R a b) :
    siegelCoefficientRep R a b (3 - a - b) (scalar (Fin 2) x, x ^ 2) v =
      ((x ^ (a + b - 6) : Rˣ) : R) • v := by
  rw [siegelCoefficientRep_scalar hab, show -(a + b + 2 * (3 - a - b)) = a + b - 6 by omega]

end TauCeti
