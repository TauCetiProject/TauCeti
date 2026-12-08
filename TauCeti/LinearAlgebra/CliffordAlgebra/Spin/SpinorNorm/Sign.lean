/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Units
public import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Range

/-!
# The real spinor norm

Over a linearly ordered field `K` a square class of units has a well-defined sign
(`Units.squareClassSign`). The *real spinor norm* of an orthogonal transformation `g` of a
finite-dimensional nondegenerate quadratic space over `K` is the sign of `θ(g) · [det g]`, where
`θ` is the spinor norm `CliffordAlgebra.orthogonalSpinorNorm` and `[det g]` the determinant square
class. It is a character `O(Q) →* ℤˣ`, taking the value `1` on the reflection in a vector of
negative norm and `-1` on the reflection in a vector of positive norm.

This is the normalisation of Gritsenko, Hulek and Sankaran, in which the reflection in `v` has real
spinor norm the sign of `-Q v`. For a lattice of signature `(2, n)` they write `O⁺` for the kernel
of the real spinor norm and identify it with the subgroup of isometries preserving each of the two
components of the associated period domain; more generally the kernel consists of the
transformations preserving the orientation of maximal positive definite subspaces. Those geometric
characterisations are not formalized here: this file gives the character and its values on
reflections, which by the Cartan–Dieudonné theorem determine it.

## Main definitions and results

* `Units.squareClassSign_squareClassHom_eq_one_iff` and
  `Units.squareClassSign_squareClassHom_eq_neg_one_iff`: the sign of the square class
  `squareClassHom u` of a unit `u` is `1` exactly when `0 < u`, and `-1` exactly when `u < 0`.
* `CliffordAlgebra.realSpinorNorm`: the real spinor norm `O(Q) →* ℤˣ`.
* `CliffordAlgebra.realSpinorNorm_reflectionOrthogonal`: the real spinor norm of a reflection `τ_v`
  is the sign of the square class `[-Q v]`.
* `CliffordAlgebra.realSpinorNorm_reflectionOrthogonal_eq_one_iff` and
  `CliffordAlgebra.realSpinorNorm_reflectionOrthogonal_eq_neg_one_iff`: a reflection `τ_v` has real
  spinor norm `1` exactly when `Q v < 0`, and `-1` exactly when `0 < Q v`.

## References

* V. Gritsenko, K. Hulek and G. K. Sankaran, *Abelianisation of orthogonal groups and the
  fundamental group of modular varieties*, J. Algebra 322 (2009), §1.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §55.
-/

public section

open QuadraticMap

namespace Units

open TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign of the square class `squareClassHom u` of a unit is its sign, the image under
`Units.signEquiv` of its class modulo positive units. -/
theorem squareClassSign_squareClassHom (u : Kˣ) :
    squareClassSign K (squareClassHom u) = signEquiv K (QuotientGroup.mk u) := by
  rw [squareClassHom_apply, squareClassSign_mk]

/-- The sign of the square class `squareClassHom u` is `1` exactly when the unit is positive. -/
@[simp] theorem squareClassSign_squareClassHom_eq_one_iff (u : Kˣ) :
    squareClassSign K (squareClassHom u) = 1 ↔ (0 : K) < u := by
  rw [squareClassHom_apply, squareClassSign_mk_eq_one_iff]

/-- The sign of the square class `squareClassHom u` is `-1` exactly when the unit is negative. -/
@[simp] theorem squareClassSign_squareClassHom_eq_neg_one_iff (u : Kˣ) :
    squareClassSign K (squareClassHom u) = -1 ↔ (u : K) < 0 := by
  rw [squareClassHom_apply, squareClassSign_mk_eq_neg_one_iff]

end Units

namespace CliffordAlgebra

open TauCeti

universe u v

variable {K : Type u} {V : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The real spinor norm** of an orthogonal transformation `g` of a nondegenerate quadratic space
over a linearly ordered field: the sign of the square class `θ(g) · [det g]`, where `θ` is the
spinor norm. It takes the value `1` on the reflection in a vector of negative norm and `-1` on the
reflection in a vector of positive norm. -/
noncomputable def realSpinorNorm (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    QuadraticMap.orthogonalGroup Q →* ℤˣ :=
  (Units.squareClassSign K).comp (orthogonalSpinorNorm Q hQ * orthogonalDetSquareClass Q)

theorem realSpinorNorm_apply (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (g : QuadraticMap.orthogonalGroup Q) :
    realSpinorNorm Q hQ g =
      Units.squareClassSign K (orthogonalSpinorNorm Q hQ g * orthogonalDetSquareClass Q g) :=
  (rfl)

/-- The real spinor norm of the reflection `τ_v` is the sign of the square class `[-Q v]`. -/
theorem realSpinorNorm_reflectionOrthogonal (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (v : V)
    [Invertible (Q v)] :
    realSpinorNorm Q hQ (QuadraticMap.reflectionOrthogonal Q v) =
      Units.squareClassSign K (squareClassHom (-unitOfInvertible (Q v))) :=
  congrArg (Units.squareClassSign K)
    (orthogonalSpinorNorm_mul_orthogonalDetSquareClass_reflectionOrthogonal Q hQ v)

/-- The real spinor norm of the reflection `τ_v` is `1` exactly when `v` has negative norm. -/
@[simp]
theorem realSpinorNorm_reflectionOrthogonal_eq_one_iff (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (v : V) [Invertible (Q v)] :
    realSpinorNorm Q hQ (QuadraticMap.reflectionOrthogonal Q v) = 1 ↔ Q v < 0 := by
  simp [realSpinorNorm_reflectionOrthogonal]

/-- The real spinor norm of the reflection `τ_v` is `-1` exactly when `v` has positive norm. -/
@[simp]
theorem realSpinorNorm_reflectionOrthogonal_eq_neg_one_iff (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (v : V) [Invertible (Q v)] :
    realSpinorNorm Q hQ (QuadraticMap.reflectionOrthogonal Q v) = -1 ↔ 0 < Q v := by
  simp [realSpinorNorm_reflectionOrthogonal]

end CliffordAlgebra
