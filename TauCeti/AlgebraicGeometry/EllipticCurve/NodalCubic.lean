/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular

/-!
# The nodal Weierstrass cubic

The curve `y² = x³ + x²` has projective equation `Y²Z = X²(X + Z)`.
This file defines it over any commutative ring, records its coefficients, base changes and
invariants, and proves that the origin is singular. Over a field of characteristic other than
two its tangent lines `y = ±x` are distinct. It is a basic example of a rational singular cubic.

## Main declarations

* `WeierstrassCurve.nodalCubic`: the curve with `a₂ = 1` and all other coefficients zero.
* `WeierstrassCurve.map_nodalCubic` and `WeierstrassCurve.baseChange_nodalCubic`:
  coefficient maps and base changes preserve this curve.
* `WeierstrassCurve.nodalCubic_Δ` and `WeierstrassCurve.nodalCubic_c₄`: its invariants are `0`
  and `16` respectively.
* `WeierstrassCurve.isSingular_nodalCubic`: the origin is singular.

## References

* R. Hartshorne, *Algebraic Geometry*, Example I.4.9.1 and Exercise IV.1.8.
-/

public section

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] in
/-- **The nodal cubic** `y² = x³ + x²`, whose projective model is `Y²Z = X²(X + Z)`: the Weierstrass
curve with `a₂ = 1` and all other coefficients zero. It is singular at the origin
(`isSingular_nodalCubic`); over a field of characteristic other than two the two tangent lines
`y = ± x` there are distinct, so the singularity is a node. -/
def nodalCubic : WeierstrassCurve R where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := 0

section Coefficients

variable (R : Type*) [CommRing R]

@[simp] theorem nodalCubic_a₁ : (nodalCubic R).a₁ = 0 := (rfl)
@[simp] theorem nodalCubic_a₂ : (nodalCubic R).a₂ = 1 := (rfl)
@[simp] theorem nodalCubic_a₃ : (nodalCubic R).a₃ = 0 := (rfl)
@[simp] theorem nodalCubic_a₄ : (nodalCubic R).a₄ = 0 := (rfl)
@[simp] theorem nodalCubic_a₆ : (nodalCubic R).a₆ = 0 := (rfl)

end Coefficients

/-- The nodal cubic `y² = x³ + x²` is singular at the origin. -/
theorem isSingular_nodalCubic {R : Type*} [CommRing R] :
    (nodalCubic R).toAffine.IsSingular 0 0 := by
  simp

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A coefficient map preserves the nodal cubic. -/
@[simp]
theorem map_nodalCubic (f : R →+* S) : (nodalCubic R).map f = nodalCubic S := by
  ext <;> simp

/-- A base change preserves the nodal cubic. -/
@[simp]
theorem baseChange_nodalCubic [Algebra R S] : (nodalCubic R).baseChange S = nodalCubic S :=
  map_nodalCubic (algebraMap R S)

/-- The discriminant of the nodal cubic vanishes. -/
@[simp]
theorem nodalCubic_Δ : (nodalCubic R).Δ = 0 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- The invariant `c₄` of the nodal cubic is `16`. -/
@[simp]
theorem nodalCubic_c₄ : (nodalCubic R).c₄ = 16 := by
  norm_num [c₄, b₂, b₄]

end WeierstrassCurve
