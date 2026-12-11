/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.Unitriangular
public import TauCeti.Algebra.Lie.G2.ShortRoot.SpecialIsogeny
import Mathlib.Tactic.ReduceModChar

/-!
# The special isogeny on unitriangular automorphisms of the type-G₂ cross product

In characteristic three the special isogeny `Matrix.g2SpecialIsogeny` of type `G₂` carries the
six-parameter normal form `TauCeti.G2ShortRoot.crossUnipotentMatrix` of the upper-unitriangular
automorphisms of the seven-dimensional cross product to another normal form, whose parameters are
explicit polynomials in the original ones. This file records those polynomials and solves the
resulting twisted fixed-point equation.

Let `φ` be an endomorphism of a commutative ring of characteristic three, and write
`ψ t = (φ t) ^ 3`. The twisted map sends a matrix `g` to the special isogeny of the entrywise image
of `g` under `φ`. For the Ree groups `²G₂(3^(2m+1))` the endomorphism `φ` is the `3^m`-power map,
the twisted map is the Steinberg endomorphism, and `ψ` is the `3^(m+1)`-power map, so that
`φ (ψ t) = t` exactly when `t` lies in the field with `3^(2m+1)` elements. On parameters with
`φ (ψ t) = t` the normal forms fixed by the twisted map are exactly the matrices
`TauCeti.G2ShortRoot.reeUnipotentMatrix φ x y z`, and these multiply by the rule

```text
(x, y, z) (x', y', z') = (x + x', y + y' + x ψ(x'), z + z' + x x' ψ(x') - x y' + y x').
```

This is the coordinate form of the unipotent subgroup of the Ree groups, a group structure on the
set of triples of field elements. Up to a change of coordinates it is the multiplication rule of
the twisted root subgroup of type `G₂` in Carter, §13.6.

## Main definitions

* `TauCeti.G2ShortRoot.reeUnipotentMatrix`: the three-parameter normal form. In characteristic
  three it is fixed by the twisted special isogeny when its parameters satisfy
  `φ (φ t) ^ 3 = t` (`TauCeti.G2ShortRoot.g2SpecialIsogeny_map_reeUnipotentMatrix`).

## Main results

* `TauCeti.G2ShortRoot.g2SpecialIsogeny_crossUnipotentMatrix`: the special isogeny of a normal
  form.
* `TauCeti.G2ShortRoot.g2SpecialIsogeny_map_reeUnipotentMatrix`: in characteristic three, the
  three-parameter matrices whose parameters satisfy `φ (φ t) ^ 3 = t` are fixed by the twisted
  special isogeny.
* `TauCeti.G2ShortRoot.eq_reeUnipotentMatrix_of_g2SpecialIsogeny_map_eq`: conversely, every
  normal form fixed by the twisted special isogeny is one of them.
* `TauCeti.G2ShortRoot.reeUnipotentMatrix_mul_reeUnipotentMatrix` and
  `TauCeti.G2ShortRoot.reeUnipotentMatrix_mul_reeUnipotentMatrix_eq_one`: the group law and the
  inverse.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§12.4 and 13.6.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432--462.
-/

public section

open Matrix

namespace TauCeti.G2ShortRoot

variable {R : Type*} [CommRing R]

/-- **The special isogeny of a normal form.** In characteristic three the special isogeny carries
the six-parameter upper-unitriangular normal form to the normal form of explicit polynomials in
its parameters. The first two parameters are exchanged, the first one being cubed. -/
theorem g2SpecialIsogeny_crossUnipotentMatrix [CharP R 3] (a b c d e f : R) :
    g2SpecialIsogeny (crossUnipotentMatrix a b c d e f) =
      crossUnipotentMatrix b (a ^ 3) (a ^ 3 * b - a ^ 2 * c - a * d - e)
        (a ^ 2 * b * c + a * b * d - a * c ^ 2 + b * e + c * d + f)
        (a * b * c ^ 2 - b * c * d - b * f - c ^ 3)
        (-a ^ 3 * b * f + a ^ 2 * b * c * e - a ^ 2 * b * d ^ 2 + a ^ 2 * c * f + a * b * d * e -
          a * c ^ 2 * e + a * c * d ^ 2 + a * d * f - b * e ^ 2 + c * d * e + d ^ 3 + e * f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> refine sub_eq_zero.mp ?_ <;>
    simp [crossUnipotentMatrix_def, pairMinor_eq] <;> ring_nf <;> reduce_mod_char!

/-- The three-parameter upper-unitriangular matrix attached to a ring endomorphism `φ`. It is the
six-parameter normal form whose parameters at `(0,1)`, `(0,2)` and `(3,6)` are `x`, `y` and `z`
and whose other three parameters are, with `ψ t = (φ t) ^ 3`, the elements `ψ x`,
`ψ x * x ^ 3 - ψ y - x ^ 2 * y - x * z` and
`-(ψ x ^ 2 * x ^ 3) + ψ x * ψ y + ψ z + x * y ^ 2 - y * z`.

In characteristic three, when `x`, `y` and `z` satisfy `φ (φ t) ^ 3 = t`, this matrix is fixed by
the special isogeny twisted by `φ` (`TauCeti.G2ShortRoot.g2SpecialIsogeny_map_reeUnipotentMatrix`).
Conversely, every fixed six-parameter normal form has this shape
(`TauCeti.G2ShortRoot.eq_reeUnipotentMatrix_of_g2SpecialIsogeny_map_eq`). -/
def reeUnipotentMatrix (φ : R →+* R) (x y z : R) : Matrix (Fin 7) (Fin 7) R :=
  crossUnipotentMatrix x (φ x ^ 3) y z (φ x ^ 3 * x ^ 3 - φ y ^ 3 - x ^ 2 * y - x * z)
    (-((φ x ^ 3) ^ 2 * x ^ 3) + φ x ^ 3 * φ y ^ 3 + φ z ^ 3 + x * y ^ 2 - y * z)

/-- The three-parameter matrix as a six-parameter normal form. -/
theorem reeUnipotentMatrix_def (φ : R →+* R) (x y z : R) :
    reeUnipotentMatrix φ x y z =
      crossUnipotentMatrix x (φ x ^ 3) y z (φ x ^ 3 * x ^ 3 - φ y ^ 3 - x ^ 2 * y - x * z)
        (-((φ x ^ 3) ^ 2 * x ^ 3) + φ x ^ 3 * φ y ^ 3 + φ z ^ 3 + x * y ^ 2 - y * z) := (rfl)

/-- The entry at `(0,1)` of the three-parameter matrix is its first parameter. -/
@[simp] theorem reeUnipotentMatrix_zero_one (φ : R →+* R) (x y z : R) :
    reeUnipotentMatrix φ x y z 0 1 = x := by
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_zero_one]

/-- The entry at `(1,2)` of the three-parameter matrix is `(φ x) ^ 3`. -/
@[simp] theorem reeUnipotentMatrix_one_two (φ : R →+* R) (x y z : R) :
    reeUnipotentMatrix φ x y z 1 2 = φ x ^ 3 := by
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_one_two]

/-- The entry at `(0,2)` of the three-parameter matrix is its second parameter. -/
@[simp] theorem reeUnipotentMatrix_zero_two (φ : R →+* R) (x y z : R) :
    reeUnipotentMatrix φ x y z 0 2 = y := by
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_zero_two]

/-- The entry at `(3,6)` of the three-parameter matrix is its third parameter. -/
@[simp] theorem reeUnipotentMatrix_three_six (φ : R →+* R) (x y z : R) :
    reeUnipotentMatrix φ x y z 3 6 = z := by
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_three_six]

/-- Every parameter triple gives an upper-unitriangular matrix. -/
@[simp]
theorem isUpperUnitriangular_reeUnipotentMatrix (φ : R →+* R) (x y z : R) :
    (reeUnipotentMatrix φ x y z).IsUpperUnitriangular := by
  rw [reeUnipotentMatrix_def]
  exact isUpperUnitriangular_crossUnipotentMatrix _ _ _ _ _ _

/-- Every parameter triple gives a matrix preserving the cross product. -/
@[simp]
theorem preservesG2Cross_reeUnipotentMatrix (φ : R →+* R) (x y z : R) :
    PreservesG2Cross (reeUnipotentMatrix φ x y z) := by
  rw [reeUnipotentMatrix_def]
  exact preservesG2Cross_crossUnipotentMatrix _ _ _ _ _ _

/-- The three parameters are determined by the matrix. -/
@[simp]
theorem reeUnipotentMatrix_inj (φ : R →+* R) {x y z x' y' z' : R} :
    reeUnipotentMatrix φ x y z = reeUnipotentMatrix φ x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [reeUnipotentMatrix_def, reeUnipotentMatrix_def, crossUnipotentMatrix_inj] at h
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The three-parameter matrix with all parameters zero is the identity matrix. -/
@[simp]
theorem reeUnipotentMatrix_zero (φ : R →+* R) : reeUnipotentMatrix φ 0 0 0 = 1 := by
  simp [reeUnipotentMatrix_def]

/-- A three-parameter matrix is the identity matrix exactly when its parameters vanish. -/
@[simp]
theorem reeUnipotentMatrix_eq_one_iff (φ : R →+* R) {x y z : R} :
    reeUnipotentMatrix φ x y z = 1 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [← reeUnipotentMatrix_zero φ, reeUnipotentMatrix_inj]

/-- **The three-parameter matrices are fixed by the twisted special isogeny.** Let `φ` be an
endomorphism of a ring of characteristic three. When the parameters satisfy `φ (φ t) ^ 3 = t`,
applying `φ` entrywise and then the special isogeny fixes `reeUnipotentMatrix φ x y z`. -/
theorem g2SpecialIsogeny_map_reeUnipotentMatrix [CharP R 3] (φ : R →+* R) {x y z : R}
    (hx : φ (φ x) ^ 3 = x) (hy : φ (φ y) ^ 3 = y) (hz : φ (φ z) ^ 3 = z) :
    g2SpecialIsogeny ((reeUnipotentMatrix φ x y z).map φ) = reeUnipotentMatrix φ x y z := by
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_map, g2SpecialIsogeny_crossUnipotentMatrix,
    crossUnipotentMatrix_inj]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, hx, hy, hz]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
  all_goals rw [← sub_eq_zero]; ring_nf
  reduce_mod_char!

/-- **A normal form fixed by the twisted special isogeny is a three-parameter matrix.** Let `φ` be
an endomorphism of a ring of characteristic three. If applying `φ` entrywise and then the special
isogeny fixes a six-parameter normal form, then the normal form is `reeUnipotentMatrix φ a c d`. -/
theorem eq_reeUnipotentMatrix_of_g2SpecialIsogeny_map_eq [CharP R 3] (φ : R →+* R)
    {a b c d e f : R}
    (h : g2SpecialIsogeny ((crossUnipotentMatrix a b c d e f).map φ) =
      crossUnipotentMatrix a b c d e f) :
    crossUnipotentMatrix a b c d e f = reeUnipotentMatrix φ a c d := by
  rw [crossUnipotentMatrix_map, g2SpecialIsogeny_crossUnipotentMatrix,
    crossUnipotentMatrix_inj] at h
  obtain ⟨hba, hab, h3, h4, h5, h6⟩ := h
  rw [hba] at h3 h4 h5 h6
  -- The equations for the third and fourth parameters give the images of `e` and `f` under `φ`.
  have hφe : φ e = φ a ^ 3 * a - φ a ^ 2 * φ c - φ a * φ d - c := by linear_combination -h3
  have hφf : φ f = d - φ a ^ 3 * a ^ 2 + a * c - φ c * φ d + φ a * φ c ^ 2 := by
    linear_combination h4 + a * h3
  rw [reeUnipotentMatrix_def, crossUnipotentMatrix_inj]
  refine ⟨rfl, hab.symm, rfl, rfl, ?_, ?_⟩
  · linear_combination -h5 - a * h4 - a ^ 2 * h3
  · rw [← h6, hφe, hφf, ← sub_eq_zero]
    ring_nf
    reduce_mod_char!

/-- **The group law of the three-parameter matrices.** Let `φ` be an endomorphism of a ring of
characteristic three and write `ψ t = (φ t) ^ 3`. When `φ (ψ x') = x'`, the product of the matrices
with parameters `(x, y, z)` and `(x', y', z')` is the matrix with parameters
`(x + x', y + y' + x * ψ x', z + z' + x * x' * ψ x' - x * y' + y * x')`. -/
theorem reeUnipotentMatrix_mul_reeUnipotentMatrix [CharP R 3] (φ : R →+* R) (x y z : R) {x' : R}
    (hx' : φ (φ x') ^ 3 = x') (y' z' : R) :
    reeUnipotentMatrix φ x y z * reeUnipotentMatrix φ x' y' z' =
      reeUnipotentMatrix φ (x + x') (y + y' + x * φ x' ^ 3)
        (z + z' + x * x' * φ x' ^ 3 - x * y' + y * x') := by
  simp only [reeUnipotentMatrix_def, crossUnipotentMatrix_mul_crossUnipotentMatrix,
    crossUnipotentMatrix_inj, map_add, map_sub, map_mul, map_pow, hx']
  refine ⟨trivial, ?_, trivial, trivial, ?_, ?_⟩
  all_goals rw [← sub_eq_zero]; ring_nf
  all_goals reduce_mod_char!

/-- A three-parameter matrix has an explicit right inverse of the same form: with
`ψ t = (φ t) ^ 3` and `φ (ψ x) = x`, the inverse of the matrix with parameters `(x, y, z)` has
parameters `(-x, x * ψ x - y, -z)`. -/
theorem reeUnipotentMatrix_mul_reeUnipotentMatrix_eq_one [CharP R 3] (φ : R →+* R) {x : R}
    (hx : φ (φ x) ^ 3 = x) (y z : R) :
    reeUnipotentMatrix φ x y z * reeUnipotentMatrix φ (-x) (x * φ x ^ 3 - y) (-z) = 1 := by
  have hx' : φ (φ (-x)) ^ 3 = -x := by
    rw [map_neg, map_neg, Odd.neg_pow (by decide), hx]
  rw [reeUnipotentMatrix_mul_reeUnipotentMatrix φ x y z hx', ← reeUnipotentMatrix_zero φ,
    reeUnipotentMatrix_inj]
  refine ⟨by ring, ?_, ?_⟩ <;> rw [map_neg] <;> ring

end TauCeti.G2ShortRoot
