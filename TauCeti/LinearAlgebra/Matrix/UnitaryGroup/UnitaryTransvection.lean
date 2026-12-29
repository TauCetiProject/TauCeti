/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
public import TauCeti.Algebra.Star.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Admissible unitary transvections in the unitary group of a Hermitian matrix

Let `R` be a commutative semiring with involution `star`, `A` a Hermitian matrix over `R` and
`⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y` its form. For a vector `v` and a scalar `a`, the unitary transvection
`τ_{v,a} = 1 + a • v (star v ᵥ* A) : x ↦ x + a ⟨v, x⟩ v` is
`Matrix.unitaryTransvection A (starRingEnd R) v a`. It preserves the form when the coefficient
`a + star a + a star a ⟨v, v⟩` of its isometry defect vanishes; call such a parameter `a`
admissible for `v`, and `τ_{v,a}` an admissible transvection. For isotropic `v` the admissible
parameters are those with `a + star a = 0`, giving the unitary transvections. This file bundles
the admissible transvections as elements of `Matrix.unitaryGroupOf A`; `A` need not be invertible.
The inverse of `τ_{v,a}` is `τ_{v,star a}`, by the product formula
`Matrix.unitaryTransvection_mul_unitaryTransvection_eq`.

Over a commutative ring, the parameter `a = -s⁻¹` is admissible for a unit `s` with
`s + star s = ⟨v, v⟩`, giving the quasi-reflection `x ↦ x - s⁻¹ ⟨v, x⟩ v`
(`Matrix.unitaryGroupOf.quasiReflection`), whose inverse is the quasi-reflection with parameter
`star s`. Over a field, with the convention `0⁻¹ = 0`, the parameter `-s⁻¹` is admissible for
every `s` with `s + star s = ⟨v, v⟩`, and for `s = 0` the transvection is the identity. If
`2 ≠ 0`, the choice `s = ⟨v, v⟩ / 2` gives `Matrix.unitaryGroupOf.reflection`, defined for
every vector `v`: the reflection in `v` when `⟨v, v⟩ ≠ 0`, and the identity when `v` is
isotropic.

Over a field in which `2 ≠ 0`, the transvection along `x - y` with parameter
`(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹` is admissible for every `x` and `y`
(`Matrix.unitaryGroupOf.orbitSection`). Where the denominator is nonzero it is a quasi-reflection,
and where the denominator vanishes it is the identity. When `⟨x, x⟩ = ⟨y, y⟩` and the denominator
is nonzero, it sends `y` to `x`. Its entries on the nonvanishing locus are rational functions of
the coordinates and their conjugates. For isotropic `y`, this gives smooth local sections of the
isotropic orbit over `ℝ` and `ℂ`.

## Main definitions

* `Matrix.unitaryGroupOf.unitaryTransvection`: the admissible transvection `τ_{v,a}` as an element
  of `unitaryGroupOf A`, for Hermitian `A` and admissible `a`.
* `Matrix.unitaryGroupOf.quasiReflection`: the quasi-reflection `x ↦ x - s⁻¹ ⟨v, x⟩ v` for a unit
  `s` with `s + star s = ⟨v, v⟩`, over a commutative ring.
* `Matrix.unitaryGroupOf.reflection`: when `2 ≠ 0`, the reflection in non-isotropic `v`, extended
  by the identity to isotropic `v`; in characteristic two it is always the identity.
* `Matrix.unitaryGroupOf.orbitSection`: the admissible transvection along `x - y` with parameter
  `(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹`, assuming `2 ≠ 0`; a quasi-reflection where the
  denominator is nonzero and the identity where it vanishes.

## Main results

* `Matrix.unitaryGroupOf.inv_unitaryTransvection`: the inverse of `τ_{v,a}` is `τ_{v,star a}`.
* `Matrix.unitaryGroupOf.unitaryTransvection_mulVec`: `τ_{v,a}` sends `x` to `x + a ⟨v, x⟩ v`.
* `Matrix.unitaryGroupOf.val_quasiReflection`, `Matrix.unitaryGroupOf.quasiReflection_mulVec` and
  `Matrix.unitaryGroupOf.inv_quasiReflection`: the matrix `1 - s⁻¹ v (star v ᵥ* A)` of the
  quasi-reflection, its action `x ↦ x - s⁻¹ ⟨v, x⟩ v`, and its inverse.
* `Matrix.unitaryGroupOf.reflection_mulVec_self` and
  `Matrix.unitaryGroupOf.reflection_mulVec_of_dotProduct_eq_zero`: the reflection in a
  non-isotropic `v` sends `v` to `-v` and fixes the vectors orthogonal to `v`.
* `Matrix.unitaryGroupOf.inv_reflection` and
  `Matrix.unitaryGroupOf.reflection_eq_one_of_dotProduct_self_eq_zero`: the reflection is an
  involution, and is the identity at isotropic vectors.
* `Matrix.unitaryGroupOf.isHermitian_mul_val_reflection`: `A R` is Hermitian for the reflection
  `R` in any `v`.
* `Matrix.unitaryGroupOf.val_reflection_one_mem_unitary`: for the identity Gram matrix, the
  reflection is unitary.
* `Matrix.unitaryGroupOf.reflection_one_mulVec_eq_self`,
  `Matrix.unitaryGroupOf.reflection_one_mulVec_single`: for the identity Gram matrix, the
  reflection in `v` fixes the vectors vanishing wherever `v` does not, in particular the
  coordinate vectors `e_j` with `v j = 0`.
* `Matrix.unitaryGroupOf.orbitSection_mulVec`: the orbit section sends `y` to every `x` of the
  same Hermitian norm with nonzero denominator.
* `Matrix.unitaryGroupOf.exists_mulVec_eq_of_eq_of_ne_zero`: vectors of the same nonzero
  Hermitian square are in the same isometry orbit.

## Attribution

Quasi-reflections and their use to carry one isotropic vector to another follow
`New.quasiReflection` and `New.exists_quasiReflection_mulVec_eq` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Adelic/Witt/WittTheorem.lean`; the module-level version is
`TauCeti.SignedHermitianSpace.quasiReflection`. The matrix quasi-reflection
`Matrix.unitaryGroupOf.quasiReflection` over a commutative ring, with `val_quasiReflection` and
`quasiReflection_mulVec`, is adapted from `New.quasiReflection` and `New.quasiReflection_mulVec` in
`src/Lib/Adelic/Witt/WittTheorem.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from grh-lean); here it is the admissible transvection with parameter `-s⁻¹`.
The parameter `(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹`, which keeps the transvection unitary away
from the equal-norm locus too, is particular to this file.

## References

* J. Dieudonné, *La géométrie des groupes classiques*, Ergebnisse der Mathematik 5, Springer
  (1955).
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften 270,
  Springer (1985), Chapter 7.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R] {A : Matrix n n R} {v : n → R} {a : R}

namespace unitaryGroupOf

omit [DecidableEq n] in
/-- For an isotropic vector `v` and a parameter `a` with `a + star a = 0`, the parameter `a` is
admissible for a unitary transvection along `v`. -/
theorem add_star_add_mul_eq_zero_of_isotropic (ha : a + star a = 0)
    (hv : star v ⬝ᵥ A *ᵥ v = 0) :
    a + star a + a * star a * (star v ⬝ᵥ A *ᵥ v) = 0 := by
  rw [ha, hv, mul_zero, add_zero]

/-- **The admissible transvection `τ_{v,a}` as an element of the unitary group** of a Hermitian
matrix `A`, for a parameter `a` with `a + star a + a * star a * ⟨v, v⟩ = 0`. It acts by
`x ↦ x + a ⟨v, x⟩ v` (`unitaryTransvection_mulVec`), and its inverse is `τ_{v,star a}`
(`inv_unitaryTransvection`). -/
def unitaryTransvection (hA : A.IsHermitian) (v : n → R) (a : R)
    (ha : a + star a + a * star a * (star v ⬝ᵥ A *ᵥ v) = 0) : unitaryGroupOf A :=
  ⟨Units.mkOfMulEqOne _ _
      (unitaryTransvection_mul_unitaryTransvection_star_param_eq_one_of_eq_zero ha),
    mem_unitaryGroupOf_iff.2 (star_unitaryTransvection_mul_mul_self_of_eq_zero hA ha)⟩

variable (hA : A.IsHermitian) (ha : a + star a + a * star a * (star v ⬝ᵥ A *ᵥ v) = 0)

/-- The matrix of the unitary transvection `τ_{v,a}` in the unitary group. -/
@[simp]
theorem val_unitaryTransvection :
    ((unitaryTransvection hA v a ha : GL n R) : Matrix n n R) =
      A.unitaryTransvection (starRingEnd R) v a :=
  Units.val_mkOfMulEqOne _

/-- The inverse of the unitary transvection `τ_{v,a}` is `τ_{v,star a}`. -/
@[simp]
theorem inv_unitaryTransvection :
    (unitaryTransvection hA v a ha)⁻¹ =
      unitaryTransvection hA v (star a)
        (TauCeti.add_star_add_mul_eq_zero_star ha) := by
  apply inv_eq_of_mul_eq_one_right
  apply unitaryGroupOf.ext
  simpa only [Subgroup.coe_mul, Units.val_mul, val_unitaryTransvection,
    Subgroup.coe_one, Units.val_one] using
    unitaryTransvection_mul_unitaryTransvection_star_param_eq_one_of_eq_zero ha

/-- The unitary transvection `τ_{v,a}` sends `x` to `x + a ⟨v, x⟩ v`. -/
theorem unitaryTransvection_mulVec (x : n → R) :
    ((unitaryTransvection hA v a ha : GL n R) : Matrix n n R) *ᵥ x =
      x + (a * (star v ⬝ᵥ A *ᵥ x)) • v := by
  rw [val_unitaryTransvection, Matrix.unitaryTransvection_mulVec,
    TauCeti.starRingEnd_comp_eq_star]

/-- A zero parameter gives the identity element of the unitary group. -/
@[simp]
theorem unitaryTransvection_zero (v : n → R) :
    unitaryTransvection hA v 0 (by simp) = 1 := by
  apply unitaryGroupOf.ext
  simp

/-- A zero direction gives the identity for parameters satisfying `a + star a = 0`. -/
@[simp]
theorem unitaryTransvection_zero_left (a : R) (ha : a + star a = 0) :
    unitaryTransvection hA 0 a (by simpa using ha) = 1 := by
  apply unitaryGroupOf.ext
  simp

/-- Rescaling the direction transports admissibility and multiplies the parameter by the norm
`c * star c` of the scaling factor. -/
theorem unitaryTransvection_smul (c a : R)
    (ha : a + star a + a * star a * (star (c • v) ⬝ᵥ A *ᵥ (c • v)) = 0) :
    unitaryTransvection hA (c • v) a ha =
      unitaryTransvection hA v (a * c * star c) (by
        rw [← TauCeti.starRingEnd_comp_eq_star,
          comp_smul_dotProduct_mulVec_smul, starRingEnd_apply,
          TauCeti.starRingEnd_comp_eq_star] at ha
        calc
          _ = c * star c *
              (a + star a + a * star a * (star c * c * (star v ⬝ᵥ A *ᵥ v))) := by
            simp only [star_mul, star_star]
            ring
          _ = 0 := by rw [ha, mul_zero]) := by
  apply unitaryGroupOf.ext
  simp only [val_unitaryTransvection, Matrix.unitaryTransvection_smul, starRingEnd_apply]

/-- The product of two admissible transvections along the same vector is a transvection. -/
theorem unitaryTransvection_mul_unitaryTransvection {b : R}
    (hb : b + star b + b * star b * (star v ⬝ᵥ A *ᵥ v) = 0) :
    unitaryTransvection hA v a ha * unitaryTransvection hA v b hb =
      unitaryTransvection hA v (a + b + a * b * (star v ⬝ᵥ A *ᵥ v))
        (TauCeti.add_star_add_mul_eq_zero_add_add_mul
          (hA.star_dotProduct_mulVec_comm v v) ha hb) := by
  apply unitaryGroupOf.ext
  simp only [Subgroup.coe_mul, Units.val_mul, val_unitaryTransvection,
    Matrix.unitaryTransvection_mul_unitaryTransvection_eq, TauCeti.starRingEnd_comp_eq_star]

end unitaryGroupOf

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] {A : Matrix n n R}

namespace unitaryGroupOf

omit [DecidableEq n] in
/-- For an isotropic vector `v` and a skew-adjoint parameter `a` (`star a = -a`), the parameter
`-a` is admissible for a unitary transvection along `v`. -/
theorem neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg {v : n → R} {a : R}
    (ha : star a = -a) (hv : star v ⬝ᵥ A *ᵥ v = 0) :
    -a + star (-a) + -a * star (-a) * (star v ⬝ᵥ A *ᵥ v) = 0 :=
  add_star_add_mul_eq_zero_of_isotropic (by rw [star_neg, ha, neg_neg, neg_add_cancel]) hv

omit [DecidableEq n] in
/-- For a unit `s` with `s + star s = ⟨v, v⟩`, the parameter `-s⁻¹` is admissible for a unitary
transvection along `v`: `-s⁻¹ + star (-s⁻¹) + (-s⁻¹) star (-s⁻¹) ⟨v, v⟩ = 0`. -/
theorem neg_inv_add_star_neg_inv_add_mul_eq_zero {v : n → R} {s : Rˣ}
    (hs : (s : R) + star (s : R) = star v ⬝ᵥ A *ᵥ v) :
    -↑s⁻¹ + star (-↑s⁻¹ : R) + -↑s⁻¹ * star (-↑s⁻¹ : R) * (star v ⬝ᵥ A *ᵥ v) = 0 := by
  have h := TauCeti.ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero
    (b := ((-s : Rˣ) : R)) (c := star v ⬝ᵥ A *ᵥ v)
    (by rw [Units.val_neg, star_neg, ← hs]; ring)
  rwa [Ring.inverse_unit, inv_neg, Units.val_neg] at h

/-- **The quasi-reflection** `x ↦ x - s⁻¹ ⟨v, x⟩ v` in the unitary group of a Hermitian matrix
`A`, for a unit `s` with `s + star s = ⟨v, v⟩`: the admissible transvection along `v` with
parameter `-s⁻¹` (`quasiReflection_def`). Its inverse is the quasi-reflection with parameter
`star s` (`inv_quasiReflection`). -/
def quasiReflection (hA : A.IsHermitian) (v : n → R) (s : Rˣ)
    (hs : (s : R) + star (s : R) = star v ⬝ᵥ A *ᵥ v) : unitaryGroupOf A :=
  unitaryTransvection hA v (-↑s⁻¹) (neg_inv_add_star_neg_inv_add_mul_eq_zero hs)

variable (hA : A.IsHermitian) (v : n → R) (s : Rˣ)
  (hs : (s : R) + star (s : R) = star v ⬝ᵥ A *ᵥ v)

/-- The quasi-reflection along `v` with parameter `s` is the admissible transvection along `v` with
parameter `-s⁻¹`. -/
theorem quasiReflection_def :
    quasiReflection hA v s hs =
      unitaryTransvection hA v (-↑s⁻¹) (neg_inv_add_star_neg_inv_add_mul_eq_zero hs) := by
  rw [quasiReflection]

/-- The matrix of the quasi-reflection along `v` with parameter `s` is
`1 - s⁻¹ v (star v ᵥ* A)`. -/
@[simp]
theorem val_quasiReflection :
    ((quasiReflection hA v s hs : GL n R) : Matrix n n R) =
      1 - (↑s⁻¹ : R) • vecMulVec v (star v ᵥ* A) := by
  rw [quasiReflection_def, val_unitaryTransvection, unitaryTransvection_def,
    TauCeti.starRingEnd_comp_eq_star, neg_smul, sub_eq_add_neg]

/-- The inverse of the quasi-reflection along `v` with parameter `s` is the quasi-reflection along
`v` with parameter `star s`. -/
@[simp]
theorem inv_quasiReflection :
    (quasiReflection hA v s hs)⁻¹ =
      quasiReflection hA v (star s) (by rw [Units.coe_star, star_star, add_comm, hs]) := by
  rw [quasiReflection_def, quasiReflection_def, inv_unitaryTransvection]
  congr 1
  rw [star_neg, ← Units.coe_star_inv]

/-- The quasi-reflection along `v` with parameter `s` sends `x` to `x - s⁻¹ ⟨v, x⟩ v`. -/
theorem quasiReflection_mulVec (x : n → R) :
    ((quasiReflection hA v s hs : GL n R) : Matrix n n R) *ᵥ x =
      x - ((↑s⁻¹ : R) * (star v ⬝ᵥ A *ᵥ x)) • v := by
  rw [quasiReflection_def, unitaryTransvection_mulVec, neg_mul, neg_smul, sub_eq_add_neg]

/-- The quasi-reflection along the zero vector is the identity. -/
@[simp]
theorem quasiReflection_zero (hs₀ : (s : R) + star (s : R) = star (0 : n → R) ⬝ᵥ A *ᵥ 0) :
    quasiReflection hA 0 s hs₀ = 1 := by
  apply unitaryGroupOf.ext
  simp

end unitaryGroupOf

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] {A : Matrix n n K}

namespace unitaryGroupOf

/-- **The reflection in a vector**, for a Hermitian Gram matrix `A`: the admissible transvection
`1 - (2 / ⟨v, v⟩) • v (star v ᵥ* A)` in `unitaryGroupOf A`, defined for every `v`. For
non-isotropic `v` and `2 ≠ 0`, this is the usual reflection: it sends `v` to `-v`
(`reflection_mulVec_self`) and fixes the vectors orthogonal to `v` for the form
(`reflection_mulVec_of_dotProduct_eq_zero`). For isotropic `v` it is the
identity (`reflection_eq_one_of_dotProduct_self_eq_zero`). In characteristic two it is the
identity for every `v`, including non-isotropic vectors. -/
noncomputable def reflection (hA : A.IsHermitian) (v : n → K) : unitaryGroupOf A :=
  unitaryTransvection hA v (-(2 / (star v ⬝ᵥ A *ᵥ v)))
    (TauCeti.neg_two_div_add_star_add_mul_eq_zero (hA.star_dotProduct_mulVec_comm v v))

@[simp]
theorem val_reflection (hA : A.IsHermitian) (v : n → K) :
    ((reflection hA v : GL n K) : Matrix n n K) =
      1 - (2 / (star v ⬝ᵥ A *ᵥ v)) • vecMulVec v (star v ᵥ* A) := by
  simp [reflection, Matrix.unitaryTransvection_def, TauCeti.starRingEnd_comp_eq_star,
    sub_eq_add_neg]

/-- The reflection in `v` sends `x` to `x - (2 ⟨v, x⟩ / ⟨v, v⟩) v`. -/
theorem reflection_mulVec (hA : A.IsHermitian) (v : n → K) (x : n → K) :
    ((reflection hA v : GL n K) : Matrix n n K) *ᵥ x =
      x - (2 / (star v ⬝ᵥ A *ᵥ v) * (star v ⬝ᵥ A *ᵥ x)) • v := by
  rw [reflection, unitaryTransvection_mulVec]
  simp [sub_eq_add_neg]

/-- Reflection in `v` preserves each coordinate where `v` vanishes. -/
theorem reflection_mulVec_apply_of_eq_zero (hA : A.IsHermitian) {v : n → K} {i : n}
    (hv : v i = 0) (x : n → K) :
    (((reflection hA v : GL n K) : Matrix n n K) *ᵥ x) i = x i := by
  rw [reflection_mulVec]
  simp [hv]

/-- Right multiplication by the reflection in `v` fixes each row whose support is
disjoint from that of `v`, for any Hermitian Gram matrix. -/
theorem mul_reflection_apply_of_disjoint {m : Type*} (hA : A.IsHermitian) (B : Matrix m n K)
    {v : n → K} {i : m} (h : ∀ l, v l = 0 ∨ B i l = 0) (j : n) :
    (B * ((reflection hA v : GL n K) : Matrix n n K)) i j = B i j := by
  have hv : (B *ᵥ v) i = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rcases h l with hl | hl <;> simp [hl]
  rw [val_reflection, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec]
  simp [vecMulVec_apply, hv]

/-- If `⟨v, v⟩ = 2 ⟨v, x⟩` is nonzero, reflection in `v` sends `x` to `x - v`. -/
theorem reflection_mulVec_eq_sub (hA : A.IsHermitian) {v x : n → K}
    (hv : star v ⬝ᵥ A *ᵥ v ≠ 0)
    (hvx : star v ⬝ᵥ A *ᵥ v = 2 * (star v ⬝ᵥ A *ᵥ x)) :
    ((reflection hA v : GL n K) : Matrix n n K) *ᵥ x = x - v := by
  have hcoef : 2 / (star v ⬝ᵥ A *ᵥ v) * (star v ⬝ᵥ A *ᵥ x) = 1 := by
    field_simp
    exact hvx.symm
  rw [reflection_mulVec, hcoef, one_smul]

/-- The reflection in a non-isotropic vector `v`, `⟨v, v⟩ ≠ 0`, sends `v` to `-v`. -/
theorem reflection_mulVec_self (hA : A.IsHermitian) (v : n → K)
    (hv : star v ⬝ᵥ A *ᵥ v ≠ 0) :
    ((reflection hA v : GL n K) : Matrix n n K) *ᵥ v = -v := by
  rw [reflection_mulVec]
  simp [div_mul_cancel₀ _ hv, two_smul]

/-- The reflection in `v` fixes every vector `w` orthogonal to `v` for the form. -/
theorem reflection_mulVec_of_dotProduct_eq_zero (hA : A.IsHermitian) (v : n → K)
    {w : n → K} (hw : star v ⬝ᵥ A *ᵥ w = 0) :
    ((reflection hA v : GL n K) : Matrix n n K) *ᵥ w = w := by
  rw [reflection, val_unitaryTransvection]
  exact Matrix.unitaryTransvection_mulVec_of_dotProduct_eq_zero _
    (by rwa [TauCeti.starRingEnd_comp_eq_star])

/-- The reflection in an isotropic vector is the identity. -/
@[simp]
theorem reflection_eq_one_of_dotProduct_self_eq_zero (hA : A.IsHermitian) {v : n → K}
    (hv : star v ⬝ᵥ A *ᵥ v = 0) : reflection hA v = 1 := by
  apply unitaryGroupOf.ext
  simp [hv]

/-- The reflection depends only on the line of its direction: a nonzero rescaling leaves it
unchanged. -/
theorem reflection_smul (hA : A.IsHermitian) (v : n → K) {c : K} (hc : c ≠ 0) :
    reflection hA (c • v) = reflection hA v := by
  rw [reflection, unitaryTransvection_smul]
  congr 1
  rw [← TauCeti.starRingEnd_comp_eq_star, comp_smul_dotProduct_mulVec_smul,
    starRingEnd_apply, TauCeti.starRingEnd_comp_eq_star]
  by_cases hv : star v ⬝ᵥ A *ᵥ v = 0
  · simp [hv]
  · have hsc : star c ≠ 0 := star_ne_zero.mpr hc
    field_simp

/-- The reflection in `v` is its own inverse. -/
@[simp]
theorem inv_reflection (hA : A.IsHermitian) (v : n → K) :
    (reflection hA v)⁻¹ = reflection hA v := by
  rw [reflection, inv_unitaryTransvection]
  congr 1
  rw [star_neg, star_div₀, star_ofNat, hA.star_dotProduct_mulVec_comm v v]

/-- For a Hermitian Gram matrix `A`, the product `A R` of `A` with the reflection `R` in `v` is
Hermitian. -/
theorem isHermitian_mul_val_reflection (hA : A.IsHermitian) (v : n → K) :
    (A * ((reflection hA v : GL n K) : Matrix n n K)).IsHermitian := by
  -- `(A R)ᴴ = Rᴴ A = A R⁻¹ = A R`
  have h := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (reflection hA v).property
  rw [← Subgroup.coe_inv, inv_reflection] at h
  rw [IsHermitian, conjTranspose_mul, hA.eq, ← star_eq_conjTranspose, h]

/-- For the identity Gram matrix, the matrix of a reflection is Hermitian. -/
theorem conjTranspose_val_reflection_one (v : n → K) :
    ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K)ᴴ =
      ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K) := by
  simpa only [one_mul] using (isHermitian_mul_val_reflection (isHermitian_one (α := K)) v).eq

/-- Two consecutive reflections in the same direction cancel. -/
@[simp]
theorem reflection_mul_reflection (hA : A.IsHermitian) (v : n → K) :
    reflection hA v * reflection hA v = 1 := by
  simpa only [inv_reflection] using inv_mul_cancel (reflection hA v)

/-- For the identity Gram matrix, the matrix of a reflection is unitary. -/
theorem val_reflection_one_mem_unitary (v : n → K) :
    ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K) ∈
      unitary (Matrix n n K) := by
  have h : (reflection (isHermitian_one (α := K)) v : GL n K) ∈ unitarySubgroup (GL n K) :=
    unitaryGroupOf_one (n := n) (R := K) ▸ (reflection _ v).property
  rwa [mem_unitarySubgroup_iff, Units.unitary_eq] at h

/-- For the identity Gram matrix, the reflection in `v` fixes every vector `w` that vanishes
wherever `v` does not, since such a `w` is orthogonal to `v`. -/
theorem reflection_one_mulVec_eq_self {v w : n → K} (h : ∀ i, v i = 0 ∨ w i = 0) :
    ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K) *ᵥ w = w :=
  reflection_mulVec_of_dotProduct_eq_zero _ v <| by
    rw [one_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ by rcases h i with h | h <;> simp [h]

/-- For the identity Gram matrix, the reflection in a vector `v` vanishing at `j` fixes the
multiples of the `j`-th coordinate vector. -/
theorem reflection_one_mulVec_single {v : n → K} {j : n} (hvj : v j = 0) (c : K) :
    ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K) *ᵥ Pi.single j c =
      Pi.single j c :=
  reflection_one_mulVec_eq_self fun l ↦ by
    by_cases hl : l = j
    · exact Or.inl (hl ▸ hvj)
    · exact Or.inr (by simp [hl])

/-- Right multiplication by the standard reflection in `v` preserves column `j` if `v j = 0`. -/
theorem mul_reflection_one_apply_of_eq_zero {m : Type*} (B : Matrix m n K) {v : n → K}
    {j : n} (hv : v j = 0) (i : m) :
    (B * ((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K)) i j = B i j := by
  apply star_injective
  rw [← conjTranspose_apply, ← conjTranspose_apply B, conjTranspose_mul,
    conjTranspose_val_reflection_one]
  rw [← col_apply (_ * _) i j, col_mul_eq_mulVec_col, reflection_mulVec_apply_of_eq_zero _ hv,
    col_apply]

/-- The standard reflection in `v` fixes a column whose support is disjoint from that of `v`. -/
theorem reflection_one_mul_apply_of_disjoint {m : Type*} (B : Matrix n m K) {v : n → K}
    {j : m} (h : ∀ l, v l = 0 ∨ B l j = 0) (i : n) :
    (((reflection (isHermitian_one (α := K)) v : GL n K) : Matrix n n K) * B) i j = B i j := by
  have hc : ∀ l, v l = 0 ∨ Bᴴ j l = 0 := fun l ↦
    (h l).imp_right fun hl ↦ by simp [hl]
  apply star_injective
  rw [← conjTranspose_apply, ← conjTranspose_apply B, conjTranspose_mul,
    conjTranspose_val_reflection_one]
  exact mul_reflection_apply_of_disjoint isHermitian_one Bᴴ hc i

/-- In characteristic two every bundled reflection is the identity. -/
@[simp]
theorem reflection_eq_one_of_char_two [CharP K 2] (hA : A.IsHermitian) (v : n → K) :
    reflection hA v = 1 := by
  apply unitaryGroupOf.ext
  simp [CharTwo.two_eq_zero]

end unitaryGroupOf

end Field

section NeZeroTwo

variable {K : Type*} [Field K] [StarRing K] [NeZero (2 : K)] {A : Matrix n n K} {y : n → K}

omit [DecidableEq n] in
/-- For Hermitian `A` and `2 ≠ 0`, the parameter
`(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹` is admissible for `x - y`. -/
private theorem orbitSection_param_admissible (hA : A.IsHermitian)
    (y x : n → K) :
    (star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2)⁻¹ +
      star (star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2)⁻¹ +
      (star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2)⁻¹ *
        star (star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2)⁻¹ *
        (star (x - y) ⬝ᵥ A *ᵥ (x - y)) = 0 := by
  set b := star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2 with hb_def
  -- The scalar `b` satisfies `b + star b + ⟨x - y, x - y⟩ = 0`, so its inverse is admissible.
  have hb : b + star b + star (x - y) ⬝ᵥ A *ᵥ (x - y) = 0 := by
    have hsb : star b = star y ⬝ᵥ A *ᵥ x - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2 := by
      simp [hb_def, hA.star_dotProduct_mulVec_comm x x,
        hA.star_dotProduct_mulVec_comm x y, hA.star_dotProduct_mulVec_comm y y]
    have hc : star (x - y) ⬝ᵥ A *ᵥ (x - y) =
        star x ⬝ᵥ A *ᵥ x - star x ⬝ᵥ A *ᵥ y - star y ⬝ᵥ A *ᵥ x +
          star y ⬝ᵥ A *ᵥ y := by
      simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
      ring
    rw [hsb, hc, hb_def]
    field_simp
    ring
  simpa only [Ring.inverse_eq_inv] using
    TauCeti.ringInverse_add_star_ringInverse_add_mul_eq_zero_of_add_star_add_eq_zero hb

namespace unitaryGroupOf

/-- **A section of an equal-norm orbit by admissible transvections.** For Hermitian `A` and
`2 ≠ 0`, the transvection along `x - y` with parameter
`(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹` belongs to `unitaryGroupOf A` for every `x` and `y`.
It is a quasi-reflection where the denominator is nonzero, and the identity where it vanishes
(`orbitSection_eq_one_of_denominator_eq_zero`). When `⟨x, x⟩ = ⟨y, y⟩` and the denominator is
nonzero, it sends `y` to `x` (`orbitSection_mulVec`). -/
noncomputable def orbitSection (hA : A.IsHermitian) (y x : n → K) :
    unitaryGroupOf A :=
  unitaryTransvection hA (x - y) _
    (orbitSection_param_admissible hA y x)

/-- The matrix of the orbit section at `x` is the unitary transvection along `x - y` with parameter
`(⟨x, y⟩ - (⟨x, x⟩ + ⟨y, y⟩) / 2)⁻¹`. -/
@[simp]
theorem val_orbitSection (hA : A.IsHermitian) (y x : n → K) :
    ((orbitSection hA y x : GL n K) : Matrix n n K) =
      A.unitaryTransvection (starRingEnd K) (x - y)
        (star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2)⁻¹ := by
  unfold orbitSection
  exact val_unitaryTransvection _ _

/-- The total orbit section is the identity where its denominator vanishes. -/
@[simp]
theorem orbitSection_eq_one_of_denominator_eq_zero (hA : A.IsHermitian)
    {y x : n → K}
    (hx : star x ⬝ᵥ A *ᵥ y - (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2 = 0) :
    orbitSection hA y x = 1 := by
  apply unitaryGroupOf.ext
  simp [hx]

/-- **The orbit section carries `y` to `x`** when their Hermitian norms agree and its denominator
is nonzero. -/
theorem orbitSection_mulVec (hA : A.IsHermitian) {y x : n → K}
    (hx : star x ⬝ᵥ A *ᵥ x = star y ⬝ᵥ A *ᵥ y)
    (hxy : star x ⬝ᵥ A *ᵥ y -
      (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2 ≠ 0) :
    ((orbitSection hA y x : GL n K) : Matrix n n K) *ᵥ y = x := by
  rw [val_orbitSection]
  apply Matrix.unitaryTransvection_sub_mulVec_eq
  have hhalf : (star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ A *ᵥ y) / 2 =
      star y ⬝ᵥ A *ᵥ y := by rw [hx, ← two_mul, mul_div_cancel_left₀ _ (NeZero.ne 2)]
  simpa only [TauCeti.starRingEnd_comp_eq_star, star_sub, sub_dotProduct, hhalf] using
    inv_mul_cancel₀ hxy

/-- A Hermitian isometry carries `y` to `x` when their Hermitian squares are equal and nonzero.
No nonsingularity of the entire Hermitian form is needed. -/
theorem exists_mulVec_eq_of_eq_of_ne_zero (hA : A.IsHermitian) {x y : n → K}
    (hxy : star x ⬝ᵥ A *ᵥ x = star y ⬝ᵥ A *ᵥ y) (hy : star y ⬝ᵥ A *ᵥ y ≠ 0) :
    ∃ u : unitaryGroupOf A, ((u : GL n K) : Matrix n n K) *ᵥ y = x := by
  have hs : (star y ⬝ᵥ A *ᵥ y + star y ⬝ᵥ A *ᵥ y) / 2 = star y ⬝ᵥ A *ᵥ y := by
    rw [← two_mul, mul_div_cancel_left₀ _ (NeZero.ne 2)]
  by_cases h : star x ⬝ᵥ A *ᵥ y = star y ⬝ᵥ A *ᵥ y
  · have hneg : star (-x) ⬝ᵥ A *ᵥ (-x) = star y ⬝ᵥ A *ᵥ y := by
      simpa only [star_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] using hxy
    have hn : star (-x) ⬝ᵥ A *ᵥ y -
        (star (-x) ⬝ᵥ A *ᵥ (-x) + star y ⬝ᵥ A *ᵥ y) / 2 ≠ 0 := by
      rw [hneg, hs, star_neg, neg_dotProduct, h]
      have he : - (star y ⬝ᵥ A *ᵥ y) - (star y ⬝ᵥ A *ᵥ y) =
          -(2 * (star y ⬝ᵥ A *ᵥ y)) := by ring
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero (NeZero.ne _) hy)
    refine ⟨reflection hA x * orbitSection hA y (-x), ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, orbitSection_mulVec hA hneg hn,
      mulVec_neg, reflection_mulVec_self hA x (hxy.trans_ne hy), neg_neg]
  · exact ⟨orbitSection hA y x, orbitSection_mulVec hA hxy (by rwa [hxy, hs, sub_ne_zero])⟩

end unitaryGroupOf

end NeZeroTwo

end Matrix
