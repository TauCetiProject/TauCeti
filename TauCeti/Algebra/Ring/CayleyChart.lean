/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.NoncommRing

/-!
# The Cayley chart on square roots of `-1`

Let `j` be an element of a ring `A` with `j * j = -1` and in which `2` is a unit. In the ring of
endomorphisms of a real vector space, or of a vector bundle, such a `j` is a complex structure,
and the other complex structures near `j` are parametrized by the endomorphisms anticommuting with
`j` (the `j`-antilinear ones): an antilinear `η` with `1 + η` invertible gives the complex
structure

`cayleyParam j η = (1 + η)⁻¹ * j * (1 + η)`,

and every square root `J` of `-1` with `j + J` invertible arises in this way from exactly one such
`η`, namely its Cayley coordinate

`cayleyCoord j J = (j - J) * (j + J)⁻¹`.

For endomorphism fields of a surface, `cayleyParam` is the formula by which Robbin and Salamon
parametrize local slices of the space of complex structures. On the sets above the two maps can be
rewritten as `j * (1 + η) * (1 - η)⁻¹` and `-(1 + j * J) * (1 - j * J)⁻¹`: they are the inverse
Cayley transform and the Cayley transform of linear complex structures, which
`TauCeti.SymplecticForm.Compatible.cayleyEquiv` restricts to the complex structures tamed by a
symplectic form on a finite-dimensional vector space. Here the algebra is done in an arbitrary
ring, so that it applies verbatim to pointwise endomorphisms and to Banach algebras of
endomorphism fields. The inverses are `Ring.inverse`.

## Main definitions

* `TauCeti.cayleyParam j η`: the square root `(1 + η)⁻¹ * j * (1 + η)` of `-1`.
* `TauCeti.cayleyCoord j J`: the Cayley coordinate `(j - J) * (j + J)⁻¹` of `J` relative to `j`.
* `TauCeti.cayleyEquiv`: for `j * j = -1` and `2` a unit, the bijection `cayleyParam j` from the
  `j`-antilinear `η` with `1 + η` invertible onto the square roots `J` of `-1` with `j + J`
  invertible, with inverse `cayleyCoord j`.

At the base point `1`, the same coordinate is the Cayley transform `(1 - x)(1 + x)⁻¹`.
It is an involution on the elements with `1 + x` invertible when `2` is a unit
(`TauCeti.cayleyCoord_one_cayleyCoord_one`). This ring-level API also applies to matrices and
provides the algebra behind Cayley charts of unitary groups.

## Main results

* `TauCeti.cayleyParam_mul_self`: `cayleyParam j η` is a square root of `-1`.
* `TauCeti.cayleyParam_eq_iff`, `TauCeti.cayleyCoord_eq_iff`: the defining equations
  `j * (1 + η) = (1 + η) * J` and `j - J = η * (j + J)`; `TauCeti.cayleyParam_mul_inverse`: the
  conjugation identity `cayleyParam j η * (1 + η)⁻¹ = (1 + η)⁻¹ * j`.
* `TauCeti.one_add_mul_add_cayleyParam`, `TauCeti.one_add_cayleyCoord_mul_add`: the identities
  `(1 + η) * (j + cayleyParam j η) = 2 * j` and `(1 + cayleyCoord j J) * (j + J) = 2 * j`, which
  make the two invertibility conditions correspond; `TauCeti.add_mul_cayleyCoord`: the identity
  `(J + j) * cayleyCoord j J = J - j` for `J * J = j * j`.
* `TauCeti.cayleyCoord_mul_eq_neg_mul`: the Cayley coordinate of a square root of `-1` is
  `j`-antilinear.
* `TauCeti.cayleyCoord_cayleyParam`, `TauCeti.cayleyParam_cayleyCoord`: the two maps are mutually
  inverse.
* `TauCeti.cayleyParam_eq_mul_mul_inverse`: on the `j`-antilinear `η` the parametrization is the
  inverse Cayley transform `j * (1 + η) * (1 - η)⁻¹`.
* `TauCeti.isUnit_add_iff_isUnit_one_sub_mul`: `j + J` is invertible exactly when `1 - j * J` is.
* `TauCeti.map_cayleyParam`, `TauCeti.map_cayleyCoord`: both maps commute with ring isomorphisms,
  such as reading fibre endomorphisms in a trivialization.
* `TauCeti.cayleyCoord_one_eq_mul_geom_sum`: for nilpotent `x` with `x ^ n = 0`, the Cayley
  coordinate `cayleyCoord 1 x` is the polynomial `(1 - x) * ∑_{i < n} (-x) ^ i`.
* `TauCeti.map_cayleyCoord_of_isUnit`: when `j + J` is invertible, `cayleyCoord j J` commutes with
  all ring homomorphisms.
* `TauCeti.cayleyCoord_apply_add_apply`, `TauCeti.cayleyCoord_one_apply_add_apply`: for module
  endomorphisms, the Cayley coordinate sends `(j + J) u` to `(j - J) u`, and at the base point `1`
  sends `u + h u` to `u - h u`.

## References

* J. W. Robbin and D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. **8** (2006), 611–699, §7 (local slices of the space of complex structures).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, §2.5 (the Cayley transform of linear complex structures).
-/

public section

noncomputable section

namespace TauCeti

variable {A : Type*} [Ring A] {j η J : A}

/-- The **Cayley parametrization** `(1 + η)⁻¹ * j * (1 + η)` of the square roots of `-1` near `j`,
with `Ring.inverse` as inverse. For `j * j = -1` and `1 + η` invertible it is again a square root
of `-1` (`cayleyParam_mul_self`); on the `j`-antilinear `η` it inverts the Cayley coordinate
`cayleyCoord j` (`cayleyEquiv`). -/
def cayleyParam (j η : A) : A :=
  Ring.inverse (1 + η) * j * (1 + η)

/-- The defining formula of `cayleyParam`. -/
lemma cayleyParam_def (j η : A) : cayleyParam j η = Ring.inverse (1 + η) * j * (1 + η) := (rfl)

/-- The **Cayley coordinate** `(j - J) * (j + J)⁻¹` of `J` relative to `j`, with `Ring.inverse` as
inverse. For square roots `j`, `J` of `-1` it anticommutes with `j` (`cayleyCoord_mul_eq_neg_mul`),
and when `j + J` is invertible `cayleyParam j` recovers `J` from it (`cayleyParam_cayleyCoord`). -/
def cayleyCoord (j J : A) : A :=
  (j - J) * Ring.inverse (j + J)

/-- The defining formula of `cayleyCoord`. -/
lemma cayleyCoord_def (j J : A) : cayleyCoord j J = (j - J) * Ring.inverse (j + J) := (rfl)

/-- The defining formula of `cayleyParam j`, as a function of `η`. -/
lemma cayleyParam_eq_fun (j : A) : cayleyParam j = fun η ↦ Ring.inverse (1 + η) * j * (1 + η) :=
  (rfl)

/-- The defining formula of `cayleyCoord j`, as a function of `J`. -/
lemma cayleyCoord_eq_fun (j : A) : cayleyCoord j = fun J ↦ (j - J) * Ring.inverse (j + J) :=
  (rfl)

/-- The parametrization sends `0` to `j`. -/
@[simp]
lemma cayleyParam_zero (j : A) : cayleyParam j 0 = j := by
  simp [cayleyParam_def]

/-- The Cayley coordinate of `j` relative to itself is `0`. -/
@[simp]
lemma cayleyCoord_self (j : A) : cayleyCoord j j = 0 := by
  simp [cayleyCoord_def]

/-- `cayleyParam j η = J` exactly when `j * (1 + η) = (1 + η) * J`, for `1 + η` invertible. -/
lemma cayleyParam_eq_iff (hη : IsUnit (1 + η)) :
    cayleyParam j η = J ↔ j * (1 + η) = (1 + η) * J := by
  obtain ⟨u, hu⟩ := hη
  rw [cayleyParam_def, ← hu, Ring.inverse_unit, mul_assoc, Units.inv_mul_eq_iff_eq_mul]

/-- `cayleyCoord j J = η` exactly when `j - J = η * (j + J)`, for `j + J` invertible. -/
lemma cayleyCoord_eq_iff (hJ : IsUnit (j + J)) :
    cayleyCoord j J = η ↔ j - J = η * (j + J) := by
  obtain ⟨u, hu⟩ := hJ
  rw [cayleyCoord_def, ← hu, Ring.inverse_unit, Units.mul_inv_eq_iff_eq_mul]

/-- The Cayley coordinate of `J` relative to `j` vanishes exactly when `J = j`, for `j + J`
invertible. -/
lemma cayleyCoord_eq_zero_iff (hJ : IsUnit (j + J)) : cayleyCoord j J = 0 ↔ J = j := by
  rw [cayleyCoord_eq_iff hJ, zero_mul, sub_eq_zero, eq_comm]

/-- The parametrization conjugates `j` by `1 + η`: `(1 + η) * cayleyParam j η = j * (1 + η)`. -/
lemma one_add_mul_cayleyParam (hη : IsUnit (1 + η)) :
    (1 + η) * cayleyParam j η = j * (1 + η) :=
  ((cayleyParam_eq_iff hη).1 rfl).symm

variable (j) in
/-- The Cayley parametrization is `0` where `1 + η` is not invertible. -/
lemma cayleyParam_of_not_isUnit (hη : ¬IsUnit (1 + η)) : cayleyParam j η = 0 := by
  simp [cayleyParam_def, Ring.inverse_non_unit _ hη]

/-- The Cayley coordinate vanishes when its denominator is not a unit. -/
lemma cayleyCoord_of_not_isUnit (hJ : ¬IsUnit (j + J)) : cayleyCoord j J = 0 := by
  simp [cayleyCoord_def, Ring.inverse_non_unit _ hJ]

variable (j η) in
/-- The parametrization conjugates `j` by `1 + η`:
`cayleyParam j η * (1 + η)⁻¹ = (1 + η)⁻¹ * j`. When `1 + η` is not invertible, both sides are
`0`. -/
lemma cayleyParam_mul_inverse :
    cayleyParam j η * Ring.inverse (1 + η) = Ring.inverse (1 + η) * j := by
  by_cases hη : IsUnit (1 + η)
  · rw [cayleyParam_def, mul_assoc, Ring.mul_inverse_cancel _ hη, mul_one]
  · simp [Ring.inverse_non_unit _ hη]

/-- **The Cayley parametrization gives square roots of `-1`.** -/
theorem cayleyParam_mul_self (hj : j * j = -1) (hη : IsUnit (1 + η)) :
    cayleyParam j η * cayleyParam j η = -1 := by
  obtain ⟨u, hu⟩ := hη
  rw [cayleyParam_def, ← hu, Ring.inverse_unit]
  simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc j j, hj, neg_one_mul, mul_neg, Units.inv_mul]

/-- For `j`-antilinear `η`, the sum `j + cayleyParam j η` is `2 * j` up to the factor `1 + η`. -/
lemma one_add_mul_add_cayleyParam (hη' : η * j = -(j * η)) (hη : IsUnit (1 + η)) :
    (1 + η) * (j + cayleyParam j η) = 2 * j := by
  rw [mul_add, one_add_mul_cayleyParam hη, add_mul, one_mul, mul_add, mul_one, hη']
  noncomm_ring

/-- For a square root `j` of `-1` in a ring in which `2` is a unit, `2 * j` is a unit. -/
lemma isUnit_two_mul_of_mul_self_eq_neg_one (h2 : IsUnit (2 : A)) (hj : j * j = -1) :
    IsUnit (2 * j) :=
  h2.mul (isUnit_mul_self_iff.mp (hj.symm ▸ isUnit_neg_one))

/-- For a square root `j` of `-1` in a ring in which `2` is a unit, and `j`-antilinear `η`, the
sum `j + cayleyParam j η` is invertible. When `1 + η` is not invertible, the sum is `j`. -/
lemma isUnit_add_cayleyParam (h2 : IsUnit (2 : A)) (hj : j * j = -1)
    (hη' : η * j = -(j * η)) : IsUnit (j + cayleyParam j η) := by
  by_cases hη : IsUnit (1 + η)
  swap
  · simpa [cayleyParam_of_not_isUnit j hη] using
      isUnit_mul_self_iff.mp (hj.symm ▸ isUnit_neg_one)
  have h := one_add_mul_add_cayleyParam hη' hη
  obtain ⟨u, hu⟩ := hη
  rw [← hu] at h
  exact (Units.isUnit_units_mul u _).1
    (by rw [h]; exact isUnit_two_mul_of_mul_self_eq_neg_one h2 hj)

/-- For `j + J` invertible, `1 + cayleyCoord j J` is `2 * j` up to the factor `j + J`. -/
lemma one_add_cayleyCoord_mul_add (hJ : IsUnit (j + J)) :
    (1 + cayleyCoord j J) * (j + J) = 2 * j := by
  obtain ⟨u, hu⟩ := hJ
  rw [add_mul, cayleyCoord_def, ← hu, Ring.inverse_unit, Units.inv_mul_cancel_right, hu]
  noncomm_ring

/-- Multiplying the Cayley coordinate by its denominator recovers its numerator:
`cayleyCoord j J * (j + J) = j - J` for `j + J` invertible. -/
lemma cayleyCoord_mul_add (hJ : IsUnit (j + J)) : cayleyCoord j J * (j + J) = j - J :=
  ((cayleyCoord_eq_iff hJ).1 rfl).symm

/-- For `j + J` invertible, `1 + cayleyCoord j J = 2 * j * (j + J)⁻¹`. -/
lemma one_add_cayleyCoord (hJ : IsUnit (j + J)) :
    1 + cayleyCoord j J = 2 * j * Ring.inverse (j + J) := by
  rw [← one_add_cayleyCoord_mul_add hJ, mul_assoc, Ring.mul_inverse_cancel _ hJ, mul_one]

/-- The Cayley coordinate of `-x` is `(j + x)(j - x)⁻¹`. -/
lemma cayleyCoord_neg (j x : A) : cayleyCoord j (-x) = (j + x) * Ring.inverse (j - x) := by
  rw [cayleyCoord_def, sub_neg_eq_add, ← sub_eq_add_neg]

/-- For `J` with the same square as `j` and `j + J` invertible, `J + j` carries the Cayley
coordinate of `J` to `J - j`: `(J + j) * cayleyCoord j J = J - j`. For square roots of `-1` this
is the left-inverse form `-cayleyCoord j J = (J + j)⁻¹ * (j - J)` of the Cayley coordinate. -/
lemma add_mul_cayleyCoord (hJj : J * J = j * j) (hJ : IsUnit (j + J)) :
    (J + j) * cayleyCoord j J = J - j := by
  have h : (J + j) * (j - J) = (J - j) * (j + J) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, hJj]
    abel
  rw [cayleyCoord_def, ← mul_assoc, h, mul_assoc, Ring.mul_inverse_cancel _ hJ, mul_one]

variable (J) in
/-- For a square root `j` of `-1` in a ring in which `2` is a unit, `1 + cayleyCoord j J` is
invertible. When `j + J` is not invertible, it is `1`. -/
lemma isUnit_one_add_cayleyCoord (h2 : IsUnit (2 : A)) (hj : j * j = -1) :
    IsUnit (1 + cayleyCoord j J) := by
  by_cases hJ : IsUnit (j + J)
  swap
  · simp [cayleyCoord_of_not_isUnit hJ]
  have h := one_add_cayleyCoord_mul_add hJ
  obtain ⟨u, hu⟩ := hJ
  rw [← hu] at h
  exact (Units.isUnit_mul_units _ u).1
    (by rw [h]; exact isUnit_two_mul_of_mul_self_eq_neg_one h2 hj)

/-- For square roots `j`, `J` of `-1`, `j + J` intertwines `j` and `J`. When `j + J` is
invertible, this says that conjugation by `j + J` carries `j` to `J`. -/
lemma add_mul_eq_mul_add_of_mul_self_eq_neg_one (hj : j * j = -1) (hJJ : J * J = -1) :
    (j + J) * j = J * (j + J) := by
  rw [add_mul, mul_add, hj, hJJ, add_comm]

/-- For square roots `j`, `J` of `-1`, `(j + J)⁻¹` intertwines `j` and `J`. When `j + J` is
invertible, this says that conjugation by `(j + J)⁻¹` carries `j` to `J`; otherwise both sides
are `0`. -/
lemma inverse_add_mul_eq_mul_inverse_add_of_mul_self_eq_neg_one (hj : j * j = -1)
    (hJJ : J * J = -1) : Ring.inverse (j + J) * j = J * Ring.inverse (j + J) := by
  by_cases hJ : IsUnit (j + J)
  · obtain ⟨u, hu⟩ := hJ
    -- Clear the inverses: the claim becomes `j * (j + J) = (j + J) * J`.
    rw [← hu, Ring.inverse_unit, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc,
      Units.eq_mul_inv_iff_mul_eq, hu, add_comm j J,
      add_mul_eq_mul_add_of_mul_self_eq_neg_one hJJ hj]
  · simp [Ring.inverse_non_unit _ hJ]

/-- **The Cayley coordinate is antilinear.** For square roots `j`, `J` of `-1`, the Cayley
coordinate of `J` relative to `j` anticommutes with `j`. -/
theorem cayleyCoord_mul_eq_neg_mul (hj : j * j = -1) (hJJ : J * J = -1) :
    cayleyCoord j J * j = -(j * cayleyCoord j J) := by
  -- Move `j` past `(j + J)⁻¹`, turning it into `J`; what remains is `(j - J) * J = -(j * (j - J))`.
  rw [cayleyCoord_def, mul_assoc, inverse_add_mul_eq_mul_inverse_add_of_mul_self_eq_neg_one hj hJJ,
    ← mul_assoc, ← mul_assoc, ← neg_mul, sub_mul, mul_sub, hj, hJJ]
  noncomm_ring

/-- **The Cayley parametrization inverts the Cayley coordinate.** -/
@[simp]
theorem cayleyParam_cayleyCoord (h2 : IsUnit (2 : A)) (hj : j * j = -1) (hJJ : J * J = -1)
    (hJ : IsUnit (j + J)) : cayleyParam j (cayleyCoord j J) = J := by
  rw [cayleyParam_eq_iff (isUnit_one_add_cayleyCoord J h2 hj)]
  have h := one_add_cayleyCoord_mul_add hJ
  obtain ⟨u, hu⟩ := hJ
  -- Multiply by the unit `j + J` on the right: both sides become `2 * j * j`.
  rw [← Units.mul_left_inj u, hu]
  calc j * (1 + cayleyCoord j J) * (j + J)
      = (1 + cayleyCoord j J) * (j + J) * j := by rw [mul_assoc, h, two_mul, mul_add, add_mul]
    _ = (1 + cayleyCoord j J) * J * (j + J) := by
        rw [mul_assoc, add_mul_eq_mul_add_of_mul_self_eq_neg_one hj hJJ, ← mul_assoc]

/-- **The Cayley coordinate inverts the Cayley parametrization** on the `j`-antilinear `η`. -/
@[simp]
theorem cayleyCoord_cayleyParam (h2 : IsUnit (2 : A)) (hj : j * j = -1)
    (hη' : η * j = -(j * η)) (hη : IsUnit (1 + η)) : cayleyCoord j (cayleyParam j η) = η := by
  rw [cayleyCoord_eq_iff (isUnit_add_cayleyParam h2 hj hη')]
  have h := one_add_mul_cayleyParam (j := j) hη
  rw [add_mul, one_mul, mul_add, mul_one, neg_eq_iff_eq_neg.mp hη'.symm] at h
  -- `h` says `J + η * J = j - η * j` for `J = cayleyParam j η`.
  calc j - cayleyParam j η
      = j - cayleyParam j η + (cayleyParam j η + η * cayleyParam j η - (j + -(η * j))) := by
        rw [h, sub_self, add_zero]
    _ = η * (j + cayleyParam j η) := by noncomm_ring

variable (j) in
/-- **The Cayley chart.** For a square root `j` of `-1` in a ring in which `2` is a unit,
`cayleyParam j` is a bijection from the `j`-antilinear `η` with `1 + η` invertible onto the square
roots `J` of `-1` with `j + J` invertible, with inverse `cayleyCoord j`. -/
def cayleyEquiv (h2 : IsUnit (2 : A)) (hj : j * j = -1) :
    {η : A // η * j = -(j * η) ∧ IsUnit (1 + η)} ≃ {J : A // J * J = -1 ∧ IsUnit (j + J)} where
  toFun η := ⟨cayleyParam j η, cayleyParam_mul_self hj η.property.2,
    isUnit_add_cayleyParam h2 hj η.property.1⟩
  invFun J := ⟨cayleyCoord j J, cayleyCoord_mul_eq_neg_mul hj J.property.1,
    isUnit_one_add_cayleyCoord J.val h2 hj⟩
  left_inv η := Subtype.ext (cayleyCoord_cayleyParam h2 hj η.property.1 η.property.2)
  right_inv J := Subtype.ext (cayleyParam_cayleyCoord h2 hj J.property.1 J.property.2)

/-- The underlying map of `cayleyEquiv` is `cayleyParam`. -/
@[simp]
lemma coe_cayleyEquiv_apply (h2 : IsUnit (2 : A)) (hj : j * j = -1)
    (η : {η : A // η * j = -(j * η) ∧ IsUnit (1 + η)}) :
    (cayleyEquiv j h2 hj η : A) = cayleyParam j η := (rfl)

/-- The underlying map of the inverse of `cayleyEquiv` is `cayleyCoord`. -/
@[simp]
lemma coe_cayleyEquiv_symm_apply (h2 : IsUnit (2 : A)) (hj : j * j = -1)
    (J : {J : A // J * J = -1 ∧ IsUnit (j + J)}) :
    ((cayleyEquiv j h2 hj).symm J : A) = cayleyCoord j J := (rfl)

/-- For a square root `j` of `-1`, conjugation by `j` exchanges `1 + η` and `1 - η` on the
`j`-antilinear `η`: `(1 + η) * j = j * (1 - η)`. -/
lemma one_add_mul_eq_mul_one_sub (hη' : η * j = -(j * η)) : (1 + η) * j = j * (1 - η) := by
  rw [add_mul, hη', mul_sub]
  noncomm_ring

/-- For a square root `j` of `-1` and `j`-antilinear `η`, `1 + η` is invertible exactly when
`1 - η` is. -/
lemma isUnit_one_add_iff_isUnit_one_sub (hj : j * j = -1) (hη' : η * j = -(j * η)) :
    IsUnit (1 + η) ↔ IsUnit (1 - η) := by
  have hju : IsUnit j := isUnit_mul_self_iff.mp (hj.symm ▸ isUnit_neg_one)
  -- `1 - η = -j (1 + η) j`, since `(1 + η) j = j (1 - η)` and `-j * j = 1`.
  have h : 1 - η = -j * ((1 + η) * j) := by
    rw [one_add_mul_eq_mul_one_sub hη', ← mul_assoc, neg_mul, hj, neg_neg, one_mul]
  rw [h, hju.neg.mul_left_iff, hju.mul_right_iff]

/-- **The Cayley parametrization is the inverse Cayley transform.** For a square root `j` of `-1`
and `j`-antilinear `η`, `cayleyParam j η = j * (1 + η) * (1 - η)⁻¹`. Both sides vanish when
`1 + η`, equivalently `1 - η`, is not invertible. -/
theorem cayleyParam_eq_mul_mul_inverse (hj : j * j = -1) (hη' : η * j = -(j * η)) :
    cayleyParam j η = j * (1 + η) * Ring.inverse (1 - η) := by
  by_cases hη : IsUnit (1 + η)
  · have hη₁ := (isUnit_one_add_iff_isUnit_one_sub hj hη').1 hη
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hη₁]
    -- `j (1 + η)(1 - η) = j (1 - η)(1 + η) = (1 + η) j (1 + η)`.
    have h : j * (1 + η) * (1 - η) = (1 + η) * (j * (1 + η)) := by
      rw [← mul_assoc, one_add_mul_eq_mul_one_sub hη', mul_assoc, mul_assoc]
      congr 1
      noncomm_ring
    rw [cayleyParam_def, mul_assoc (Ring.inverse (1 + η)) j, mul_assoc (Ring.inverse (1 + η)), h,
      ← mul_assoc, Ring.inverse_mul_cancel _ hη, one_mul]
  · have hη₁ : ¬IsUnit (1 - η) := fun h ↦ hη ((isUnit_one_add_iff_isUnit_one_sub hj hη').2 h)
    simp [cayleyParam_def, Ring.inverse_non_unit _ hη, Ring.inverse_non_unit _ hη₁]

/-- For a square root `j` of `-1`, `j + J` is invertible exactly when `1 - j * J` is: indeed
`j * (j + J) = -(1 - j * J)`. -/
theorem isUnit_add_iff_isUnit_one_sub_mul (hj : j * j = -1) :
    IsUnit (j + J) ↔ IsUnit (1 - j * J) := by
  have h : 1 - j * J = -(j * (j + J)) := by
    rw [mul_add, hj]
    noncomm_ring
  rw [h, IsUnit.neg_iff, (isUnit_mul_self_iff.mp (hj.symm ▸ isUnit_neg_one)).mul_left_iff]

/-- Ring isomorphisms commute with the Cayley parametrization. -/
theorem map_cayleyParam {S F : Type*} [Ring S] [EquivLike F A S] [RingEquivClass F A S]
    (f : F) (j η : A) : f (cayleyParam j η) = cayleyParam (f j) (f η) := by
  simp only [cayleyParam_def, map_mul, map_add, map_one, map_ringInverse]

/-- Local ring homomorphisms commute with the Cayley coordinate. -/
theorem map_cayleyCoord {S F : Type*} [Ring S] [FunLike F A S] [RingHomClass F A S]
    (f : F) [IsLocalHom f] (j J : A) : f (cayleyCoord j J) = cayleyCoord (f j) (f J) := by
  simp only [cayleyCoord_def, map_mul, map_add, map_sub, map_ringInverse]

/-! ### The Cayley coordinate relative to `1` -/

/-- The Cayley coordinate relative to `1` sends `0` to `1`. -/
@[simp]
lemma cayleyCoord_one_zero : cayleyCoord (1 : A) 0 = 1 := by
  simp [cayleyCoord_def]

/-- The two factors of the Cayley coordinate relative to `1` commute. -/
lemma cayleyCoord_one_eq_ringInverse_mul (x : A) :
    cayleyCoord 1 x = Ring.inverse (1 + x) * (1 - x) := by
  by_cases hx : IsUnit (1 + x)
  · -- `1 + x` commutes with `1 - x`, hence so does its inverse.
    have h : Commute (hx.unit : A) (1 - x) := by
      rw [hx.unit_spec]
      exact (Commute.one_right _).sub_right ((Commute.one_left x).add_left (Commute.refl x))
    rw [cayleyCoord_def, ← hx.unit_spec, Ring.inverse_unit]
    exact h.units_inv_left.eq.symm
  · simp [cayleyCoord_def, Ring.inverse_non_unit _ hx]

/-- The left multiplication form of the defining equation of the Cayley coordinate at `1`. -/
lemma one_add_mul_cayleyCoord_one (hx : IsUnit (1 + J)) :
    (1 + J) * cayleyCoord 1 J = 1 - J := by
  rw [cayleyCoord_one_eq_ringInverse_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hx, one_mul]

/-- If `2` is a unit, the denominator of the iterated Cayley coordinate at `1` is a unit,
even when the original denominator is not a unit. -/
lemma isUnit_one_add_cayleyCoord_one (h2 : IsUnit (2 : A)) (x : A) :
    IsUnit (1 + cayleyCoord 1 x) := by
  by_cases hx : IsUnit (1 + x)
  · rw [one_add_cayleyCoord hx, mul_one]
    exact h2.mul hx.ringInverse
  · simp [cayleyCoord_of_not_isUnit hx]

/-- The Cayley coordinate relative to `1` is an involution where its denominator is a unit,
provided that `2` is a unit. -/
@[simp]
lemma cayleyCoord_one_cayleyCoord_one (h2 : IsUnit (2 : A)) (hx : IsUnit (1 + J)) :
    cayleyCoord 1 (cayleyCoord 1 J) = J := by
  rw [cayleyCoord_eq_iff (isUnit_one_add_cayleyCoord_one h2 J)]
  -- Multiply on the right by `1 + J` to clear the denominator on both sides.
  rw [← hx.mul_left_inj, sub_mul, one_mul, cayleyCoord_mul_add hx,
    mul_assoc, one_add_cayleyCoord_mul_add hx, mul_one]
  noncomm_ring

open Finset in
/-- **The Cayley coordinate of a nilpotent element is a polynomial in it**: for `x ^ n = 0`, the
denominator `1 + x` is inverted by the geometric series in `-x`, so
`cayleyCoord 1 x = (1 - x) * ∑_{i < n} (-x) ^ i`. -/
theorem cayleyCoord_one_eq_mul_geom_sum {x : A} {n : ℕ} (hx : x ^ n = 0) :
    cayleyCoord 1 x = (1 - x) * ∑ i ∈ range n, (-x) ^ i := by
  have hn : (-x) ^ n = 0 := by rw [neg_pow, hx, mul_zero]
  have hr : (1 + x) * ∑ i ∈ range n, (-x) ^ i = 1 := by
    rw [← sub_neg_eq_add, mul_neg_geom_sum, hn, sub_zero]
  have hl : (∑ i ∈ range n, (-x) ^ i) * (1 + x) = 1 := by
    rw [← sub_neg_eq_add, geom_sum_mul_neg, hn, sub_zero]
  rw [cayleyCoord_def, ← mul_one (Ring.inverse (1 + x)),
    (Ring.inverse_mul_eq_iff_eq_mul _ _ _ (isUnit_iff_exists.mpr ⟨_, hr, hl⟩)).mpr hr.symm]

/-- **Ring homomorphisms commute with the Cayley coordinate** where its denominator `j + J` is a
unit: `f (cayleyCoord j J) = cayleyCoord (f j) (f J)`. -/
theorem map_cayleyCoord_of_isUnit {S F : Type*} [Ring S] [FunLike F A S] [RingHomClass F A S]
    (f : F) {j J : A} (hJ : IsUnit (j + J)) :
    f (cayleyCoord j J) = cayleyCoord (f j) (f J) := by
  simp only [cayleyCoord_def, map_mul, map_sub, map_add, hJ.map_ringInverse f]

section ModuleEnd

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- For module endomorphisms with `j + J` invertible, the Cayley coordinate sends `j u + J u` to
`j u - J u`. -/
theorem cayleyCoord_apply_add_apply {j J : Module.End R M} (hJ : IsUnit (j + J)) (u : M) :
    cayleyCoord j J (j u + J u) = j u - J u := by
  simpa using congrArg (fun f : Module.End R M ↦ f u) (cayleyCoord_mul_add hJ)

/-- The Cayley transform `(1 - h)(1 + h)⁻¹` of a module endomorphism with `1 + h` invertible sends
`u + h u` to `u - h u`. -/
theorem cayleyCoord_one_apply_add_apply {h : Module.End R M} (hh : IsUnit (1 + h)) (u : M) :
    cayleyCoord 1 h (u + h u) = u - h u := by
  simpa using cayleyCoord_apply_add_apply hh u

end ModuleEnd

end TauCeti
