/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing

/-!
# Dividing associative commutators by a regular element

If every commutator in an algebra is divisible by a left-regular element `h`, division
produces an alternating bilinear map. Its defining equation determines it uniquely.
Commutation of `h` with the relevant factors gives Leibniz and Jacobi identities; the
construction itself does not require centrality of `h`.

The PBW Rees divided commutator
`TauCeti.UniversalEnvelopingAlgebra.reesDividedCommutator` is an instance.
-/

public section

namespace TauCeti.Algebra

universe u v

variable (R : Type u) (A : Type v) [CommSemiring R] [Ring A] [Algebra R A]
  (h : A) (hregular : IsLeftRegular h)
  (hdiv : ∀ x y : A, ∃ q : A, h * q = x * y - y * x)

/-- The unique bilinear division of every associative commutator by a left-regular element. -/
noncomputable def dividedCommutator : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.codRestrict₂ (LinearMap.mul R A - (LinearMap.mul R A).flip)
    (LinearMap.mul R A h)
    hregular
    fun x y ↦ by
      obtain ⟨q, hq⟩ := hdiv x y
      exact LinearMap.mem_range.mpr ⟨q, by
        simpa only [LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.flip_apply] using hq⟩

/-- Multiplication by the parameter recovers the ordinary commutator. -/
@[simp]
theorem mul_dividedCommutator (x y : A) :
    h * dividedCommutator R A h hregular hdiv x y = x * y - y * x := by
  unfold dividedCommutator
  simpa only [LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.flip_apply] using
    LinearMap.codRestrict₂_apply
      (LinearMap.mul R A - (LinearMap.mul R A).flip) (LinearMap.mul R A h) hregular _ x y

/-- The divided commutator is characterized by its ambient multiplication equation. -/
theorem dividedCommutator_eq_iff (x y q : A) :
    dividedCommutator R A h hregular hdiv x y = q ↔ h * q = x * y - y * x := by
  refine ⟨fun heq ↦ by rw [← heq, mul_dividedCommutator], fun heq ↦ ?_⟩
  exact hregular ((mul_dividedCommutator R A h hregular hdiv x y).trans heq.symm)

/-- Vanishing of the divided commutator is equivalent to ordinary commutation. -/
theorem dividedCommutator_eq_zero_iff (x y : A) :
    dividedCommutator R A h hregular hdiv x y = 0 ↔ Commute x y := by
  rw [dividedCommutator_eq_iff, mul_zero, eq_comm, sub_eq_zero, Commute, SemiconjBy]

/-- Commuting elements have zero divided commutator. -/
theorem dividedCommutator_eq_zero_of_commute {x y : A} (hxy : Commute x y) :
    dividedCommutator R A h hregular hdiv x y = 0 :=
  (dividedCommutator_eq_zero_iff R A h hregular hdiv x y).mpr hxy

@[simp]
theorem dividedCommutator_self (x : A) :
    dividedCommutator R A h hregular hdiv x x = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Commute.refl x)

/-- Swapping the arguments negates the divided commutator. -/
theorem dividedCommutator_swap (x y : A) :
    dividedCommutator R A h hregular hdiv x y =
      -dividedCommutator R A h hregular hdiv y x := by
  apply hregular
  dsimp only
  rw [mul_neg, mul_dividedCommutator, mul_dividedCommutator, neg_sub]

@[simp]
theorem dividedCommutator_algebraMap_left (r : R) (y : A) :
    dividedCommutator R A h hregular hdiv (algebraMap R A r) y = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Algebra.commutes r y)

@[simp]
theorem dividedCommutator_algebraMap_right (x : A) (r : R) :
    dividedCommutator R A h hregular hdiv x (algebraMap R A r) = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Algebra.commutes r x).symm

@[simp]
theorem dividedCommutator_one_left (y : A) :
    dividedCommutator R A h hregular hdiv 1 y = 0 := by
  rw [dividedCommutator_eq_iff]
  simp

@[simp]
theorem dividedCommutator_one_right (x : A) :
    dividedCommutator R A h hregular hdiv x 1 = 0 := by
  rw [dividedCommutator_eq_iff]
  simp

@[simp]
theorem dividedCommutator_natCast_left (n : ℕ) (y : A) :
    dividedCommutator R A h hregular hdiv (n : A) y = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Nat.cast_commute n y)

@[simp]
theorem dividedCommutator_natCast_right (x : A) (n : ℕ) :
    dividedCommutator R A h hregular hdiv x (n : A) = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Nat.cast_commute n x).symm

@[simp]
theorem dividedCommutator_ofNat_left (n : ℕ) [n.AtLeastTwo] (y : A) :
    dividedCommutator R A h hregular hdiv (ofNat(n) : A) y = 0 :=
  dividedCommutator_natCast_left R A h hregular hdiv n y

@[simp]
theorem dividedCommutator_ofNat_right (x : A) (n : ℕ) [n.AtLeastTwo] :
    dividedCommutator R A h hregular hdiv x (ofNat(n) : A) = 0 :=
  dividedCommutator_natCast_right R A h hregular hdiv x n

@[simp]
theorem dividedCommutator_intCast_left (n : ℤ) (y : A) :
    dividedCommutator R A h hregular hdiv (n : A) y = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Int.cast_commute n y)

@[simp]
theorem dividedCommutator_intCast_right (x : A) (n : ℤ) :
    dividedCommutator R A h hregular hdiv x (n : A) = 0 :=
  dividedCommutator_eq_zero_of_commute R A h hregular hdiv (Int.cast_commute n x).symm

private theorem mul_dividedCommutator_mul (x y z : A) :
    h * (dividedCommutator R A h hregular hdiv x y * z) = (x * y - y * x) * z := by
  rw [← mul_assoc, mul_dividedCommutator]

private theorem mul_mul_dividedCommutator (x y z : A) (hx : Commute h x) :
    h * (x * dividedCommutator R A h hregular hdiv y z) = x * (y * z - z * y) := by
  rw [hx.left_comm, mul_dividedCommutator]

/-- Right Leibniz needs commutation of the parameter only with the middle factor. -/
theorem dividedCommutator_mul_right (x y z : A) (hy : Commute h y) :
    dividedCommutator R A h hregular hdiv x (y * z) =
      y * dividedCommutator R A h hregular hdiv x z +
        dividedCommutator R A h hregular hdiv x y * z := by
  apply hregular
  dsimp only
  rw [mul_dividedCommutator, mul_add,
    mul_mul_dividedCommutator R A h hregular hdiv y x z hy, mul_dividedCommutator_mul]
  noncomm_ring

/-- Left Leibniz needs commutation of the parameter only with the first factor. -/
theorem dividedCommutator_mul_left (x y z : A) (hx : Commute h x) :
    dividedCommutator R A h hregular hdiv (x * y) z =
      x * dividedCommutator R A h hregular hdiv y z +
        dividedCommutator R A h hregular hdiv x z * y := by
  apply hregular
  dsimp only
  rw [mul_dividedCommutator, mul_add,
    mul_mul_dividedCommutator R A h hregular hdiv x y z hx, mul_dividedCommutator_mul]
  noncomm_ring

/-- A parameter factor in the left argument pulls out when it commutes with the right one. -/
theorem dividedCommutator_mul_left_of_commute (x y : A) (hy : Commute h y) :
    dividedCommutator R A h hregular hdiv (h * x) y =
      h * dividedCommutator R A h hregular hdiv x y := by
  rw [dividedCommutator_mul_left R A h hregular hdiv h x y (Commute.refl h),
    dividedCommutator_eq_zero_of_commute R A h hregular hdiv hy, zero_mul, add_zero]

/-- A parameter factor in the right argument pulls out when it commutes with the left one. -/
theorem dividedCommutator_mul_right_of_commute (x y : A) (hx : Commute h x) :
    dividedCommutator R A h hregular hdiv x (h * y) =
      h * dividedCommutator R A h hregular hdiv x y := by
  rw [dividedCommutator_mul_right R A h hregular hdiv x h y (Commute.refl h),
    dividedCommutator_eq_zero_of_commute R A h hregular hdiv hx.symm, zero_mul, add_zero]

/-- Jacobi needs the parameter to commute with the three arguments. -/
theorem dividedCommutator_jacobi (x y z : A)
    (hx : Commute h x) (hy : Commute h y) (hz : Commute h z) :
    dividedCommutator R A h hregular hdiv (dividedCommutator R A h hregular hdiv x y) z +
      dividedCommutator R A h hregular hdiv (dividedCommutator R A h hregular hdiv y z) x +
        dividedCommutator R A h hregular hdiv
          (dividedCommutator R A h hregular hdiv z x) y = 0 := by
  let : LieRing A := LieRing.ofAssociativeRing
  apply hregular
  apply hregular
  simp only [mul_zero, mul_add, mul_dividedCommutator, mul_sub]
  rw [mul_dividedCommutator_mul,
    mul_mul_dividedCommutator R A h hregular hdiv z x y hz,
    mul_dividedCommutator_mul,
    mul_mul_dividedCommutator R A h hregular hdiv x y z hx,
    mul_dividedCommutator_mul,
    mul_mul_dividedCommutator R A h hregular hdiv y z x hy]
  simp only [← Ring.lie_def]
  rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
    ← neg_add, ← neg_add, neg_eq_zero, add_rotate, lie_jacobi]

end TauCeti.Algebra
