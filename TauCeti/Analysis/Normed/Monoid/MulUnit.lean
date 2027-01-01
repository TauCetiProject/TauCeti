/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Multiplicative units in monoids with norms

A multiplicative unit is an invertible element whose left multiplication scales every norm by
its own norm. This notion uses only multiplication and a real-valued norm; no addition or norm
inequality is required. It singles out the units needed in norm estimates when the norm need
not be multiplicative.

Multiplicative units are closed under multiplication and inversion, and norm-preserving
multiplicative equivalences preserve and reflect them. Powers of multiplicative units are
multiplicative units. In a norm-one monoid, so is one, and the norms of powers are the powers of
the norm. In a commutative norm-one monoid, finite products of multiplicative units are
multiplicative units, with the product of the norms as norm.

An element of nonzero norm scaling all norms exactly forces `‖1‖ = 1`. Any unit `u` scaling all
norms exactly has inverse of norm `‖u‖⁻¹`; if `‖u‖ = 0`, every norm vanishes. If left
multiplication by a unit `u` multiplies all norms by at least `c > 0`, then left multiplication by
`u⁻ⁿ` multiplies them by at most `c⁻ⁿ`.

## References

* F. Martin, *Overconvergent subanalytic subsets in the framework of Berkovich spaces*,
  J. Eur. Math. Soc. 18 (2016), Definition 1.20 and Lemma 1.21.
-/

public section

namespace TauCeti.NormedRing

section Units

/-! ### Units scaling the norm exactly -/

/-- An element of nonzero norm by which left multiplication scales the norm exactly forces
`‖1‖ = 1`. -/
theorem norm_one_of_norm_mul {R : Type*} [MulOneClass R] [Norm R] {u : R} (hu0 : ‖u‖ ≠ 0)
    (hu : ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖) : ‖(1 : R)‖ = 1 :=
  (mul_eq_left₀ hu0).mp (by simpa using (hu 1).symm)

/-- A unit of zero norm by which left multiplication scales the norm exactly forces every
element to have zero norm. -/
theorem norm_eq_zero_of_norm_mul {R : Type*} [Monoid R] [Norm R] {u : Rˣ}
    (hu0 : ‖(u : R)‖ = 0) (hu : ∀ x : R, ‖(u : R) * x‖ = ‖(u : R)‖ * ‖x‖) (x : R) :
    ‖x‖ = 0 := by
  simpa [← mul_assoc, hu0] using hu (((u⁻¹ : Rˣ) : R) * x)

/-- A unit by which left multiplication scales the norm exactly has inverse of norm `‖u‖⁻¹`. -/
theorem norm_units_inv_of_norm_mul {R : Type*} [Monoid R] [Norm R] {u : Rˣ}
    (hu : ∀ x : R, ‖(u : R) * x‖ = ‖(u : R)‖ * ‖x‖) :
    ‖((u⁻¹ : Rˣ) : R)‖ = ‖(u : R)‖⁻¹ := by
  by_cases hu0 : ‖(u : R)‖ = 0
  · rw [norm_eq_zero_of_norm_mul hu0 hu, hu0, inv_zero]
  have h := hu ((u⁻¹ : Rˣ) : R)
  rw [Units.mul_inv, norm_one_of_norm_mul hu0 hu] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- If left multiplication by `a` multiplies all norms by at least `c ≥ 0`, then left multiplication
by `aⁿ` multiplies them by at least `cⁿ`. -/
theorem pow_mul_norm_le_norm_pow_mul {R : Type*} [Monoid R] [Norm R] {a : R} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ x : R, c * ‖x‖ ≤ ‖a * x‖) (n : ℕ) (x : R) : c ^ n * ‖x‖ ≤ ‖a ^ n * x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ha x) (pow_nonneg hc n)).trans (ih (a * x))

/-- If left multiplication by the unit `u` multiplies all norms by at least `c > 0`, then left
multiplication by `u⁻ⁿ` multiplies them by at most `c⁻ⁿ`. -/
theorem norm_units_inv_pow_mul_le {R : Type*} [Monoid R] [Norm R] {u : Rˣ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ x : R, c * ‖x‖ ≤ ‖(u : R) * x‖) (n : ℕ) (x : R) :
    ‖((u⁻¹ ^ n : Rˣ) : R) * x‖ ≤ c⁻¹ ^ n * ‖x‖ := by
  have h := pow_mul_norm_le_norm_pow_mul hc.le hu n (((u⁻¹ ^ n : Rˣ) : R) * x)
  rw [← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left] at h
  rwa [inv_pow, inv_pow, le_inv_mul_iff₀ (pow_pos hc n)]

end Units

end TauCeti.NormedRing

namespace TauCeti

section Monoid

variable {R S : Type*} [Monoid R] [Norm R] [Monoid S] [Norm S]

/-- A multiplicative unit is a unit whose left multiplication scales norms exactly. -/
def IsNormMulUnit (u : R) : Prop :=
  IsUnit u ∧ ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖

/-- The characteristic criterion for being a multiplicative unit. -/
theorem isNormMulUnit_iff (u : R) :
    IsNormMulUnit u ↔ IsUnit u ∧ ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖ := (Iff.rfl)

namespace IsNormMulUnit

/-- A multiplicative unit is invertible. -/
theorem isUnit {u : R} (hu : IsNormMulUnit u) : IsUnit u := hu.1

/-- Left multiplication by a multiplicative unit scales norms exactly. -/
theorem norm_mul {u : R} (hu : IsNormMulUnit u) (x : R) :
    ‖u * x‖ = ‖u‖ * ‖x‖ := hu.2 x

/-- Multiplicative units are closed under multiplication. -/
theorem mul {u v : R} (hu : IsNormMulUnit u) (hv : IsNormMulUnit v) :
    IsNormMulUnit (u * v) := by
  refine ⟨hu.isUnit.mul hv.isUnit, fun x ↦ ?_⟩
  simp only [mul_assoc, hu.norm_mul, hv.norm_mul]

end IsNormMulUnit

section NormOne

variable [NormOneClass R]

/-- One is a multiplicative unit in a norm-one monoid. -/
@[simp]
theorem isNormMulUnit_one : IsNormMulUnit (1 : R) :=
  ⟨isUnit_one, fun x ↦ by simp⟩

namespace IsNormMulUnit

/-- The norm of a power of a multiplicative unit is the power of its norm. -/
theorem norm_pow {u : R} (hu : IsNormMulUnit u) (n : ℕ) : ‖u ^ n‖ = ‖u‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', hu.norm_mul, ih, pow_succ']

end IsNormMulUnit

end NormOne

namespace IsNormMulUnit

/-- The inverse of a multiplicative unit is again multiplicative. -/
theorem units_inv {u : Rˣ} (hu : IsNormMulUnit (u : R)) :
    IsNormMulUnit ((u⁻¹ : Rˣ) : R) := by
  refine ⟨Units.isUnit _, fun x ↦ ?_⟩
  by_cases hu0 : ‖(u : R)‖ = 0
  · simp [NormedRing.norm_eq_zero_of_norm_mul hu0 hu.norm_mul]
  · rw [NormedRing.norm_units_inv_of_norm_mul hu.norm_mul, eq_inv_mul_iff_mul_eq₀ hu0,
      ← hu.norm_mul, Units.mul_inv_cancel_left]

/-- If `u : Rˣ` is a multiplicative unit with `‖(u : R)‖ * S₀ = R₀` and `R₀ ≠ 0`, then
`‖((u⁻¹ : Rˣ) : R)‖ * R₀ = S₀`. -/
theorem norm_units_inv_mul_eq {u : Rˣ} (hu : IsNormMulUnit (u : R)) {S₀ R₀ : ℝ}
    (hR₀ : R₀ ≠ 0) (huS : ‖(u : R)‖ * S₀ = R₀) :
    ‖((u⁻¹ : Rˣ) : R)‖ * R₀ = S₀ := by
  have hu0 : ‖(u : R)‖ ≠ 0 := left_ne_zero_of_mul (huS.trans_ne hR₀)
  rw [NormedRing.norm_units_inv_of_norm_mul hu.norm_mul, ← huS,
    inv_mul_cancel_left₀ hu0]

/-- Powers of a multiplicative unit are multiplicative units. -/
theorem pow {u : R} (hu : IsNormMulUnit u) (n : ℕ) : IsNormMulUnit (u ^ n) := by
  induction n with
  | zero =>
    -- `1 = w * w⁻¹` is a product of multiplicative units, even when `‖1‖ ≠ 1`.
    obtain ⟨w, rfl⟩ := hu.isUnit
    rw [pow_zero, ← Units.mul_inv w]
    exact hu.mul hu.units_inv
  | succ n ih => simpa [pow_succ] using ih.mul hu

end IsNormMulUnit

section CommMonoid

variable {ι A : Type*} [CommMonoid A] [Norm A] [NormOneClass A] {s : Finset ι} {u : ι → A}

namespace IsNormMulUnit

/-- Finite products of multiplicative units are multiplicative units. -/
theorem prod (hu : ∀ i ∈ s, IsNormMulUnit (u i)) : IsNormMulUnit (∏ i ∈ s, u i) :=
  Finset.prod_induction _ IsNormMulUnit (fun _ _ ↦ IsNormMulUnit.mul) isNormMulUnit_one hu

/-- The norm of a finite product of multiplicative units is the product of their norms. -/
theorem norm_prod (hu : ∀ i ∈ s, IsNormMulUnit (u i)) : ‖∏ i ∈ s, u i‖ = ∏ i ∈ s, ‖u i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        (hu i (Finset.mem_insert_self i t)).norm_mul,
        ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

end IsNormMulUnit

end CommMonoid

/-- In a monoid with multiplicative norm every unit is a multiplicative unit. -/
theorem isNormMulUnit_iff_isUnit [NormMulClass R] (u : R) :
    IsNormMulUnit u ↔ IsUnit u :=
  ⟨IsNormMulUnit.isUnit, fun hu ↦ ⟨hu, fun x ↦ norm_mul u x⟩⟩

/-- Norm-preserving multiplicative equivalences preserve and reflect multiplicative units. -/
theorem _root_.MulEquiv.isNormMulUnit_iff (e : R ≃* S)
    (he : ∀ x, ‖e x‖ = ‖x‖) (u : R) : IsNormMulUnit (e u) ↔ IsNormMulUnit u := by
  rw [TauCeti.isNormMulUnit_iff, TauCeti.isNormMulUnit_iff, isUnit_map_iff]
  -- Every element of `S` is `e x`, and `e (u * x) = e u * e x` has the norm of `u * x`.
  refine and_congr_right fun _ ↦ e.surjective.forall.trans ?_
  simp only [← map_mul, he]

end Monoid

end TauCeti
