/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.NoncommRing

/-!
# Conjugacy of nilHecke dots

The element `1 + (x (r + 1) - x r) * d r` is an involutive unit which exchanges the
adjacent dot generators. Consequently all dots in the presented nilHecke algebra are
conjugate by units. These identities hold over any commutative coefficient ring, including
rings with zero divisors, and use only the defining relations.

Conjugacy transports polynomial relations between strands. In particular a cyclotomic
relation on the first dot forces the same power relation on every dot.

The two reflection identities are proved once, for abstract elements `u`, `v`, `ψ` of a ring
satisfying the nilHecke relations on an idempotent `ε`
(`TauCeti.NilHeckeAlgebra.semiconjBy_reflection_of_relations` and
`TauCeti.NilHeckeAlgebra.reflection_mul_self_of_relations`). The nilHecke algebra is the case
`ε = 1`, `ψ = -d r`; quiver Hecke algebras use the corner at a sequence idempotent.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke relations and the polynomial divided-difference convention.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

section Relations

variable {B : Type*} [Ring B] {u v ψ ε : B}

/-- Abstract form of the reflection identity exchanging two dots: if `u` and `v` commute, `u`
commutes with `ε`, and `v ψ ε = (ψ u + 1) ε`, then `(1 + (u - v) ψ) ε` carries `u` to `v`. -/
theorem semiconjBy_reflection_of_relations (huv : u * v = v * u) (hue : u * ε = ε * u)
    (hvψ : v * ψ * ε = (ψ * u + 1) * ε) :
    SemiconjBy ((1 + (u - v) * ψ) * ε) u v := by
  have hψu : ψ * u * ε = v * ψ * ε - ε := by rw [hvψ]; noncomm_ring
  calc (1 + (u - v) * ψ) * ε * u = u * ε + (u - v) * (ψ * u * ε) := by
        rw [mul_assoc _ ε u, ← hue]; noncomm_ring
    _ = v * ε + (u * v - v * v) * ψ * ε := by rw [hψu]; noncomm_ring
    _ = v * ((1 + (u - v) * ψ) * ε) := by rw [huv]; noncomm_ring

/-- Abstract form of the involutivity of a reflection: if `u`, `v` and `ψ` commute with the
idempotent `ε` and satisfy the nilHecke relations `v ψ ε = (ψ u + 1) ε`,
`ψ v ε = (u ψ + 1) ε` and `ψ ψ ε = 0`, then `(1 + (u - v) ψ) ε` squares to `ε`. -/
theorem reflection_mul_self_of_relations (hue : u * ε = ε * u) (hve : v * ε = ε * v)
    (hψe : ψ * ε = ε * ψ) (hε : ε * ε = ε) (hvψ : v * ψ * ε = (ψ * u + 1) * ε)
    (hψv : ψ * v * ε = (u * ψ + 1) * ε) (hψψ : ψ * ψ * ε = 0) :
    (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε) = ε := by
  have hψu : ψ * u * ε = v * ψ * ε - ε := by rw [hvψ]; noncomm_ring
  -- Each crossing–dot–crossing term reduces to `∓ψ ε`, so the cross terms cancel.
  have hψuψ : ψ * u * ψ * ε = -(ψ * ε) := by
    calc ψ * u * ψ * ε = (ψ * u * ε) * ψ := by simp only [mul_assoc, hψe]
      _ = v * (ψ * ψ * ε) - ψ * ε := by rw [hψu]; simp only [sub_mul, mul_assoc, ← hψe]
      _ = -(ψ * ε) := by rw [hψψ]; noncomm_ring
  have hψvψ : ψ * v * ψ * ε = ψ * ε := by
    calc ψ * v * ψ * ε = (ψ * v * ε) * ψ := by simp only [mul_assoc, hψe]
      _ = u * (ψ * ψ * ε) + ψ * ε := by
        rw [hψv]; simp only [add_mul, one_mul, mul_assoc, ← hψe]
      _ = ψ * ε := by rw [hψψ]; noncomm_ring
  -- The idempotent commutes with `1 + (u - v) ψ`.
  have hc : Commute ε (1 + (u - v) * ψ) :=
    (Commute.one_right ε).add_right
      ((show Commute ε (u - v) by rw [commute_iff_eq, mul_sub, sub_mul, hue, hve]).mul_right
        hψe.symm)
  calc (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε)
      = (1 + (u - v) * ψ) * (1 + (u - v) * ψ) * (ε * ε) := by
        rw [show (1 + (u - v) * ψ) * ε * ((1 + (u - v) * ψ) * ε) =
          (1 + (u - v) * ψ) * (ε * (1 + (u - v) * ψ)) * ε by noncomm_ring, hc.eq]
        noncomm_ring
    _ = ε + 2 * ((u - v) * (ψ * ε)) + (u - v) * (ψ * u * ψ * ε - ψ * v * ψ * ε) := by
        rw [hε]; noncomm_ring
    _ = ε := by rw [hψuψ, hψvψ]; noncomm_ring

end Relations

/-- The adjacent permutation inside the nilHecke algebra, expressed using dots and a crossing.
In the polynomial representation this acts by interchanging the two variables. -/
def reflection (r : Fin (n - 1)) : NilHeckeAlgebra R n :=
  1 + (x ⟨r + 1, by omega⟩ - x ⟨r, by omega⟩) * d r

/-- The formula expressing an adjacent permutation using the nilHecke generators. -/
theorem reflection_def (r : Fin (n - 1)) :
    reflection (R := R) r = 1 + (x ⟨r + 1, by omega⟩ - x ⟨r, by omega⟩) * d r := (rfl)

/-- The adjacent permutation in the abstract form `(1 + (u - v) ψ) ε` with `ψ = -d r` and
`ε = 1`. -/
private theorem reflection_eq_relations_form (r : Fin (n - 1)) :
    reflection (R := R) r = (1 + (x ⟨r, by omega⟩ - x ⟨r + 1, by omega⟩) * -d r) * 1 := by
  rw [reflection_def]
  noncomm_ring

/-- The nilHecke relation `x (r + 1) * (-d r) = -d r * x r + 1`. -/
private theorem x_succ_mul_neg_d (r : Fin (n - 1)) :
    x (R := R) ⟨r + 1, by omega⟩ * -d r * 1 = (-d r * x ⟨r, by omega⟩ + 1) * 1 := by
  rw [mul_one, mul_one, neg_mul, d_mul_x]
  noncomm_ring

/-- The adjacent permutation exchanges the left dot with the right dot. -/
theorem reflection_mul_x_left (r : Fin (n - 1)) :
    reflection (R := R) r * x ⟨r, by omega⟩ =
      x ⟨r + 1, by omega⟩ * reflection r := by
  rw [reflection_eq_relations_form]
  exact semiconjBy_reflection_of_relations (commute_x _ _).eq (by simp) (x_succ_mul_neg_d r)

/-- Each adjacent permutation is an involution, also in characteristic two. -/
@[simp]
theorem reflection_mul_self (r : Fin (n - 1)) :
    reflection (R := R) r * reflection r = 1 := by
  rw [reflection_eq_relations_form]
  refine reflection_mul_self_of_relations (by simp) (by simp) (by simp) (by simp)
    (x_succ_mul_neg_d r) ?_ (by simp [d_mul_self])
  rw [mul_one, mul_one, mul_neg, x_mul_d]
  noncomm_ring

/-- The unit which exchanges two adjacent dot generators. Its inverse is itself. -/
def reflectionUnit (r : Fin (n - 1)) : (NilHeckeAlgebra R n)ˣ where
  val := reflection r
  inv := reflection r
  val_inv := reflection_mul_self r
  inv_val := reflection_mul_self r

@[simp]
theorem coe_reflectionUnit (r : Fin (n - 1)) :
    (reflectionUnit (R := R) r : NilHeckeAlgebra R n) = reflection r := (rfl)

@[simp]
theorem reflectionUnit_inv (r : Fin (n - 1)) :
    (reflectionUnit (R := R) r)⁻¹ = reflectionUnit r := by
  ext
  rfl

/-- Adjacent dot generators are conjugate by an involutive unit. -/
theorem isConj_x_adjacent (r : Fin (n - 1)) :
    IsConj (x (R := R) (⟨r, by omega⟩ : Fin n)) (x ⟨r + 1, by omega⟩) :=
  ⟨reflectionUnit r, reflection_mul_x_left r⟩

/-- All dot generators of the nilHecke algebra are conjugate by units. -/
theorem isConj_x (i j : Fin n) : IsConj (x (R := R) i) (x j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h (k : ℕ) (hk : k < n) :
      IsConj (x (R := R) (⟨0, hn⟩ : Fin n)) (x ⟨k, hk⟩) := by
    induction k with
    | zero => exact IsConj.refl _
    | succ k ih =>
      exact (ih (by omega)).trans (isConj_x_adjacent (R := R) ⟨k, by omega⟩)
  exact (h i i.isLt).symm.trans (h j j.isLt)

end TauCeti.NilHeckeAlgebra
