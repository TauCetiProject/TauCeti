/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Subgroup.center (GL (Fin 2) R)` occurs in the statement below, and
-- `Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar` is the classification it reads.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
-- Non-public: used in proofs only. `TauCeti.mem_range_scalar_fin_two_iff` turns being scalar into
-- entry equations, `TauCeti.commute_of_commute_fin_two` says that matrices commuting with a
-- nonscalar one commute, and `TauCeti.eq_one_of_pow_expChar_pow_eq_one` excludes scalars of order
-- `p`.
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The centre of `GL₂` in terms of matrix entries

The centre of `GL n R` consists of the scalar matrices, which is Mathlib's
`Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar`. In size two a matrix is scalar
exactly when three entry equations hold, so centrality of an invertible `2 × 2` matrix is decided
by reading off its two off-diagonal entries and its two diagonal entries.

This entry form is what a group acting through `2 × 2` coefficient matrices needs: the kernel of
such an action is computed by equations on the coefficients, and matching it with the centre turns
the action into a faithful action of `PGL₂`.

Over a commutative ring without zero divisors, matrices commuting with a nonscalar `2 × 2` matrix
commute with each other. If the ring has characteristic `p`, a scalar matrix of order dividing `p`
is the identity. So a noncommutative group with a faithful two-dimensional representation over such
a ring has no central element of order `p`. For `p = 2` it has no normal subgroup of order two.

## Main results

* `Matrix.GeneralLinearGroup.mem_center_iff_entries`: an element of `GL (Fin 2) R` is central
  exactly when its off-diagonal entries vanish and its two diagonal entries agree.
* `TauCeti.isMulCommutative_of_mem_center_of_orderOf_eq_fin_two`: a faithful two-dimensional
  representation in characteristic `p` of a group with a central element of order `p` has
  commutative source.
* `TauCeti.isMulCommutative_of_normal_of_natCard_eq_two_fin_two`: the consequence for normal
  subgroups of order two in characteristic two.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] {A : GL (Fin 2) R}

/-- **An invertible `2 × 2` matrix is central exactly when it is scalar**, in entries: its
off-diagonal entries vanish and its two diagonal entries agree. -/
theorem mem_center_iff_entries :
    A ∈ Subgroup.center (GL (Fin 2) R) ↔
      (A : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) R) 0 0 = (A : Matrix (Fin 2) (Fin 2) R) 1 1 :=
  mem_center_iff_val_mem_range_scalar.trans TauCeti.mem_range_scalar_fin_two_iff

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix

variable {G R : Type*} [Group G] [CommRing R] [NoZeroDivisors R] {ρ : G →* GL (Fin 2) R} {p : ℕ}

/-- **A central element of order `p`.** If a group with a central element of order `p` has a
faithful two-dimensional representation over a commutative ring without zero divisors of
characteristic `p`, then it is commutative: the central element acts by a nonscalar matrix, and
matrices commuting with that matrix commute. -/
theorem isMulCommutative_of_mem_center_of_orderOf_eq_fin_two [Fact p.Prime] [CharP R p]
    (hρ : Function.Injective ρ) {z : G} (hz : z ∈ Subgroup.center G) (hp : orderOf z = p) :
    IsMulCommutative G := by
  have hz1 : z ≠ 1 := fun h ↦ (Fact.out : p.Prime).ne_one (by rw [← hp, h, orderOf_one])
  -- A scalar matrix of order dividing `p` is the identity.
  have hs : (ρ z : Matrix (Fin 2) (Fin 2) R) ∉ Set.range (scalar (Fin 2)) := by
    rintro ⟨r, hr⟩
    have hz : (ρ z : Matrix (Fin 2) (Fin 2) R) ^ p = 1 := by
      simp [← Units.val_pow_eq_pow_val, ← map_pow, orderOf_dvd_iff_pow_eq_one.1 hp.dvd]
    have hr1 : r = 1 := eq_one_of_pow_expChar_pow_eq_one (p := p) (n := 1) <|
      (scalar_inj (n := Fin 2)).1 (by simp only [pow_one, map_pow, hr, hz, map_one])
    exact hz1 (hρ (Units.ext (by simp only [← hr, hr1, map_one, Units.val_one])))
  have hc (g : G) : Commute (ρ z : Matrix (Fin 2) (Fin 2) R) (ρ g) :=
    Commute.units_val (((commute_iff_eq z g).2 (Subgroup.mem_center_iff.1 hz g).symm).map ρ)
  exact .of_comm fun g h ↦ hρ (by
    simpa only [map_mul] using
      (Commute.units_val_iff.1 (commute_of_commute_fin_two hs (hc g) (hc h))).eq)

/-- In characteristic two, a group with a faithful two-dimensional representation over a
commutative ring without zero divisors and a normal subgroup of order two is commutative. -/
theorem isMulCommutative_of_normal_of_natCard_eq_two_fin_two [CharP R 2] (hρ : Function.Injective ρ)
    {H : Subgroup G} [H.Normal] (hH : Nat.card H = 2) : IsMulCommutative G := by
  -- The nontrivial element of `H` is the only one, so every conjugation fixes it.
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).1 hH
  refine isMulCommutative_of_mem_center_of_orderOf_eq_fin_two (p := 2) hρ (z := z)
    (Subgroup.mem_center_iff.2 fun g ↦ ?_) ?_
  · have h := congrArg Subtype.val (huniq (MulAut.conjNormal g z) (by simpa using hz))
    rwa [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at h
  · rw [Subgroup.orderOf_coe]
    exact orderOf_eq_prime (by rw [← hH, pow_card_eq_one']) hz

end TauCeti
