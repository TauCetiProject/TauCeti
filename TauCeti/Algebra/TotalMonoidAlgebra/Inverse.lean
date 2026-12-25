/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.Algebra.TotalMonoidAlgebra.Basic

/-!
# Units of total additive monoid algebras

Let `R` be a ring and `M` an additive commutative monoid with finite decompositions
(`Finset.HasAntidiagonal M`), and assume

* (S) `0` is the only additive unit of `M`, that is `a + b = 0` only for `a = b = 0`;
* (U) `a + b = b` only for `a = 0`.

Then a series `x ∈ R⟦M⟧` is a unit exactly when its constant coefficient `x(0)` is a unit of `R`
(`TotalAddMonoidAlgebra.isUnit_iff_constantCoeff`), so for a local ring `R` the ring `R⟦M⟧` is
local (`TotalAddMonoidAlgebra.isLocalRing`), with maximal ideal the series whose constant
coefficient lies in the maximal ideal of `R` (`IsLocalRing.maximalIdeal_comap` applied to the local
homomorphism `TotalAddMonoidAlgebra.constantCoeff`). Every cancellative monoid satisfies (U), so
this covers monoids of exponents such as `ℕ`, `ι →₀ ℕ`, or the totally positive elements of a
lattice in a totally real field together with `0`; for cancellative `M` the local structure is an
instance.

The inverse is constructed coefficient by coefficient, by recursion along the relation "`b` is a
proper summand of `m`", that is `m = a + b` with `a ≠ 0`. By (S) this relation is transitive, by
(U) it is irreflexive, and every `m` has only finitely many proper summands; so the number of
proper summands strictly decreases along it. This follows the construction of
`MvPowerSeries.invOfUnit` in Mathlib, where the recursion runs along the order of `σ →₀ ℕ`.

Both hypotheses are needed, for every nonzero ring `R`. In `ZMod 2`, which satisfies (U) but not
(S), the series `1 + single 1 1` has constant coefficient `1` and is a zero divisor:
`(1 + single 1 1) * (1 - single 1 1) = 0`. In `{0, a}` with `a + a = a`, which satisfies (S) but
not (U), the series `1 - single a 1` has constant coefficient `1` and kills `single a 1`.

## Main results

* `TotalAddMonoidAlgebra.isUnit_iff_constantCoeff`: under (S) and (U), a series is a unit if and
  only if its constant coefficient is a unit.
* `TotalAddMonoidAlgebra.isLocalHom_constantCoeff`: under (S) and (U), the constant coefficient is a
  local ring homomorphism.
* `TotalAddMonoidAlgebra.isLocalRing`: under (S) and (U), `R⟦M⟧` is local when `R` is.
-/

public section

open Finset

namespace TotalAddMonoidAlgebra

variable {R M : Type*}

/-! ### Proper summands -/

section ProperSummands

variable [AddCommMonoid M] [HasAntidiagonal M] [DecidableEq M]

/-- The proper summands of `m`: the `b` with `m = a + b` for some `a ≠ 0`. -/
private def properSummands (m : M) : Finset M :=
  {p ∈ antidiagonal m | p.1 ≠ 0}.image Prod.snd

private theorem mem_properSummands {b m : M} : b ∈ properSummands m ↔ ∃ a ≠ 0, a + b = m := by
  simp [properSummands, and_comm]

/-- Under (S) and (U), passing to a proper summand strictly decreases the number of proper
summands. -/
private theorem card_properSummands_lt [Subsingleton (AddUnits M)]
    (hM : ∀ a b : M, a + b = b → a = 0) {a b m : M} (ha : a ≠ 0) (h : a + b = m) :
    #(properSummands b) < #(properSummands m) := by
  refine card_lt_card <| (ssubset_iff_of_subset fun c hc ↦ ?_).2
    ⟨b, mem_properSummands.2 ⟨a, ha, h⟩, fun hb ↦ ?_⟩
  · obtain ⟨d, -, rfl⟩ := mem_properSummands.1 hc
    exact mem_properSummands.2 ⟨a + d, fun had ↦ ha (add_eq_zero.1 had).1, by rw [add_assoc, h]⟩
  · obtain ⟨c, hc, hcb⟩ := mem_properSummands.1 hb
    exact hc (hM c b hcb)

end ProperSummands

/-! ### The inverse of a series with invertible constant coefficient -/

section Ring

variable [Ring R] [AddCommMonoid M] [HasAntidiagonal M] [DecidableEq M]

/-- The coefficients of a right inverse of `x`, given an inverse `u` of its constant coefficient:
`v(0) = u` and `v(m) = -u ∑ x(a) v(b)`, the sum over the decompositions `m = a + b` in which `b`
has fewer proper summands than `m`. -/
private noncomputable def invCoeff (u : R) (x : TotalAddMonoidAlgebra R M) (m : M) : R :=
  if m = 0 then u
  else -u * ∑ p ∈ antidiagonal m,
    if _ : #(properSummands p.2) < #(properSummands m) then x.coeff p.1 * invCoeff u x p.2 else 0
termination_by #(properSummands m)

/-- A right inverse of `x`, given an inverse `u` of its constant coefficient. -/
private noncomputable def invOfUnit (x : TotalAddMonoidAlgebra R M) (u : Rˣ) :
    TotalAddMonoidAlgebra R M :=
  ofCoeff (invCoeff (↑u⁻¹ : R) x)

private theorem coeff_invOfUnit (x : TotalAddMonoidAlgebra R M) (u : Rˣ) (m : M) :
    (invOfUnit x u).coeff m = if m = 0 then ↑u⁻¹
      else -↑u⁻¹ * ∑ p ∈ antidiagonal m, if _ : #(properSummands p.2) < #(properSummands m) then
        x.coeff p.1 * (invOfUnit x u).coeff p.2 else 0 := by
  simp only [invOfUnit, coeff_ofCoeff]
  rw [invCoeff]

private theorem coeff_invOfUnit_zero (x : TotalAddMonoidAlgebra R M) (u : Rˣ) :
    (invOfUnit x u).coeff 0 = ↑u⁻¹ := by
  simp [coeff_invOfUnit]

variable [Subsingleton (AddUnits M)]

private theorem mul_invOfUnit (hM : ∀ a b : M, a + b = b → a = 0)
    (x : TotalAddMonoidAlgebra R M) (u : Rˣ) (h : x.coeff 0 = u) : x * invOfUnit x u = 1 := by
  ext m
  by_cases hm : m = 0
  · subst hm
    rw [← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply, h,
      coeff_invOfUnit_zero, Units.mul_inv, coeff_one_zero]
  have h0 : ((0 : M), m) ∈ antidiagonal m := mem_antidiagonal.2 (zero_add m)
  -- Away from `(0, m)`, the condition in the recursion holds, and it fails at `(0, m)`.
  have hsum : ∑ p ∈ antidiagonal m, (if _ : #(properSummands p.2) < #(properSummands m) then
      x.coeff p.1 * (invOfUnit x u).coeff p.2 else 0) =
        ∑ p ∈ (antidiagonal m).erase (0, m), x.coeff p.1 * (invOfUnit x u).coeff p.2 := by
    rw [← add_sum_erase _ _ h0, dite_eq_right_of_eq_false (eq_false (lt_irrefl _)), zero_add]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp0, hp⟩ := mem_erase.1 hp
    have hp1 : p.1 ≠ 0 := fun h1 ↦ hp0 <| Prod.ext h1 <| by
      simpa [h1] using mem_antidiagonal.1 hp
    exact dite_eq_left_of_eq_true (eq_true (card_properSummands_lt hM hp1 (mem_antidiagonal.1 hp)))
  rw [coeff_mul, ← add_sum_erase _ _ h0, coeff_invOfUnit, ite_eq_right hm, hsum, h, ← mul_assoc,
    mul_neg, Units.mul_inv, neg_one_mul, neg_add_cancel]
  simp [one_def, hm]

/-- Under (S) and (U), a series over a ring is a unit if and only if its constant coefficient is a
unit. -/
theorem isUnit_iff_constantCoeff (hM : ∀ a b : M, a + b = b → a = 0)
    {x : TotalAddMonoidAlgebra R M} : IsUnit x ↔ IsUnit (constantCoeff x) := by
  refine ⟨fun h ↦ h.map constantCoeff, fun ⟨u, hu⟩ ↦ ?_⟩
  -- The right inverse `v` of `x` has the unit constant coefficient `u⁻¹`, hence a right inverse
  -- `w`; then `x = x * (v * w) = w`, so `v` is also a left inverse of `x`.
  have hv := mul_invOfUnit hM x u (by simpa using hu.symm)
  have hw := mul_invOfUnit hM (invOfUnit x u) u⁻¹ (coeff_invOfUnit_zero x u)
  have hxw : x = invOfUnit (invOfUnit x u) u⁻¹ :=
    calc x = x * (invOfUnit x u * invOfUnit (invOfUnit x u) u⁻¹) := by rw [hw, mul_one]
      _ = _ := by rw [← mul_assoc, hv, one_mul]
  exact isUnit_iff_exists.2 ⟨invOfUnit x u, hv, (congrArg (invOfUnit x u * ·) hxw).trans hw⟩

/-- Under (S) and (U), the constant coefficient `R⟦M⟧ → R` is a local ring homomorphism. -/
theorem isLocalHom_constantCoeff (hM : ∀ a b : M, a + b = b → a = 0) :
    IsLocalHom (constantCoeff : TotalAddMonoidAlgebra R M →+* R) :=
  ⟨fun _ ↦ (isUnit_iff_constantCoeff hM).2⟩

/-- For a cancellative `M` in which `0` is the only additive unit, such as `ℕ`, `ι →₀ ℕ` or a
submonoid of the totally positive elements of a field together with `0`, the constant coefficient
is a local ring homomorphism. -/
instance instIsLocalHomConstantCoeff [IsRightCancelAdd M] :
    IsLocalHom (constantCoeff : TotalAddMonoidAlgebra R M →+* R) :=
  isLocalHom_constantCoeff fun _ _ ↦ add_eq_right.1

end Ring

/-! ### Local rings -/

section CommRing

variable [CommRing R] [IsLocalRing R] [AddCommMonoid M] [HasAntidiagonal M] [DecidableEq M]
  [Subsingleton (AddUnits M)]

/-- Under (S) and (U), the total additive monoid algebra over a local ring is local. Its maximal
ideal is the preimage of the maximal ideal of `R` under the constant coefficient, by
`IsLocalRing.maximalIdeal_comap` and `TotalAddMonoidAlgebra.isLocalHom_constantCoeff`. -/
theorem isLocalRing (hM : ∀ a b : M, a + b = b → a = 0) :
    IsLocalRing (TotalAddMonoidAlgebra R M) :=
  .of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    simpa [isUnit_iff_constantCoeff hM] using
      IsLocalRing.isUnit_or_isUnit_one_sub_self (constantCoeff x)

/-- For a cancellative `M` in which `0` is the only additive unit, the total additive monoid
algebra over a local ring is local. -/
instance instIsLocalRing [IsRightCancelAdd M] : IsLocalRing (TotalAddMonoidAlgebra R M) :=
  isLocalRing fun _ _ ↦ add_eq_right.1

end CommRing

end TotalAddMonoidAlgebra
