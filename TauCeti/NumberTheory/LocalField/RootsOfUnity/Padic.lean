/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Roots of unity of `ℚ_p` for an odd prime `p`

For an odd prime `p`, all `p`-power roots of unity of `ℚ_p` lie in the first principal-unit
group. The valuation bound excludes nontrivial `p`-power torsion there. Hence the group of
roots of unity of `ℚ_p` has order `p - 1`, and every homomorphism from it to a monoid in which
every element has `p`-th power `1` is trivial.

## Main results

* `TauCeti.pPowerRootsOfUnity_ratPadic_eq_bot`: for odd `p`, the `p`-power roots of unity of
  `ℚ_p` are trivial.
* `TauCeti.natCard_torsion_units_ratPadic`: for odd `p`, the roots of unity of `ℚ_p` form a
  group of order `p - 1`.
* `TauCeti.subsingleton_monoidHom_torsion_units_ratPadic`: for odd `p`, every homomorphism from
  the roots of unity of `ℚ_p` to a monoid in which every element has `p`-th power `1` is trivial.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section

open IsLocalRing ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- **For an odd prime `p`, the field `ℚ_[p]` has no nontrivial `p`-power root of unity.** The
valuation of `p` is `1 < p - 1`, so the first principal-unit group has no such torsion. -/
@[simp]
theorem pPowerRootsOfUnity_ratPadic_eq_bot (hp : p ≠ 2) : pPowerRootsOfUnity p ℚ_[p] = ⊥ := by
  refine (disjoint_pPowerRootsOfUnity_unitFiltration (i := 1)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_).eq_bot_of_le
      pPowerRootsOfUnity_le_unitFiltration_one
  rw [_root_.Padic.natCastValuation_self, mul_one]
  have h := (Fact.out : p.Prime).two_le
  omega

/-- **For an odd prime `p`, the roots of unity of `ℚ_[p]` form a group of order `p - 1`.** -/
@[simp high]
theorem natCard_torsion_units_ratPadic (hp : p ≠ 2) :
    Nat.card (CommGroup.torsion ℚ_[p]ˣ) = p - 1 := by
  rw [natCard_torsion_units ℚ_[p], Padic.natCard_residueField, _root_.Padic.ringChar_residueField,
    pPowerRootsOfUnity_ratPadic_eq_bot hp, Subgroup.card_bot, mul_one]

/-- **For an odd prime `p`, there is exactly one homomorphism from the roots of unity of `ℚ_[p]`
to a monoid `H` in which every element has `p`-th power `1`**, namely the trivial one: the source
has order `p - 1`, which is prime to `p`. -/
theorem subsingleton_monoidHom_torsion_units_ratPadic {H : Type*} [Monoid H] (hp : p ≠ 2)
    (hH : ∀ h : H, h ^ p = 1) : Subsingleton (CommGroup.torsion ℚ_[p]ˣ →* H) := by
  refine Nat.Coprime.subsingleton_monoidHom ?_ hH
  rw [natCard_torsion_units_ratPadic hp]
  exact (Nat.coprime_self_sub_right (Fact.out : p.Prime).one_lt.le).2 (Nat.coprime_one_right p)

end TauCeti
