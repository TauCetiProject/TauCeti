/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-!
# Roots of unity of `ℚ_p` for an odd prime `p`

For an odd prime `p`, the field `ℚ_p` contains no primitive `p`-th root of unity, because the
cyclotomic polynomial `Φ_p` is irreducible of degree `p - 1 > 1` over `ℚ_p`. Hence the group of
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

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- **For an odd prime `p`, the field `ℚ_[p]` has no nontrivial `p`-power root of unity.** A
primitive `p`-th root of unity would be a root of `Φ_p`, which is irreducible of degree
`p - 1 > 1` over `ℚ_[p]`. -/
theorem pPowerRootsOfUnity_ratPadic_eq_bot (hp : p ≠ 2) : pPowerRootsOfUnity p ℚ_[p] = ⊥ := by
  have hno : ∀ ζ : ℚ_[p], ¬ IsPrimitiveRoot ζ (p ^ (0 + 1)) := by
    intro ζ hζ
    rw [zero_add, pow_one] at hζ
    have hirr := irreducible_cyclotomic_prime_pow_ratPadic p 1
    rw [pow_one] at hirr
    have hdeg := degree_eq_one_of_irreducible_of_root hirr
      (hζ.isRoot_cyclotomic (Fact.out : p.Prime).pos)
    have h1 : (cyclotomic p ℚ_[p]).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (by simpa using hdeg)
    rw [natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)] at h1
    have h2 := (Fact.out : p.Prime).two_le
    omega
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p ℚ_[p] x).1 hx
  have hx1 : (x : ℚ_[p]) ^ p ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one]
  have h := pow_prime_pow_eq_one_of_forall_not_isPrimitiveRoot (k := 0) (Fact.out : p.Prime)
    hno hx1
  exact Units.ext (by simpa using h)

/-- **For an odd prime `p`, the roots of unity of `ℚ_[p]` form a group of order `p - 1`.** -/
theorem natCard_torsion_units_ratPadic (hp : p ≠ 2) :
    Nat.card (CommGroup.torsion ℚ_[p]ˣ) = p - 1 := by
  rw [natCard_torsion_units ℚ_[p], Padic.natCard_residueField, _root_.Padic.ringChar_residueField,
    pPowerRootsOfUnity_ratPadic_eq_bot hp, Subgroup.card_bot, mul_one]

/-- **For an odd prime `p`, there is exactly one homomorphism from the roots of unity of `ℚ_[p]`
to a monoid `H` in which every element has `p`-th power `1`**, namely the trivial one: the source
has order `p - 1`, which is prime to `p`. -/
theorem subsingleton_monoidHom_torsion_units_ratPadic {H : Type*} [Monoid H] (hp : p ≠ 2)
    (hH : ∀ h : H, h ^ p = 1) : Subsingleton (CommGroup.torsion ℚ_[p]ˣ →* H) := by
  have hc : p.Coprime (Nat.card (CommGroup.torsion ℚ_[p]ˣ)) := by
    rw [natCard_torsion_units_ratPadic hp]
    exact (Nat.coprime_self_sub_right (Fact.out : p.Prime).one_lt.le).2 (Nat.coprime_one_right p)
  have key (φ : CommGroup.torsion ℚ_[p]ˣ →* H) : φ = 1 := by
    ext g
    rw [MonoidHom.one_apply]
    refine (pow_eq_one_iff_of_coprime hc).1 ⟨hH _, ?_⟩
    rw [← map_pow, pow_card_eq_one', map_one]
  exact ⟨fun φ ψ ↦ (key φ).trans (key ψ).symm⟩

end TauCeti
