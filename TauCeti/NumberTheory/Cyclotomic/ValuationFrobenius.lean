/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Cyclotomic characters at Frobenius lifts and inertia of a valuation subring

Evaluates Mathlib's `modularCyclotomicCharacter` and `cyclotomicCharacter` on ring automorphisms
`σ : Ω ≃+* Ω` satisfying a Frobenius congruence `A.valuation (σ x - x ^ q) < 1` on a valuation
subring `A` of a field `Ω`, as well as the inertia specialization `q = 1`.

## Main results

* `TauCeti.coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one`,
  `TauCeti.modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one`,
  `TauCeti.mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one`: values and kernel
  of `modularCyclotomicCharacter` at Frobenius lifts and inertia elements when `A.valuation n = 1`.
* `TauCeti.coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one`,
  `TauCeti.cyclotomicCharacter_eq_one_of_valuation_sub_lt_one`: values of the `l`-adic
  `cyclotomicCharacter` at Frobenius lifts and inertia elements when `A.valuation l = 1`.

## Attribution

Adapted from `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.mem_ker_cyclotomicCharMod_iff`,
`New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup`, `New.IsFrob.cyclotomicChar_eq`, and
`New.cyclotomicChar_eq_one_of_mem_inertiaGroup` in
`grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from algebraically closed characteristic-0
fields to arbitrary fields with a valuation subring and stated directly for Mathlib's
`modularCyclotomicCharacter` and `cyclotomicCharacter`.
-/

public section

namespace TauCeti

variable {Ω : Type*} [Field Ω] {A : ValuationSubring Ω} {σ : Ω ≃+* Ω}

private theorem mem_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {x : Ω} (hx : x ^ n = 1) : x ∈ A :=
  (A.valuation_le_one_iff x).1 <| (pow_le_one_iff hn).1 (by rw [← map_pow, hx, map_one])

private theorem eq_of_valuation_sub_lt_one {n : ℕ} (hn : A.valuation n = 1)
    {x y : Ω} (hx : x ^ n = 1) (hy : y ^ n = 1) (hsub : A.valuation (x - y) < 1) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hxA : x ∈ A := mem_of_pow_eq_one hn0 hx
  have hyA : y ∈ A := mem_of_pow_eq_one hn0 hy
  have hn_unit : IsUnit (n : A) := (A.valuation_eq_one_iff (n : A)).2 (by simpa using hn)
  have hres : IsLocalRing.residue A ⟨x, hxA⟩ = IsLocalRing.residue A ⟨y, hyA⟩ := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact A.coe_mem_nonunits_iff.mp hsub
  exact congrArg Subtype.val <| eq_of_residue_eq_of_pow_eq_one hn_unit
    (Subtype.ext hx) (Subtype.ext hy) hres

/-- If `σ : Ω ≃+* Ω` satisfies the Frobenius congruence `A.valuation (σ x - x ^ q) < 1` on a
valuation subring `A` and `A.valuation n = 1`, then `modularCyclotomicCharacter Ω hn σ = q`. -/
theorem coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one {n q : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n Ω) = n) (hAn : A.valuation n = 1)
    (hfrob : ∀ x ∈ A, A.valuation (σ x - x ^ q) < 1) :
    (modularCyclotomicCharacter Ω hn σ : ZMod n) = q := by
  refine (modularCyclotomicCharacter.unique Ω hn σ (c := (q : ZMod n)) fun t ht ↦ ?_).symm
  have ht' : (t : Ω) ^ n = 1 := (mem_rootsOfUnity' n t).1 ht
  rw [ZMod.val_natCast, ← pow_eq_pow_mod q ht']
  exact eq_of_valuation_sub_lt_one hAn (by rw [← map_pow, ht', map_one])
    (by rw [pow_right_comm, ht', one_pow]) (hfrob t (mem_of_pow_eq_one (NeZero.ne n) ht'))

/-- An automorphism acting trivially modulo the maximal ideal of `A` lies in the kernel of
`modularCyclotomicCharacter` at any level `n` with `A.valuation n = 1`. -/
theorem modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one {n : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n Ω) = n) (hAn : A.valuation n = 1)
    (hinertia : ∀ x ∈ A, A.valuation (σ x - x) < 1) :
    modularCyclotomicCharacter Ω hn σ = 1 :=
  Units.ext <| by
    simpa only [Units.val_one, Nat.cast_one] using
      coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one (q := 1) hn hAn
        (fun x hx ↦ by simpa only [pow_one] using hinertia x hx)

/-- Under the Frobenius congruence `A.valuation (σ x - x ^ q) < 1` with `A.valuation n = 1`, `σ`
lies in the kernel of `modularCyclotomicCharacter` if and only if `q ≡ 1 [MOD n]`. -/
theorem mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one {n q : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n Ω) = n) (hAn : A.valuation n = 1)
    (hfrob : ∀ x ∈ A, A.valuation (σ x - x ^ q) < 1) :
    σ ∈ (modularCyclotomicCharacter Ω hn).ker ↔ q ≡ 1 [MOD n] := by
  rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one,
    coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hn hAn hfrob,
    ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- If `σ : Ω ≃+* Ω` satisfies `A.valuation (σ x - x ^ q) < 1` on `A` and `A.valuation l = 1` for
a prime `l`, then the `l`-adic cyclotomic character takes the value `q` at `σ`. -/
theorem coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one {l q : ℕ} [Fact l.Prime]
    [∀ i, HasEnoughRootsOfUnity Ω (l ^ i)] (hAl : A.valuation l = 1)
    (hfrob : ∀ x ∈ A, A.valuation (σ x - x ^ q) < 1) :
    (cyclotomicCharacter Ω l σ : ℤ_[l]) = q :=
  coe_cyclotomicCharacter_eq_natCast l (c := q) fun r ζ hζ ↦
    eq_of_valuation_sub_lt_one (n := l ^ r) (by rw [Nat.cast_pow, map_pow, hAl, one_pow])
      (by rw [← map_pow, hζ, map_one]) (by rw [pow_right_comm, hζ, one_pow])
      (hfrob ζ (mem_of_pow_eq_one (pow_ne_zero r (Fact.out : l.Prime).ne_zero) hζ))

/-- An automorphism acting trivially modulo the maximal ideal of `A` lies in the kernel of the
`l`-adic cyclotomic character whenever `A.valuation l = 1`. -/
theorem cyclotomicCharacter_eq_one_of_valuation_sub_lt_one {l : ℕ} [Fact l.Prime]
    (hAl : A.valuation l = 1) (hinertia : ∀ x ∈ A, A.valuation (σ x - x) < 1) :
    cyclotomicCharacter Ω l σ = 1 := by
  by_cases H : ∀ i : ℕ, ∃ ζ : Ω, IsPrimitiveRoot ζ (l ^ i)
  · have _ (i : ℕ) : HasEnoughRootsOfUnity Ω (l ^ i) := ⟨H i, rootsOfUnity.isCyclic _ _⟩
    exact Units.ext <| by
      simpa only [Units.val_one, Nat.cast_one] using
        coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one (q := 1) hAl
          (fun x hx ↦ by simpa only [pow_one] using hinertia x hx)
  · exact cyclotomicCharacter_eq_one_of_not_forall_isPrimitiveRoot l H σ

end TauCeti
