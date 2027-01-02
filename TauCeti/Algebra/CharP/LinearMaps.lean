/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Nilpotent.Defs
-- Non-public: `TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one` is the ring-level dictionary
-- between `p`-power order and unipotence, read here in an endomorphism algebra.
import TauCeti.Algebra.CharP.Unipotent
-- Non-public: `TauCeti.exists_one_add_pow_eq_one_of_natCast_eq_zero` gives the converse, that a
-- unipotent endomorphism has `p`-power order in characteristic `p`, and
-- `Nat.Prime.dvd_sub_one_pow_of_pow_eq_one` is the divisibility behind unipotence on a module
-- killed by `p`.
import TauCeti.Algebra.Ring.SubOnePow
-- Non-public: `expChar_of_injective_algebraMap`, together with the faithfulness of the action of
-- `k` on the endomorphisms of a nonzero module, transfers the exponential characteristic of `k` to
-- `Module.End k V`; that faithfulness is `Module.IsTorsionFree.to_faithfulSMul` applied to the
-- torsion-freeness of a module over a division semiring.
import Mathlib.Algebra.Algebra.Basic
-- Non-public: `Algebra.lmul_injective` embeds an algebra into its linear endomorphisms, which
-- transfers its exponential characteristic to `Module.End R A`.
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Unipotent endomorphisms and `p`-power order in characteristic `p`

The endomorphism algebra of a nonzero vector space over a field `k` of exponential characteristic
`p` has the same exponential characteristic, because `k` acts faithfully on it, so an operator of
`p`-power order is unipotent: this is the ring-level
`TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one` read in `Module.End k V`.  Over a zero
vector space the conclusion is vacuous, every endomorphism being `0`, so no nontriviality hypothesis
is needed.

Mathlib records the characteristic of an endomorphism algebra in
`Mathlib/Algebra/CharP/LinearMaps.lean`, whose `Module.charP_end` transfers a prime characteristic
along a non-torsion element; the exponential characteristic of a vector space needs no such element.
The same holds for an `R`-algebra `A` acting on itself: left multiplication `Algebra.lmul` embeds
`A` into `Module.End R A`, so the two have the same characteristic and exponential characteristic.

## Main results

* `Module.End.instCharP`: the endomorphisms `Module.End R A` of an `R`-algebra `A` have the
  characteristic of `A`.
* `Module.End.instExpChar`: the endomorphisms `Module.End R A` of an `R`-algebra `A` have the
  exponential characteristic of `A`.
* `Module.charP_end_of_nsmul_eq_zero`: the endomorphisms of a nontrivial module killed by
  a prime `ℓ` have characteristic `ℓ`.
* `Module.nsmul_eq_zero_of_natCast_eq_zero`: every element of a module over a semiring `A` in which
  `(p : A) = 0` is killed by `p`.
* `Module.nsmul_eq_zero_of_natCast_eq_zero_of_injective`: so is every element of an additive monoid
  embedding into such a module.
* `Module.eq_zero_of_nsmul_eq_zero_of_coprime`: a submonoid of such a module has no `n`-torsion for
  `n` prime to `p`.
* `Module.zsmul_eq_zsmul_of_modEq`: integers which are congruent modulo `p` act in the same way on a
  module over a semiring `A` in which `(p : A) = 0`.
* `Module.End.isNilpotent_sub_one_of_pow_expChar_pow_eq_one`: an endomorphism of `p`-power order of
  a vector space over a field of exponential characteristic `p` is unipotent.
* `Module.End.sub_one_pow_prime_pow_eq_zero`: over any ring, if a prime `p` kills the module and
  `f ^ p ^ n = 1`, then `(f - 1) ^ p ^ n = 0`.
* `Module.End.exists_pow_char_pow_eq_one_of_isNilpotent_sub_one`: conversely, in characteristic
  `p` a unipotent endomorphism has `p`-power order.
-/

public section

namespace Module.End

/-- The `R`-linear endomorphisms of an `R`-algebra `A` have the characteristic of `A`,
since left multiplication `Algebra.lmul` embeds `A` into `Module.End R A`. -/
instance instCharP {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (p : ℕ)
    [CharP A p] : CharP (Module.End R A) p :=
  charP_of_injective_ringHom (f := (Algebra.lmul R A).toRingHom) Algebra.lmul_injective p

/-- The `R`-linear endomorphisms of an `R`-algebra `A` have the exponential characteristic of `A`,
since left multiplication `Algebra.lmul` embeds `A` into `Module.End R A`. -/
instance instExpChar {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (p : ℕ)
    [ExpChar A p] : ExpChar (Module.End R A) p :=
  expChar_of_injective_ringHom (f := (Algebra.lmul R A).toRingHom) Algebra.lmul_injective p

/-- **On a module killed by a prime `p`, an endomorphism of `p`-power order is unipotent**, over any
ring of scalars: if `f ^ p ^ n = 1`, then `(f - 1) ^ p ^ n = 0`. -/
theorem sub_one_pow_prime_pow_eq_zero {A M : Type*} [Semiring A] [AddCommGroup M] [Module A M]
    {p n : ℕ} (hp : p.Prime) (hM : ∀ m : M, p • m = 0) {f : Module.End A M} (h : f ^ p ^ n = 1) :
    (f - 1) ^ p ^ n = 0 := by
  have hp0 : (p : Module.End A M) = 0 := LinearMap.ext fun m ↦ by simp [hM]
  simpa [hp0] using hp.dvd_sub_one_pow_of_pow_eq_one h

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **In exponential characteristic `p`, an endomorphism of `p`-power order is unipotent.** Over a
nonzero vector space this is the ring-level
`TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one` read in the endomorphism algebra, whose
exponential characteristic is that of `k` because `k` acts faithfully on it; over a zero vector
space every endomorphism is `0`. -/
theorem isNilpotent_sub_one_of_pow_expChar_pow_eq_one {p n : ℕ} [ExpChar k p]
    {f : Module.End k V} (h : f ^ p ^ n = 1) : IsNilpotent (f - 1) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨0, LinearMap.ext fun x => Subsingleton.elim _ _⟩
  · have : ExpChar (Module.End k V) p :=
      expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (Module.End k V)) p
    exact TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one h

/-- **In characteristic `p`, a unipotent endomorphism has `p`-power order**: this is
`TauCeti.exists_one_add_pow_eq_one_of_natCast_eq_zero` read in the endomorphism algebra, where `p`
vanishes. For `p = 0` the conclusion is the tautology `f ^ 0 = 1`. -/
theorem exists_pow_char_pow_eq_one_of_isNilpotent_sub_one {p : ℕ} [CharP k p]
    {f : Module.End k V} (h : IsNilpotent (f - 1)) : ∃ n : ℕ, f ^ p ^ n = 1 := by
  have hp : (p : Module.End k V) = 0 := by
    rw [← map_natCast (algebraMap k (Module.End k V)), CharP.cast_eq_zero, map_zero]
  simpa using TauCeti.exists_one_add_pow_eq_one_of_natCast_eq_zero hp h

end Module.End

/-- A nontrivial module over a semiring `A` whose elements are all killed by a prime `ℓ`
has endomorphism semiring of characteristic `ℓ`. -/
theorem Module.charP_end_of_nsmul_eq_zero {A S : Type*} [Semiring A] [AddCommMonoid S]
    [Module A S] [Nontrivial S] {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ s : S, ℓ • s = 0) :
    CharP (Module.End A S) ℓ := by
  rw [CharP.charP_iff_prime_eq_zero hℓ]
  ext s
  rw [natCast_apply_eq_smul, LinearMap.zero_apply]
  exact hkill s

/-- Every element of a module over a semiring `A` in which `(p : A) = 0` is killed by `p`. -/
theorem Module.nsmul_eq_zero_of_natCast_eq_zero {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] {p : ℕ} (hp : (p : A) = 0) (m : M) : p • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul A, hp, zero_smul]

/-- If `(p : A) = 0`, then every element of an additive monoid that embeds into a module over the
semiring `A` is killed by `p`. -/
theorem Module.nsmul_eq_zero_of_natCast_eq_zero_of_injective {A M V : Type*} [Semiring A]
    [AddMonoid M] [AddCommMonoid V] [Module A V] {p : ℕ} (hp : (p : A) = 0) {f : M →+ V}
    (hf : Function.Injective f) (m : M) : p • m = 0 :=
  hf <| by rw [map_nsmul, Module.nsmul_eq_zero_of_natCast_eq_zero hp, map_zero]

/-- If `(p : A) = 0` and `n` is prime to `p`, then an additive monoid that embeds into a module over
the semiring `A` has no `n`-torsion. -/
theorem Module.eq_zero_of_nsmul_eq_zero_of_coprime {A M V : Type*} [Semiring A] [AddMonoid M]
    [AddCommMonoid V] [Module A V] {p n : ℕ} (hp : (p : A) = 0) (hpn : p.Coprime n) {f : M →+ V}
    (hf : Function.Injective f) (m : M) (hm : n • m = 0) : m = 0 :=
  (nsmul_eq_zero_iff_of_coprime hpn).1
    ⟨Module.nsmul_eq_zero_of_natCast_eq_zero_of_injective hp hf m, hm⟩

/-- An integer multiple of an element of a module over a semiring `A` in which `(p : A) = 0`
only depends on the residue of the integer modulo `p`. -/
theorem Module.zsmul_eq_zsmul_of_modEq {A M : Type*} [Semiring A] [AddCommGroup M] [Module A M]
    {p : ℕ} (hp : (p : A) = 0) {m n : ℤ} (h : m ≡ n [ZMOD p]) (x : M) : m • x = n • x := by
  obtain ⟨c, hc⟩ := h.dvd
  rw [eq_add_of_sub_eq' hc, add_zsmul, mul_zsmul, natCast_zsmul,
    Module.nsmul_eq_zero_of_natCast_eq_zero hp, add_zero]
