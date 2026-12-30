/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.GroupTheory.Divisible.Torsion
import TauCeti.Algebra.Group.Primary.Basic

/-!
# Prüfer groups in the rational circle

For any natural `p`, `TauCeti.ratCirclePrimaryComponent p` is the `p`-primary component
of `ℚ/ℤ`.
When `p` is prime this is the Prüfer `p`-group. It is divisible for every `p`.
For every nonzero modulus `m` dividing a power of `p`, the canonical rational-circle character
identifies `ZMod m` with the subgroup killed by `m`.

## Main definitions

* `TauCeti.ratCirclePrimaryComponent`: the `p`-primary component of the rational circle.
* `ZMod.toRatCirclePrimaryComponent`: the cyclic map for any modulus dividing a power of
  `p`.

## Main results

* `TauCeti.isDivisible_ratCirclePrimaryComponent`: every primary component of the rational
  circle is divisible.
* `ZMod.toRatCirclePrimaryComponent_injective`, `ZMod.range_toRatCirclePrimaryComponent`:
  for nonzero modulus `m`, the cyclic map is injective with image the subgroup killed by `m`.
* `TauCeti.ratCirclePrimaryComponent.bijective_nsmul_iff`: multiplication by `n` is
  bijective exactly when `p` and `n` are coprime.

For primes `p` and `n`, tensoring the two-term free resolution of `ℤ/n` with the Prüfer
`p`-group gives this multiplication map as differential. Divisibility makes it surjective,
so the complex is acyclic exactly when the primes differ. At equal primes the kernel
is the image of the cyclic embedding above.
-/

public section

namespace TauCeti

open AddSubgroup

/-- The `p`-primary component of `ℚ/ℤ`; for prime `p`, this is the Prüfer `p`-group. -/
abbrev ratCirclePrimaryComponent (p : ℕ) := AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p

/-- Every primary component of the rational circle is divisible. -/
theorem isDivisible_ratCirclePrimaryComponent (p : ℕ) :
    (ratCirclePrimaryComponent p).IsDivisible := by
  exact AddCommGroup.isDivisible_primaryComponent p

end TauCeti

namespace ZMod

open TauCeti AddSubgroup

/-- The canonical cyclic map into the `p`-primary component for a modulus dividing a power
of `p`. It sends the residue of `k` to the class of `k / m` for nonzero `m`. -/
def toRatCirclePrimaryComponent (p : ℕ) {m n : ℕ} (h : m ∣ p ^ n) :
    ZMod m →+ ratCirclePrimaryComponent p :=
  (ZMod.toRatAddCircle m).codRestrict (ratCirclePrimaryComponent p) fun a ↦
    AddCommGroup.mem_primaryComponent.mpr ⟨n, by
      rw [← map_nsmul, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul, map_zero]⟩

/-- Forgetting membership in the primary component gives the rational-circle character. -/
@[simp]
theorem toRatCirclePrimaryComponent_coe (p : ℕ) {m n : ℕ} (h : m ∣ p ^ n) (a : ZMod m) :
    (toRatCirclePrimaryComponent p h a : AddCircle (1 : ℚ)) = ZMod.toRatAddCircle m a := by
  rfl

/-- The cyclic map for a modulus dividing a power of `p` is injective for nonzero modulus. -/
theorem toRatCirclePrimaryComponent_injective (p : ℕ) {m n : ℕ} [NeZero m]
    (h : m ∣ p ^ n) : Function.Injective (toRatCirclePrimaryComponent p h) :=
  fun _ _ he ↦ ZMod.toRatAddCircle_injective m (congrArg Subtype.val he)

/-- For nonzero `m` dividing a power of `p`, the cyclic image consists of the elements
of the primary component killed by `m`. -/
theorem range_toRatCirclePrimaryComponent (p : ℕ) {m n : ℕ} [NeZero m]
    (h : m ∣ p ^ n) :
    (toRatCirclePrimaryComponent p h).range = (ratCirclePrimaryComponent p)[m] := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    simp
  · intro hx
    obtain ⟨a, ha⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero m
      (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp hx))
    exact ⟨a, Subtype.ext ha⟩

/-- Only zero maps to zero when the modulus is nonzero. -/
@[simp]
theorem toRatCirclePrimaryComponent_eq_zero (p : ℕ) {m n : ℕ} [NeZero m] (h : m ∣ p ^ n)
    {a : ZMod m} : toRatCirclePrimaryComponent p h a = 0 ↔ a = 0 :=
  (toRatCirclePrimaryComponent_injective p h).eq_iff' (map_zero _)

end ZMod

namespace TauCeti.ratCirclePrimaryComponent

/-- Multiplication by `n` on the `p`-primary component of the rational circle is injective
exactly when `p` and `n` are coprime. A common prime divisor `q` gives the kernel element
represented by `1 / q`. -/
theorem injective_nsmul_iff (p n : ℕ) :
    Function.Injective (fun x : ratCirclePrimaryComponent p ↦ n • x) ↔ p.Coprime n := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ((AddCommGroup.primaryComponent.isAddPGroup _ p).nsmulEquiv h).injective⟩
  by_contra hpn
  obtain ⟨q, hq, hp, hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hpn
  let a : AddCircle (1 : ℚ) := ↑((1 : ℚ) / q)
  have ha : addOrderOf a = q := AddCircle.addOrderOf_period_div hq.pos
  let x : ratCirclePrimaryComponent p := ⟨a, 1, by
    rwa [pow_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, ha]⟩
  have hx : addOrderOf x = q :=
    (AddSubgroup.addOrderOf_mk (H := ratCirclePrimaryComponent p) a x.property).trans ha
  have hn' : n • x = 0 := by rwa [← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
  have hz : x = 0 := h (hn'.trans (nsmul_zero n).symm)
  exact hq.ne_one (by simpa [hz] using hx.symm)

/-- The multiplication differential on the `p`-primary component of the rational circle
is an isomorphism exactly for multipliers coprime to `p`. -/
theorem bijective_nsmul_iff (p n : ℕ) :
    Function.Bijective (fun x : ratCirclePrimaryComponent p ↦ n • x) ↔ p.Coprime n :=
  ⟨fun h ↦ (injective_nsmul_iff p n).mp h.1, fun h ↦
    ((AddCommGroup.primaryComponent.isAddPGroup _ p).nsmulEquiv h).bijective⟩

end TauCeti.ratCirclePrimaryComponent
