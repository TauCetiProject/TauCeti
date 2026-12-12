/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.Cast.Basic
-- Proof-only: Bézout's identity for `Finset.gcd` over the Euclidean domain `ℤ`.
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Bézout's identity for a finite family of natural numbers

Natural numbers `f i`, `i ∈ s`, have greatest common divisor `1` in `ℕ` if and only if some
integer combination of them is `1`. Mathlib's `Finset.gcd_eq_sum_mul` gives the forward direction
for the gcd computed in `ℤ`; this file transfers it to the gcd in `ℕ`, where the hypothesis is
usually established, for instance by `Finset.gcd_div_eq_one`.

An element of a monoid has power one for the greatest common divisor of `f i`, `i ∈ s`, exactly
when it has power one for every `f i` (`Finset.pow_gcd_eq_one`), the finite form of Mathlib's
`pow_gcd_eq_one` for two exponents.

## Main results

* `Finset.gcd_eq_one_iff_exists_sum_natCast_mul_eq_one`: `s.gcd f = 1` in `ℕ` if and only if
  `∑ i ∈ s, f i * c i = 1` for some `c : ι → ℤ`.
* `Finset.natCast_gcd`: the gcd in `ℕ` of natural numbers, cast to `ℤ`, is their gcd in `ℤ`.
* `Finset.pow_gcd_eq_one`: `a ^ s.gcd f = 1` if and only if `a ^ f i = 1` for every `i ∈ s`.
* `Finset.gcd_update_sub`: subtracting `f i` from `f j` (`i ∈ s`, `i ≠ j`, `f i ≤ f j`)
  leaves `s.gcd f` unchanged.
-/

public section

namespace Finset

/-- Bézout's identity for natural numbers: `f i`, `i ∈ s`, have greatest common divisor `1` if
and only if some integer combination `∑ i ∈ s, f i * c i` is `1`. -/
theorem gcd_eq_one_iff_exists_sum_natCast_mul_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℕ} :
    s.gcd f = 1 ↔ ∃ c : ι → ℤ, ∑ i ∈ s, (f i : ℤ) * c i = 1 := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := s.gcd_eq_sum_mul fun i => (f i : ℤ)
    refine ⟨c, hc ▸ Int.eq_one_of_dvd_one Int.finsetGcd_nonneg ?_⟩
    -- The gcd in `ℤ` divides every `f i`, hence also their gcd `1` in `ℕ`.
    rw [← Nat.cast_one, ← h]
    exact Int.dvd_natCast.2 <| Finset.dvd_gcd fun i hi => Int.dvd_natCast.1 (Finset.gcd_dvd hi)
  · -- The gcd in `ℕ` divides every `f i`, hence also the combination `1`.
    refine Nat.dvd_one.1 <| Int.natCast_dvd_natCast.1 ?_
    rw [Nat.cast_one, ← hc]
    exact Finset.dvd_sum fun i hi => (Int.natCast_dvd_natCast.2 (Finset.gcd_dvd hi)).mul_right _

/-- The greatest common divisor in `ℕ` of natural numbers `f i`, `i ∈ s`, cast to `ℤ`, is their
greatest common divisor in `ℤ`. -/
@[simp, norm_cast]
theorem natCast_gcd {ι : Type*} {s : Finset ι} {f : ι → ℕ} :
    ((s.gcd f : ℕ) : ℤ) = s.gcd (fun i ↦ (f i : ℤ)) :=
  Int.dvd_antisymm (Int.natCast_nonneg _) Int.finsetGcd_nonneg
    (Finset.dvd_gcd fun _ hi ↦ Int.natCast_dvd_natCast.2 (Finset.gcd_dvd hi))
    (Int.dvd_natCast.2 <| Finset.dvd_gcd fun _ hi ↦ Int.dvd_natCast.1 (Finset.gcd_dvd hi))

/-- An element of a monoid has power one for the greatest common divisor of the exponents `f i`,
`i ∈ s`, exactly when it has power one for each of them. -/
theorem pow_gcd_eq_one {M ι : Type*} [Monoid M] (a : M) {s : Finset ι} {f : ι → ℕ} :
    a ^ s.gcd f = 1 ↔ ∀ i ∈ s, a ^ f i = 1 := by
  simp only [← orderOf_dvd_iff_pow_eq_one, Finset.dvd_gcd_iff]

/-- Subtracting `f i` from `f j` (`i ∈ s`, `i ≠ j`, `f i ≤ f j`) leaves the greatest common
divisor of a finite family of natural numbers over `s` unchanged. -/
theorem gcd_update_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) {i j : ι}
    (hi : i ∈ s) (hij : i ≠ j) (hle : f i ≤ f j) :
    s.gcd (Function.update f j (f j - f i)) = s.gcd f := by
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun k hk ↦ ?_) (Finset.dvd_gcd fun k hk ↦ ?_)
  · by_cases hkj : k = j
    · subst hkj
      have hk' := Finset.gcd_dvd hk (f := Function.update f k (f k - f i))
      have hi' := Finset.gcd_dvd hi (f := Function.update f k (f k - f i))
      rw [Function.update_self] at hk'
      rw [Function.update_of_ne hij] at hi'
      simpa [Nat.sub_add_cancel hle] using Nat.dvd_add hk' hi'
    · simpa [hkj] using Finset.gcd_dvd hk (f := Function.update f j (f j - f i))
  · by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self]
      exact Nat.dvd_sub (Finset.gcd_dvd hk) (Finset.gcd_dvd hi)
    · simpa [hkj] using Finset.gcd_dvd hk (f := f)

end Finset
