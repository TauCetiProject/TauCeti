/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Valuations that obstruct powers

Let `v : G →* Multiplicative ℤ` be a homomorphism, for example a discrete valuation on the units of
a field. If `p` does not divide the integer `v x`, then `x` is not a `p`-th power. This is the
standard way to show that a product of a root of unity and of powers of generators is not a `p`-th
power: find one generator with a suitable valuation, such that all other generators that occur
have valuation zero. Kummer theory uses this to bound the degree of an extension from below.
Valuations are read additively through `Multiplicative.toAdd`.

## Main results

* `MonoidHom.pow_ne_of_not_dvd_toAdd`: an element is not a `p`-th power if `p` does not divide its
  valuation.
* `MonoidHom.pow_ne_zpow_mul_prod_zpow`: the criterion for `ζ ^ t * ∏ i ∈ s, a i ^ k i`, where `ζ`
  has finite order and only one factor contributes to the valuation.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, arXiv:1712.04887v3, proof of Theorem 5.2 and Lemmas 5.3 and 5.4. The results here are
  the group-theoretic core of that valuation argument.
-/

public section

namespace MonoidHom

/-- An element `x` is not a `p`-th power if `p` does not divide its valuation `v x`. -/
theorem pow_ne_of_not_dvd_toAdd {G : Type*} [Monoid G] (v : G →* Multiplicative ℤ) {p : ℕ} {x : G}
    (hx : ¬ (p : ℤ) ∣ (v x).toAdd) (b : G) : b ^ p ≠ x := by
  rintro rfl
  exact hx ⟨(v b).toAdd, by simp⟩

/-- Let `ζ` have finite order, and let every factor `a i` with `i ≠ j` and nonzero weight `k i` have
valuation zero, that is, `v (a i) = 1`. If `p` does not divide `k j` times the valuation of `a j`,
then `ζ ^ t * ∏ i ∈ s, a i ^ k i` is not a `p`-th power. The index `j` must lie in `s`, since the
empty product is a `p`-th power. -/
theorem pow_ne_zpow_mul_prod_zpow {G ι : Type*} [CommGroup G] (v : G →* Multiplicative ℤ) {p : ℕ}
    {ζ : G} (hζ : IsOfFinOrder ζ) (t : ℤ) {s : Finset ι} {a : ι → G} {k : ι → ℤ} {j : ι}
    (hj : j ∈ s) (ha : ∀ i ∈ s, i ≠ j → k i ≠ 0 → v (a i) = 1)
    (hp : ¬ (p : ℤ) ∣ k j * (v (a j)).toAdd) (b : G) : b ^ p ≠ ζ ^ t * ∏ i ∈ s, a i ^ k i := by
  refine v.pow_ne_of_not_dvd_toAdd ?_ b
  have hζv : v ζ = 1 := (v.isOfFinOrder hζ).eq_one'
  have hprod : ∏ i ∈ s, v (a i) ^ k i = v (a j) ^ k j := by
    refine Finset.prod_eq_single_of_mem j hj fun i hi hij ↦ ?_
    rcases eq_or_ne (k i) 0 with hk | hk
    · rw [hk, zpow_zero]
    · rw [ha i hi hij hk, one_zpow]
  simpa [hζv, hprod] using hp

end MonoidHom
