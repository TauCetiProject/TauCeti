/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Values of a coroot on the strictly dominant integral weights

Let `P` be a finite, reduced, crystallographic root pairing with a base `b` and Weyl vector `ρ`, and
let `β` be a root. The strictly dominant integral weights are the `z + ρ` with `z` dominant
integral, and this file gives two sufficient conditions for a natural number `N` to be the value of
`β^∨` on one of them, that is, for the hyperplane `⟨·, β^∨⟩ = N` to contain such a weight.

* `RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one`: every
  `N ≥ ⟨ρ, β^∨⟩` is a value, if `β^∨` takes the value `1` on a dominant integral weight.
* `RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three`: every
  `N ≥ ⟨ρ, β^∨⟩ + 2` is a value, if `β^∨` takes the values `2` and `3` on dominant integral weights.

For the highest root of the dual root system the values of `β^∨` on the fundamental weights are the
marks. In type `E₈` they are `2, 3, 4, 6, 5, 4, 3, 2`, so the second statement applies, and
`⟨ρ, β^∨⟩ + 1 = 30` is not a value.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι]
  {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [Invertible (2 : R)] (b : P.Base)

/-- In a finite, reduced, crystallographic root pairing over a linearly ordered commutative
ring, if `β^∨` takes the value `1` on a dominant integral weight `u`, then every natural number
`k ≥ ⟨ρ, β^∨⟩` is `⟨z + ρ, β^∨⟩` for a dominant integral `z`. -/
theorem exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one {j : ι} {k : ℕ}
    (hj : P.coroot' j (weylVector P b) ≤ k) {u : M}
    (hu : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) (hu1 : P.coroot' j u = 1) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j (z + weylVector P b) = k := by
  obtain ⟨c, hc⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b (x := weylVector P b)
    (fun i hi ↦ ⟨1, by rw [coroot'_weylVector P b hi, Int.cast_one]⟩) j
  rw [hc] at hj
  have hj' : c ≤ k := by exact_mod_cast hj
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - c)
  refine ⟨m • u, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hu i hi
    exact ⟨m * n, by rw [map_nsmul, hn, nsmul_eq_mul, Nat.cast_mul]⟩
  · have : (m : R) = k - c := by exact_mod_cast hm.symm
    rw [map_add, map_nsmul, hu1, hc, nsmul_one, this, sub_add_cancel]

/-- In a finite, reduced, crystallographic root pairing over a linearly ordered commutative
ring, if `β^∨` takes the values `2` and `3` on dominant integral weights `u` and `v`, then every
natural number `k ≥ ⟨ρ, β^∨⟩ + 2` is `⟨z + ρ, β^∨⟩` for a dominant integral `z`. For `β^∨` the
highest coroot this applies in types `E₈`, `F₄` and `G₂`, where no value on a fundamental weight is
`1`. The bound cannot be lowered to `⟨ρ, β^∨⟩ + 1`, which is `30` for `E₈` and is not a value. -/
theorem exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three {j : ι} {k : ℕ}
    (hj : P.coroot' j (weylVector P b) + 2 ≤ k) {u v : M}
    (hu : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) (hu2 : P.coroot' j u = 2)
    (hv : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i v = n) (hv3 : P.coroot' j v = 3) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j (z + weylVector P b) = k := by
  obtain ⟨c, hc⟩ := P.exists_intCast_eq_coroot'_of_forall_mem_support b (x := weylVector P b)
    (fun i hi ↦ ⟨1, by rw [coroot'_weylVector P b hi, Int.cast_one]⟩) j
  rw [hc] at hj
  have hj' : c + 2 ≤ k := by exact_mod_cast hj
  -- every natural number at least `2` is `2 r + 3 s`
  obtain ⟨r, s, hrs⟩ : ∃ r s : ℕ, (k : ℤ) - c = 2 * r + 3 * s := by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - c)
    rcases Nat.even_or_odd' m with ⟨r, h | h⟩
    · exact ⟨r, 0, by omega⟩
    · exact ⟨r - 1, 1, by omega⟩
  refine ⟨r • u + s • v, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hu i hi
    obtain ⟨m, hm⟩ := hv i hi
    exact ⟨r * n + s * m, by
      rw [map_add, map_nsmul, map_nsmul, hn, hm, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul]⟩
  · have : (k : R) - c = 2 * r + 3 * s := by exact_mod_cast hrs
    rw [map_add, map_add, map_nsmul, map_nsmul, hu2, hv3, hc, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination -this

end RootPairing.Base
