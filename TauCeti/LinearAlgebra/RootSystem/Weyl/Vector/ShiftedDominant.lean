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
integral, and this file gives sufficient conditions for a natural number `k` to be the value of
`β^∨` on one of them, that is, for the hyperplane `⟨·, β^∨⟩ = k` to contain such a weight.

* `RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast`: `k` is a value if
  `k - ⟨ρ, β^∨⟩` is a sum of values of `β^∨` on dominant integral weights.
* `RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one`: every
  `k ≥ ⟨ρ, β^∨⟩` is a value, if `β^∨` takes the value `1` on a dominant integral weight.
* `RootPairing.Base.exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three`: every
  `k ≥ ⟨ρ, β^∨⟩ + 2` is a value, if `β^∨` takes the values `2` and `3` on dominant integral weights.

For the highest root of the dual root system the values of `β^∨` on the fundamental weights are the
marks. In type `E₈` they are `2, 3, 4, 6, 5, 4, 3, 2`, so the last statement applies, and
`⟨ρ, β^∨⟩ + 1 = 30` is not a value.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Finite ι] {P : RootPairing ι R M N} [Invertible (2 : R)] (b : P.Base)

/-- In a finite root pairing over a commutative ring of characteristic zero in which `2` is
invertible, if `k = ⟨ρ, β^∨⟩ + m` for a sum `m` of natural numbers which are values of `β^∨` on
dominant integral weights, then `k` is `⟨z + ρ, β^∨⟩` for a dominant integral `z`. -/
theorem exists_dominant_coroot'_add_weylVector_eq_natCast [CharZero R] {j : ι} {k m : ℕ}
    (hk : P.coroot' j (weylVector P b) + m = k)
    (hm : m ∈ AddSubmonoid.closure
      {n : ℕ | ∃ u : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧ P.coroot' j u = n}) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j (z + weylVector P b) = k := by
  obtain ⟨z, hz, hzj⟩ : ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j z = m := by
    clear hk
    induction hm using AddSubmonoid.closure_induction with
    | mem _ hn => exact hn
    | zero => exact ⟨0, fun i _ ↦ ⟨0, by simp⟩, by simp⟩
    | add m n _ _ hm hn =>
      obtain ⟨u, hu, huj⟩ := hm
      obtain ⟨v, hv, hvj⟩ := hn
      refine ⟨u + v, fun i hi ↦ ?_, by rw [map_add, huj, hvj, Nat.cast_add]⟩
      obtain ⟨a, ha⟩ := hu i hi
      obtain ⟨c, hc⟩ := hv i hi
      exact ⟨a + c, by rw [map_add, ha, hc, Nat.cast_add]⟩
  exact ⟨z, hz, by rw [map_add, hzj, add_comm, hk]⟩

variable [PartialOrder R] [IsStrictOrderedRing R] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced]

/-- `⟨ρ, β^∨⟩` is an integer, so a natural number which is at least `⟨ρ, β^∨⟩ + a` is
`⟨ρ, β^∨⟩ + m` for a natural number `m ≥ a`. -/
private theorem exists_coroot'_weylVector_add_natCast_eq {j : ι} {a k : ℕ}
    (h : P.coroot' j (weylVector P b) + a ≤ k) :
    ∃ m : ℕ, a ≤ m ∧ P.coroot' j (weylVector P b) + m = k := by
  rw [coroot'_weylVector_eq_height_flip] at h ⊢
  have h' : b.flip.height j + a ≤ k := by exact_mod_cast h
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - b.flip.height j)
  exact ⟨m, by omega, by exact_mod_cast (by omega : b.flip.height j + m = (k : ℤ))⟩

/-- In a finite, reduced, crystallographic root pairing over a partially ordered domain in
which `2` is invertible, if `β^∨` takes the value `1` on a dominant integral weight `u`, then every
natural number `k ≥ ⟨ρ, β^∨⟩` is `⟨z + ρ, β^∨⟩` for a dominant integral `z`. -/
theorem exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_one {j : ι} {k : ℕ}
    (hj : P.coroot' j (weylVector P b) ≤ k) {u : M}
    (hu : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) (hu1 : P.coroot' j u = 1) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j (z + weylVector P b) = k := by
  obtain ⟨m, -, hm⟩ := b.exists_coroot'_weylVector_add_natCast_eq (a := 0) (by simpa using hj)
  refine b.exists_dominant_coroot'_add_weylVector_eq_natCast hm ?_
  have h1 := AddSubmonoid.subset_closure (s := {n : ℕ | ∃ u : M,
    (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧ P.coroot' j u = n})
    ⟨u, hu, hu1.trans Nat.cast_one.symm⟩
  simpa using nsmul_mem h1 m

/-- In a finite, reduced, crystallographic root pairing over a partially ordered domain in
which `2` is invertible, if `β^∨` takes the values `2` and `3` on dominant integral weights `u`
and `v`, then every natural number `k ≥ ⟨ρ, β^∨⟩ + 2` is `⟨z + ρ, β^∨⟩` for a dominant integral `z`.
This applies to the highest root `β^∨` of the dual root system, the coroot of the highest short
root, in types `E₈`, `F₄` and `G₂`, where it does not take the value `1` on any fundamental weight.
The bound cannot be lowered to `⟨ρ, β^∨⟩ + 1`, which is `30` for `E₈` and is not a value. -/
theorem exists_dominant_coroot'_add_weylVector_eq_natCast_of_eq_two_of_eq_three {j : ι} {k : ℕ}
    (hj : P.coroot' j (weylVector P b) + 2 ≤ k) {u v : M}
    (hu : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) (hu2 : P.coroot' j u = 2)
    (hv : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i v = n) (hv3 : P.coroot' j v = 3) :
    ∃ z : M, (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      P.coroot' j (z + weylVector P b) = k := by
  obtain ⟨m, hm2, hm⟩ := b.exists_coroot'_weylVector_add_natCast_eq (a := 2) (by simpa using hj)
  refine b.exists_dominant_coroot'_add_weylVector_eq_natCast hm ?_
  -- every natural number at least `2` is `r * 2 + s * 3`
  obtain ⟨r, s, rfl⟩ :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le 2 3 m (by simp) (by simpa using hm2)
  have h2 := AddSubmonoid.subset_closure (s := {n : ℕ | ∃ u : M,
    (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧ P.coroot' j u = n})
    ⟨u, hu, hu2.trans Nat.cast_ofNat.symm⟩
  have h3 := AddSubmonoid.subset_closure (s := {n : ℕ | ∃ u : M,
    (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i u = n) ∧ P.coroot' j u = n})
    ⟨v, hv, hv3.trans Nat.cast_ofNat.symm⟩
  exact add_mem (nsmul_mem h2 r) (nsmul_mem h3 s)

end RootPairing.Base
