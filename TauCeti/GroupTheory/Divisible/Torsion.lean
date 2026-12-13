/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Torsion subgroups of divisible abelian groups

The torsion subgroup of a divisible abelian group is divisible. For the `p`-primary component,
it suffices that multiplication by each prime divisor of `p` is surjective on the ambient
group. This allows all natural indices, including zero and composite indices.

## Main results

* `TauCeti.AddCommGroup.isDivisible_torsion`: the torsion subgroup is divisible.
* `TauCeti.AddCommGroup.isDivisible_primaryComponent_of_surjective_prime_nsmul`: surjectivity
  at the prime divisors of `p` suffices for divisibility of the `p`-primary component.
* `TauCeti.AddCommGroup.isDivisible_primaryComponent`: every primary component is divisible.
* `TauCeti.exists_pow_pow_eq_of_coprime`: an element `x` of a monoid with `x ^ k = 1` is an
  `r`-th power of a power of `x` when `r` is coprime to `k`.
* `TauCeti.CommGroup.exists_mem_primaryComponent_pow_eq_of_surjective_prime_pow`: if raising to
  the power `q` is surjective for every prime divisor `q` of `p`, then every element of the
  `p`-primary component has an `m`-th root in the `p`-primary component for every `m > 0`.
-/

public section

namespace TauCeti

/-- An element `x` of a monoid with `x ^ k = 1` is an `r`-th power of a power of `x` when `r` is
coprime to `k`. -/
@[to_additive /-- An element `x` of an additive monoid with `k • x = 0` is `r` times a multiple of
`x` when `r` is coprime to `k`. -/]
theorem exists_pow_pow_eq_of_coprime {G : Type*} [Monoid G] {x : G} {k r : ℕ}
    (hx : x ^ k = 1) (hrk : r.Coprime k) : ∃ m : ℕ, (x ^ m) ^ r = x := by
  obtain ⟨m, hm⟩ :=
    exists_pow_eq_self_of_coprime (hrk.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx))
  exact ⟨m, (pow_right_comm x m r).trans hm⟩

end TauCeti

namespace TauCeti.CommGroup

/-- In a commutative group in which raising to the power `q` is surjective for every prime divisor
`q` of `p`, every element of the `p`-primary component has an `m`-th root in the `p`-primary
component for every `m > 0`. -/
@[to_additive TauCeti.AddCommGroup.exists_mem_primaryComponent_nsmul_eq_of_surjective_prime_nsmul
/-- In an additive commutative group in which multiplication by `q` is surjective
for every prime divisor `q` of `p`, every element of the `p`-primary component is `m` times an
element of the `p`-primary component for every `m > 0`. -/]
theorem exists_mem_primaryComponent_pow_eq_of_surjective_prime_pow {G : Type*} [CommGroup G]
    (p : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ p → Function.Surjective (fun x : G ↦ x ^ q)) {m : ℕ}
    (hm : 0 < m) :
    ∀ x ∈ _root_.CommGroup.primaryComponent G p,
      ∃ y ∈ _root_.CommGroup.primaryComponent G p, y ^ m = x := by
  refine exists_mem_pow_eq_of_forall_prime (fun q hq x hx ↦ ?_) hm
  obtain ⟨k, hk⟩ := _root_.CommGroup.mem_primaryComponent.1 hx
  by_cases hqp : q ∣ p
  · obtain ⟨y, rfl⟩ := h q hq hqp x
    obtain ⟨a, rfl⟩ := hqp
    refine ⟨y, _root_.CommGroup.mem_primaryComponent.2 ⟨k + 1, ?_⟩, rfl⟩
    have hexp : (q * a) ^ (k + 1) = q * (q * a) ^ k * a := by ring
    rw [hexp, pow_mul, pow_mul, hk, one_pow]
  · obtain ⟨n, hn⟩ := exists_pow_pow_eq_of_coprime hk ((hq.coprime_iff_not_dvd.2 hqp).pow_right k)
    exact ⟨x ^ n, Subgroup.pow_mem _ hx n, hn⟩

end TauCeti.CommGroup

namespace TauCeti.AddCommGroup

open AddSubgroup _root_.AddCommGroup

/-- The torsion subgroup of a divisible abelian group is divisible. -/
theorem isDivisible_torsion {A : Type*} [AddCommGroup A] [DivisibleBy A ℕ] :
    (torsion A).IsDivisible := by
  rw [isDivisible_def]
  intro n hn x hx
  obtain ⟨y, hy⟩ : ∃ y : A, n • y = x := DivisibleBy.surjective_smul A ℕ hn x
  refine ⟨y, (mem_torsion y).mpr ?_, hy⟩
  have hyfin : IsOfFinAddOrder (n • y) := by
    rw [hy]
    exact (mem_torsion x).mp hx
  exact hyfin.of_nsmul hn

/-- The `p`-primary component is divisible if multiplication by every prime divisor of `p`
is surjective on the ambient group. -/
theorem isDivisible_primaryComponent_of_surjective_prime_nsmul {A : Type*} [AddCommGroup A]
    (p : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ p → Function.Surjective (fun x : A ↦ q • x)) :
    (primaryComponent A p).IsDivisible := by
  rw [isDivisible_def]
  intro n hn
  exact exists_mem_primaryComponent_nsmul_eq_of_surjective_prime_nsmul p h (Nat.pos_of_ne_zero hn)

/-- Every primary component of a divisible abelian group is divisible. -/
theorem isDivisible_primaryComponent {A : Type*} [AddCommGroup A] [DivisibleBy A ℕ]
    (p : ℕ) : (primaryComponent A p).IsDivisible :=
  isDivisible_primaryComponent_of_surjective_prime_nsmul p fun _ hq _ ↦
    DivisibleBy.surjective_smul A ℕ hq.ne_zero

end TauCeti.AddCommGroup
