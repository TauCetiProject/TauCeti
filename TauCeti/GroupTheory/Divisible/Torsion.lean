/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.Nat.Factorization.Induction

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
-/

public section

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
  have prime_root (q : ℕ) (hq : q.Prime) (x : A) (hx : x ∈ primaryComponent A p) :
      ∃ y ∈ primaryComponent A p, q • y = x := by
    obtain ⟨k, hk⟩ := mem_primaryComponent.mp hx
    by_cases hqp : q ∣ p
    · obtain ⟨y, hy⟩ := h q hq hqp x
      change q • y = x at hy
      obtain ⟨a, ha⟩ := hqp
      refine ⟨y, mem_primaryComponent.mpr ⟨k + 1, ?_⟩, hy⟩
      have hcoeff : p ^ (k + 1) = a * (p ^ k * q) := by
        calc
          p ^ (k + 1) = p ^ k * p := pow_succ p k
          _ = a * (p ^ k * q) := by
            rw [ha]
            ac_rfl
      rw [hcoeff, mul_smul, mul_smul, hy, hk, smul_zero]
    · have hcop : q.Coprime (addOrderOf x) :=
        ((hq.coprime_iff_not_dvd.mpr hqp).pow_right k).of_dvd_right
          (addOrderOf_dvd_of_nsmul_eq_zero hk)
      obtain ⟨a, ha⟩ := exists_nsmul_eq_self_of_coprime hcop
      exact ⟨a • x, nsmul_mem hx a, (smul_comm q a x).trans ha⟩
  intro n
  induction n using induction_on_primes with
  | zero => simp
  | one => intro _ x hx; exact ⟨x, hx, one_smul _ _⟩
  | prime_mul q n hq ih =>
    intro hn x hx
    obtain ⟨y, hy, hyx⟩ := prime_root q hq x hx
    obtain ⟨z, hz, hzy⟩ := ih (fun h ↦ hn (by simp [h])) y hy
    exact ⟨z, hz, by rw [mul_smul, hzy, hyx]⟩

/-- Every primary component of a divisible abelian group is divisible. -/
theorem isDivisible_primaryComponent {A : Type*} [AddCommGroup A] [DivisibleBy A ℕ]
    (p : ℕ) : (primaryComponent A p).IsDivisible :=
  isDivisible_primaryComponent_of_surjective_prime_nsmul p fun _ hq _ ↦
    DivisibleBy.surjective_smul A ℕ hq.ne_zero

end TauCeti.AddCommGroup
