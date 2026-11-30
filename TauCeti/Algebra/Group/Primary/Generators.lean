/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Generators
public import TauCeti.Algebra.Group.Primary.Decomposition
public import TauCeti.GroupTheory.Rank
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card

/-!
# The generator number of a finite abelian group

The least number of generators of a finite abelian group, Nikulin's length `l(A)`, is the maximum
of the least numbers for its prime-primary components. We use the canonical primary decomposition
and state the result both for Mathlib's `Submodule.spanFinrank` over `ℤ` and for Mathlib's
`AddGroup.rank`, which agree by `AddGroup.rank_eq_spanFinrank`. For any `n : ℕ` (not necessarily
prime), the `n`-primary component `A[n^∞]` is a retract of `A` because its order is coprime to
its index, so its `AddGroup.rank` is at most that of `A`. The generator rank of a `p`-primary
component is additive on binary products (`AddGroup.rank_primaryComponent_prod`).
The maximum is taken over the prime divisors of the group order; for the trivial group the
prime-divisor set is empty and the maximum is zero.

## Main statements

* `TauCeti.AddCommGroup.spanFinrank_eq_sup_primaryComponents`: the generator number of `A` is the
  supremum over its prime-primary components.
* `AddGroup.rank_eq_sup_primaryComponents`: the same statement for `AddGroup.rank`.
* `AddGroup.rank_primaryComponent_le`: the `n`-primary component has `AddGroup.rank` at most
  `AddGroup.rank A`.
* `AddGroup.rank_primaryComponent_prod`: the generator rank of a `p`-primary component is additive
  on binary products.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
-/

public section

namespace TauCeti.AddCommGroup

/-- The least number of generators of a finite abelian group is the maximum of the
least numbers for its prime-primary components. -/
theorem spanFinrank_eq_sup_primaryComponents (A : Type*) [AddCommGroup A] [Finite A] :
    (⊤ : Submodule ℤ A).spanFinrank =
      Finset.univ.sup (fun p : (Nat.card A).primeFactors ↦
        (⊤ : Submodule ℤ (_root_.AddCommGroup.primaryComponent A p.val)).spanFinrank) := by
  classical
  let M : (Nat.card A).primeFactors → Type _ :=
    fun p ↦ _root_.AddCommGroup.primaryComponent A p.val
  have hcop : Pairwise fun p q ↦ (Nat.card (M p)).Coprime (Nat.card (M q)) := by
    intro p q hpq
    dsimp only [M]
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hq := Nat.prime_of_mem_primeFactors q.property
    rw [natCard_primaryComponent A hp, natCard_primaryComponent A hq]
    exact ((Nat.coprime_primes hp hq).mpr (by simpa using hpq)).pow _ _
  let e : (∀ p, M p) ≃ₗ[ℤ] A := (primaryDecomposition A).toIntLinearEquiv
  have he := Submodule.spanFinrank_map_eq_of_injective e.toLinearMap e.injective
    (p := ⊤)
  rw [Submodule.map_top, LinearEquiv.range] at he
  exact he.trans (spanFinrank_pi_eq_sup_of_coprime_card M hcop)

end TauCeti.AddCommGroup

namespace AddGroup

/-- **Nikulin's length is local.** The least number of generators `AddGroup.rank A` of a finite
abelian group, Nikulin's `l(A)`, is the maximum of the least numbers of generators of its
prime-primary components over the prime divisors of `|A|`. -/
theorem rank_eq_sup_primaryComponents (A : Type*) [AddCommGroup A] [Finite A] :
    AddGroup.rank A =
      (Nat.card A).primeFactors.sup (fun p ↦
        AddGroup.rank (AddCommGroup.primaryComponent A p)) := by
  have h := TauCeti.AddCommGroup.spanFinrank_eq_sup_primaryComponents A
  simp only [← AddGroup.rank_eq_spanFinrank, Finset.univ_eq_attach] at h
  exact h.trans (Finset.sup_attach (Nat.card A).primeFactors
    (fun p ↦ AddGroup.rank (AddCommGroup.primaryComponent A p)))

/-- For any natural number `n`, the `n`-primary component of a finite abelian group `A` has
`AddGroup.rank` at most `AddGroup.rank A`. -/
theorem rank_primaryComponent_le (A : Type*) [AddCommGroup A] [Finite A] (n : ℕ) :
    AddGroup.rank (AddCommGroup.primaryComponent A n) ≤ AddGroup.rank A := by
  set P := AddCommGroup.primaryComponent A n
  have hcop : (Nat.card P).Coprime P.index :=
    Nat.coprime_of_dvd fun p hp hpP hpI ↦ hp.not_dvd_one <|
      (TauCeti.AddCommGroup.coprime_index_primaryComponent (A := A) n).gcd_eq_one ▸
        Nat.dvd_gcd hpI (TauCeti.AddCommGroup.dvd_of_prime_dvd_natCard_primaryComponent hp hpP)
  let π : A →+ P :=
    { toFun := fun x ↦ ⟨P.index • x, P.nsmul_index_mem x⟩
      map_zero' := Subtype.ext (nsmul_zero P.index)
      map_add' := fun x y ↦ Subtype.ext (nsmul_add x y P.index) }
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨z, rfl⟩ := hcop.nsmul_right_bijective.surjective y
    exact ⟨z, rfl⟩
  exact AddGroup.rank_le_of_surjective π hsurj

/-- On any binary product of finite abelian groups, the generator rank of the `p`-primary component
is additive for prime `p`. -/
theorem rank_primaryComponent_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {p : ℕ} (hp : p.Prime) :
    AddGroup.rank (AddCommGroup.primaryComponent (A × B) p) =
      AddGroup.rank (AddCommGroup.primaryComponent A p) +
        AddGroup.rank (AddCommGroup.primaryComponent B p) := by
  rw [AddGroup.rank_congr (AddCommGroup.primaryComponentProdAddEquiv A B p),
    (AddCommGroup.primaryComponent.isAddPGroup A p).rank_prod hp
      (AddCommGroup.primaryComponent.isAddPGroup B p)]

end AddGroup
