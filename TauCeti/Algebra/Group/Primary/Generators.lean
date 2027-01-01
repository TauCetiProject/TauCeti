/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Group.Generators
public import TauCeti.Algebra.Group.Primary.Decomposition
public import TauCeti.GroupTheory.Rank
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.GroupTheory.PGroup.TorsionBy

/-!
# The generator number of a finite abelian group

The least number of generators of a finite abelian group, Nikulin's length `l(A)`, is the maximum
of the least numbers for its prime-primary components. We use the canonical primary decomposition
and state the result both for Mathlib's `Submodule.spanFinrank` over `ℤ` and for Mathlib's
`AddGroup.rank`, which agree by `AddGroup.rank_eq_spanFinrank`. A primary component therefore
never needs more generators than the group, and the generator rank of a `p`-primary component is
additive on binary products (`AddGroup.rank_primaryComponent_prod`).
The number of generators of the `p`-primary component is read off from the order of the `p`-torsion,
which is `p ^ d` if `d` generators are needed.
The maximum is taken over the prime divisors of the group order; for the trivial group the
prime-divisor set is empty and the maximum is zero.

## Main statements

* `TauCeti.AddCommGroup.spanFinrank_eq_sup_primaryComponents`
* `AddGroup.rank_eq_sup_primaryComponents`
* `AddGroup.rank_primaryComponent_le`
* `AddGroup.natCard_torsionBy_eq_pow_rank_primaryComponent`
* `AddGroup.rank_primaryComponent_prod`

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

/-- A prime-primary component of a finite abelian group needs at most as many generators as the
group itself. -/
theorem rank_primaryComponent_le (A : Type*) [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) :
    AddGroup.rank (AddCommGroup.primaryComponent A p) ≤ AddGroup.rank A := by
  by_cases h : p ∣ Nat.card A
  · rw [rank_eq_sup_primaryComponents A]
    exact Finset.le_sup (f := fun p ↦ AddGroup.rank (AddCommGroup.primaryComponent A p))
      (Nat.mem_primeFactors.mpr ⟨hp, h, Nat.card_pos.ne'⟩)
  · have : Subsingleton (AddCommGroup.primaryComponent A p) :=
      (Nat.card_eq_one_iff_unique.mp (by
        rw [TauCeti.AddCommGroup.natCard_primaryComponent A hp,
          Nat.factorization_eq_zero_of_not_dvd h, pow_zero])).1
    simp [AddGroup.rank_eq_zero]

/-- If the `p`-primary component of an abelian group `A` is finite, `p` prime, then `A` has `p ^ d`
elements killed by `p`, where `d` is the least number of generators of this component. -/
theorem natCard_torsionBy_eq_pow_rank_primaryComponent (A : Type*) [AddCommGroup A] {p : ℕ}
    [Finite (AddCommGroup.primaryComponent A p)] (hp : p.Prime) :
    Nat.card (AddSubgroup.torsionBy A (p : ℤ)) =
      p ^ AddGroup.rank (AddCommGroup.primaryComponent A p) := by
  rw [← (AddCommGroup.primaryComponent.isAddPGroup A p).natCard_torsionBy_eq_pow_rank hp]
  have hle : AddSubgroup.torsionBy A (p : ℤ) ≤ AddCommGroup.primaryComponent A p := fun x hx ↦
    AddCommGroup.mem_primaryComponent.mpr
      ⟨1, by rw [pow_one, AddSubgroup.torsionBy.nsmul_iff.mp hx]⟩
  let := AddSubgroup.torsionBy.zmodModule (A := A) (n := p)
  let := AddSubgroup.torsionBy.zmodModule (A := AddCommGroup.primaryComponent A p) (n := p)
  exact Nat.card_congr (AddSubgroup.torsionByEquivOfLE _ p hle).toEquiv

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
