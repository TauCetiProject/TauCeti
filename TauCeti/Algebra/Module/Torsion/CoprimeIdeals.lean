/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent

/-!
# Primary components for pairwise coprime ideals

Let `p i` be a family of pairwise coprime ideals of a commutative ring `R`, over an arbitrary index
type, and let `M` be an `R`-module. The primary component of `M` at `p i`, Mathlib's
`Ideal.primaryComponent`, consists of the elements killed by some power of `p i`. The primary
components are independent, and their sum consists of the elements killed by a finite product of the
ideals `p i`, with repetitions allowed.

For the height-one primes of a Dedekind domain the independence is Mathlib's
`Ideal.iSupIndep_primaryComponent`.

## Main results

* `Ideal.iSupIndep_primaryComponent_of_pairwise_isCoprime`: the primary components are independent.
* `Ideal.mem_iSup_primaryComponent_iff`: an element is a sum of elements of the primary components
  exactly when a finite product of the ideals kills it.
-/

public section

open Submodule Function

namespace Ideal

variable {R M ι : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {p : ι → Ideal R}

/-- A sum of elements, each killed by a power of one of the ideals `p i`, is killed by a finite
product of these ideals. -/
theorem exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent {x : M}
    (hx : x ∈ ⨆ i, (p i).primaryComponent M) :
    ∃ s : Multiset ι, x ∈ torsionBySet R M ((s.map p).prod : Ideal R) := by
  refine iSup_induction _ (motive := fun x ↦
    ∃ s : Multiset ι, x ∈ torsionBySet R M ((s.map p).prod : Ideal R)) hx (fun i x hx ↦ ?_)
    ⟨0, zero_mem _⟩ ?_
  · obtain ⟨n, hn⟩ := (primaryComponent_mem _ _ _).mp hx
    exact ⟨.replicate n i, by rwa [Multiset.map_replicate, Multiset.prod_replicate]⟩
  · rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [Multiset.map_add, Multiset.prod_add]
    exact add_mem (torsionBySet_le_torsionBySet_of_subset Ideal.mul_le_left hs)
      (torsionBySet_le_torsionBySet_of_subset Ideal.mul_le_right ht)

/-- **Primary components for pairwise coprime ideals are independent.** -/
theorem iSupIndep_primaryComponent_of_pairwise_isCoprime (hp : Pairwise (IsCoprime on p)) :
    iSupIndep fun i ↦ (p i).primaryComponent M := by
  intro i
  rw [iSup_subtype', Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨n, hn⟩ := (primaryComponent_mem _ _ _).mp hx
  obtain ⟨s, hs⟩ := exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx'
  refine Submodule.disjoint_def.mp (disjoint_torsionBySet_ideal
    (sup_multiset_prod_eq_top fun q hq ↦ ?_)) x hn hs
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hq
  exact (hp j.property.symm).pow_left.sup_eq

/-- **The sum of the primary components for pairwise coprime ideals** consists of the elements
killed by a finite product of the ideals, with repetitions allowed. -/
theorem mem_iSup_primaryComponent_iff (hp : Pairwise (IsCoprime on p)) {x : M} :
    x ∈ ⨆ i, (p i).primaryComponent M ↔
      ∃ s : Multiset ι, x ∈ torsionBySet R M ((s.map p).prod : Ideal R) := by
  classical
  refine ⟨exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent, fun ⟨s, hs⟩ ↦ ?_⟩
  have hps : (s.toFinset : Set ι).Pairwise (IsCoprime on fun i ↦ p i ^ s.count i) :=
    fun i _ j _ hij ↦ (hp hij).pow
  rw [Finset.prod_multiset_map_count, prod_eq_iInf_of_pairwise_isCoprime hps,
    ← iSup_torsionBySet_ideal_eq_torsionBySet_iInf fun i hi j hj hij ↦ (hps hi hj hij).sup_eq] at hs
  refine (iSup₂_le fun i _ y hy ↦ ?_ : _ ≤ ⨆ i, (p i).primaryComponent M) hs
  exact Submodule.mem_iSup_of_mem i ((primaryComponent_mem _ _ _).mpr ⟨_, hy⟩)

end Ideal
