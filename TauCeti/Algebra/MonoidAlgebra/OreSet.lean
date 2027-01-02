/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.OreLocalization.OreSet
public import TauCeti.RingTheory.OreLocalization.OreSet

/-!
# The left Ore condition for monoid algebras

The left Ore condition can be checked on monoid algebras covering finite supports.
-/

public section

namespace OreLocalization

open scoped nonZeroDivisors

/-- If every finite subset of `N` is contained in `{1}` or in the range of one of the injective
homomorphisms `φ i : P i →* N`, then the left Ore condition passes from `R` and the monoid algebras
of the `P i` to the monoid algebra of `N`. -/
theorem nonempty_oreSet_monoidAlgebra_of_cover {R N ι : Type*} [Ring R] [NoZeroDivisors R]
    [OreSet R⁰] [Monoid N] [UniqueProds N] {P : ι → Type*} [∀ i, Monoid (P i)] (φ : ∀ i, P i →* N)
    (hφ : ∀ i, Function.Injective (φ i))
    (hcover : ∀ s : Finset N, s ⊆ {1} ∨ ∃ i, (s : Set N) ⊆ Set.range (φ i))
    (hore : ∀ i, Nonempty (OreSet (MonoidAlgebra R (P i))⁰)) :
    Nonempty (OreSet (MonoidAlgebra R N)⁰) := by
  classical
  refine nonempty_oreSet_iff_of_noZeroDivisors.mpr fun f s ↦ ?_
  cases subsingleton_or_nontrivial R
  · exact ⟨0, 1, Subsingleton.elim _ _⟩
  obtain h | ⟨i, hi⟩ := hcover (f.coeff.support ∪ s.val.coeff.support)
  · have hmem {p : MonoidAlgebra R N} (hp : p.coeff.support ⊆ {1}) :
        p ∈ Set.range (MonoidAlgebra.singleOneRingHom (R := R) (M := N)) :=
      ⟨p.coeff 1, MonoidAlgebra.coeff_injective (Finsupp.support_subset_singleton.mp hp).symm⟩
    exact exists_mul_eq_mul_of_mem_range (φ := MonoidAlgebra.singleOneRingHom)
      MonoidAlgebra.single_right_injective
      (hmem (Finset.subset_union_left.trans h)) (hmem (Finset.subset_union_right.trans h))
  · have := (hore i).some
    have hmem {p : MonoidAlgebra R N} (hp : (p.coeff.support : Set N) ⊆ Set.range (φ i)) :
        p ∈ Set.range (MonoidAlgebra.mapDomainRingHom R (φ i)) :=
      ⟨MonoidAlgebra.comapDomain (φ i) (hφ i) p, MonoidAlgebra.mapDomain_comapDomain hp (hφ i)⟩
    rw [Finset.coe_union, Set.union_subset_iff] at hi
    exact exists_mul_eq_mul_of_mem_range (MonoidAlgebra.mapDomain_injective (hφ i))
      (hmem hi.1) (hmem hi.2)

end OreLocalization
