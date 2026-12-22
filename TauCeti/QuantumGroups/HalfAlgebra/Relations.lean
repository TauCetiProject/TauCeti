/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading

import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Families satisfying the relations of Lusztig's radical

A family `a : I → A` of elements of an algebra satisfies the relations of Lusztig's radical `J`
when the algebra map `θᵢ ↦ aᵢ` from the free algebra vanishes on `J`. These are the families of
images of the generators under algebra maps out of the half algebra. Twisting such a family by
pairwise commuting elements `κᵢ` preserves this property when
`aᵢ κⱼ = c i j κⱼ aᵢ` for a symmetric matrix `c`. In each multidegree the scalar from reordering
the factors is the same for every word. The antipode and coproduct constructions use this twisting.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §§3.1 and 3.3.
-/

public section

namespace TauCeti

open FreeAlgebra TauCeti.GradedAlgebra

variable {R I A : Type*}

section Families

variable [CommSemiring R] [DecidableEq I] [Semiring A] [Algebra R A] {χ : I → I → R}

/-- **Twisting a family by commuting elements.** If `a` satisfies the relations of Lusztig's
radical and the commuting elements `κⱼ` satisfy `aᵢ κⱼ = c i j κⱼ aᵢ` for a symmetric matrix `c`,
then the family `κᵢ aᵢ` satisfies the relations of Lusztig's radical. -/
theorem lift_mul_eq_zero_of_mem_halfRadical {a κ : I → A} {c : I → I → R}
    (hc : ∀ i j, c i j = c j i) (hκ : ∀ i j, Commute (κ i) (κ j))
    (haκ : ∀ i j, a i * κ j = c i j • (κ j * a i))
    (ha : ∀ x ∈ halfRadical χ, lift R a x = 0) {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    lift R (fun i => κ i * a i) x = 0 := by
  refine map_eq_zero_of_mem_halfRadical χ _ (fun ν x hν hx => ?_) hx
  suffices h : ∃ (r : R) (z : A), ∀ y ∈ wordSpan R (ι R : I → FreeAlgebra R I)
      (fun i => Finsupp.single i 1) ν, lift R (fun i => κ i * a i) y = r • (z * lift R a y) by
    obtain ⟨r, z, h⟩ := h
    rw [h x hν, ha x hx, mul_zero, smul_zero]
  let w := ν.toMultiset.toList
  have hw : (w.map fun i => Finsupp.single i (1 : ℕ)).sum = ν := by
    ext i
    rw [List.sum_map_single_one_apply, ← Multiset.coe_count, Multiset.coe_toList,
      Finsupp.count_toMultiset]
    rfl
  refine ⟨w.pairProd c, (w.map κ).prod, fun y hy => ?_⟩
  induction hy using wordSpan_induction with
  | word u hu =>
    have hperm : u.Perm w :=
      (Finsupp.linearIndependent_single_one ℕ I).sum_map_eq_sum_map_iff.mp (hu.trans hw.symm)
    have hprod : (u.map κ).prod = (w.map κ).prod :=
      (hperm.map κ).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall hκ))
    simp only [map_list_prod, List.map_map, Function.comp_def, lift_ι_apply]
    rw [u.prod_map_mul_of_mul_eq_smul_mul (List.pairwise_of_forall haκ),
      hperm.pairProd_eq (List.pairwise_of_forall hc), hprod]
  | zero => simp
  | add y y' _ _ hy hy' => simp [hy, hy', mul_add]
  | smul s y _ hy => simp [hy, smul_comm s]

end Families

end TauCeti
