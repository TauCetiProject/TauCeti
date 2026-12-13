/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Finiteness of nondegenerate unit equation solutions from subspace covers

Let `Γ` be a set of units of a field `K`. If nondegenerate solutions of each
linear unit equation with at least two unknowns in `Γ` lie in finitely many proper linear
subspaces, then each equation has only finitely many nondegenerate solutions
(`TauCeti.finite_setOf_isNondegenerateSolution_of_subspaceCover`). The set `Γ` can in
particular consist of the `S`-units of a number field.

On each subspace, a linear relation eliminates one coefficient of the equation. A nondegenerate
subsum of the resulting equation restricts some coordinate to finitely many values by induction.
Fixing such a coordinate gives another nondegenerate equation in fewer unknowns.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, proof of Theorem 7.4.2 and Corollary 7.4.3.
-/

public section

open Finset

namespace TauCeti

universe u

variable {K : Type*} [Field K] {ι : Type u} [Fintype ι] {Γ : Set Kˣ}

/-- A fiber with one prescribed coordinate is finite if the unit equations in fewer unknowns
have finitely many nondegenerate solutions. -/
private theorem finite_setOf_isNondegenerateSolution_apply_eq [Nontrivial ι]
    (hsmall : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → ∀ b : κ → K,
      {z : κ → Kˣ | (∀ j, z j ∈ Γ) ∧ IsNondegenerateSolution b (fun j ↦ (z j : K))}.Finite)
    (a : ι → K) (i : ι) (v : Kˣ) :
    {x : ι → Kˣ | ((∀ j, x j ∈ Γ) ∧ IsNondegenerateSolution a (fun j ↦ (x j : K))) ∧
      x i = v}.Finite := by
  classical
  let I := (univ : Finset ι).erase i
  have hcard : Fintype.card I < Fintype.card ι := by
    simpa [I] using card_erase_lt_of_mem (mem_univ i)
  let b (j : I) := (1 - a i * (v : K))⁻¹ * a j
  refine Set.Finite.of_injOn (f := fun (x : ι → Kˣ) (j : I) ↦ x j) ?_ ?_
    (hsmall I hcard b)
  · rintro x ⟨⟨hxΓ, hx⟩, hxi⟩
    have hsum : ∑ j ∈ I, a j * (x j : K) = 1 - a i * (v : K) := by
      rw [eq_sub_iff_add_eq, ← hxi, sum_erase_add _ _ (mem_univ i)]
      exact hx.sum_eq_one
    obtain ⟨j, hji⟩ := exists_ne i
    have hI : I.Nonempty := ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩⟩
    have hne : 1 - a i * (v : K) ≠ 0 := hsum ▸ hx.subsum_ne_zero hI
    refine ⟨fun j ↦ hxΓ j, isNondegenerateSolution_iff.mpr ⟨?_, fun J hJ ↦ ?_⟩⟩
    · simp only [b, mul_assoc, ← mul_sum]
      rw [sum_coe_sort I (fun j ↦ a j * (x j : K)), hsum, inv_mul_cancel₀ hne]
    · simp only [b, mul_assoc, ← mul_sum]
      refine mul_ne_zero (inv_ne_zero hne) ?_
      simpa only [sum_map, Function.Embedding.subtype_apply] using
        hx.subsum_ne_zero (hJ.map (f := Function.Embedding.subtype _))
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
    funext j
    by_cases hj : j = i
    · subst j
      exact hx.trans hy.symm
    · exact congrFun hxy ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩

/-- In a proper subspace, some coordinate of each solution belongs to a fixed finite set of
indexed values, provided that the nondegenerate solutions in fewer unknowns are finite. -/
private theorem exists_finite_forall_exists_apply_mem_of_mem_submodule
    (hsmall : ∀ (κ : Type u) [Fintype κ], Fintype.card κ < Fintype.card ι → ∀ b : κ → K,
      {z : κ → Kˣ | (∀ j, z j ∈ Γ) ∧ IsNondegenerateSolution b (fun j ↦ (z j : K))}.Finite)
    (a : ι → K) {W : Submodule K (ι → K)} (hW : W ≠ ⊤) :
    ∃ P : Set (ι × Kˣ), P.Finite ∧ ∀ x : ι → Kˣ, (∀ j, x j ∈ Γ) →
      (∑ j, a j * (x j : K)) = 1 → (fun j ↦ (x j : K)) ∈ W → ∃ j, (j, x j) ∈ P := by
  classical
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  obtain ⟨c, rfl⟩ := (dotProductEquiv K ι).surjective f
  have hc : c ≠ 0 := fun h ↦ hf (by simp [h])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  let b (j : ι) := a j - (a i / c i) * c j
  have hbi : b i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
  let P (I : {I : Finset ι // i ∈ I}) (j : ↥(I.valᶜ)) : Set (ι × Kˣ) :=
    (fun z : ↥(I.valᶜ) → Kˣ ↦ (j.val, z j)) ''
      {z | (∀ k, z k ∈ Γ) ∧ IsNondegenerateSolution (fun k ↦ b k.val) (fun k ↦ (z k : K))}
  have hP (I : {I : Finset ι // i ∈ I}) (j : ↥(I.valᶜ)) : (P I j).Finite := by
    have hcard : Fintype.card ↥(I.valᶜ) < Fintype.card ι := by
      rw [Fintype.card_coe, ← card_univ]
      exact card_lt_card (ssubset_univ_iff.mpr fun h ↦ (mem_compl.mp (h ▸ mem_univ i)) I.property)
    exact (hsmall ↥(I.valᶜ) hcard fun k ↦ b k.val).image _
  refine ⟨⋃ I, ⋃ j, P I j, Set.finite_iUnion fun I ↦ Set.finite_iUnion (hP I),
    fun x hxΓ hxa hxW ↦ ?_⟩
  have hxc : ∑ j, c j * (x j : K) = 0 := by
    simpa only [dotProductEquiv_apply_apply, dotProduct] using LinearMap.mem_ker.mp (hker hxW)
  have hxb : ∑ j, b j * (x j : K) = 1 := by
    simp only [b, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hxa, hxc, mul_zero, sub_zero]
  obtain ⟨I, -, hxI⟩ := exists_sum_eq_zero_and_isNondegenerateSolution_compl hxb
  have hiI : i ∈ I := by
    by_contra hnot
    let j : ↥(Iᶜ) := ⟨i, mem_compl.mpr hnot⟩
    exact hxI.ne_zero j (by simp [j, hbi])
  have hI : Nonempty ↥(Iᶜ) := by
    by_contra h
    have : IsEmpty ↥(Iᶜ) := not_nonempty_iff.mp h
    exact (zero_ne_one (α := K)) (by simpa using hxI.sum_eq_one)
  obtain ⟨j⟩ := hI
  exact ⟨j, Set.mem_iUnion_of_mem ⟨I, hiI⟩ (Set.mem_iUnion_of_mem j
    ⟨fun k ↦ x k, ⟨fun k ↦ hxΓ k, hxI⟩, rfl⟩)⟩

/-- **Qualitative reduction from subspace covers to finiteness.** Fix a set `Γ` of units of `K`.
Suppose that in each dimension at least two, the nondegenerate solutions of every linear unit
equation in `Γ` lie in a finite union of proper linear subspaces. Then the set of nondegenerate
solutions of every linear unit equation in `Γ` is finite. -/
theorem finite_setOf_isNondegenerateSolution_of_subspaceCover (Γ : Set Kˣ)
    (hcover : ∀ (κ : Type u) [Fintype κ] [Nontrivial κ] (b : κ → K),
      ∃ T : Finset (Submodule K (κ → K)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ z : κ → Kˣ, (∀ j, z j ∈ Γ) → IsNondegenerateSolution b (fun j ↦ (z j : K)) →
          ∃ W ∈ T, (fun j ↦ (z j : K)) ∈ W) (a : ι → K) :
    {x : ι → Kˣ | (∀ j, x j ∈ Γ) ∧ IsNondegenerateSolution a (fun j ↦ (x j : K))}.Finite := by
  classical
  suffices ∀ n (κ : Type u) [Fintype κ], Fintype.card κ = n → ∀ b : κ → K,
    {z : κ → Kˣ | (∀ j, z j ∈ Γ) ∧ IsNondegenerateSolution b (fun j ↦ (z j : K))}.Finite by
    exact this _ ι rfl a
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ hκ b
    cases subsingleton_or_nontrivial κ with
    | inl h =>
      refine Set.Subsingleton.finite (fun x hx y hy ↦ ?_)
      exact funext fun j ↦ Units.ext (congrFun (hx.2.eq_of_subsingleton hy.2) j)
    | inr h =>
      have hsmall (τ : Type u) [Fintype τ] (hτ : Fintype.card τ < Fintype.card κ) :=
        ih _ (hκ ▸ hτ) τ rfl
      obtain ⟨T, hT, hcov⟩ := hcover κ b
      choose P hP hmem using fun W : T ↦
        exists_finite_forall_exists_apply_mem_of_mem_submodule hsmall b (hT W W.property)
      let A (p : κ × Kˣ) := {z : κ → Kˣ | ((∀ j, z j ∈ Γ) ∧
        IsNondegenerateSolution b (fun j ↦ (z j : K))) ∧ z p.1 = p.2}
      refine (Set.finite_iUnion fun W : T ↦ (hP W).biUnion fun p _ ↦
        finite_setOf_isNondegenerateSolution_apply_eq hsmall b p.1 p.2).subset ?_
      rintro z ⟨hzΓ, hz⟩
      obtain ⟨W, hWT, hzW⟩ := hcov z hzΓ hz
      obtain ⟨j, hj⟩ := hmem ⟨W, hWT⟩ z hzΓ hz.sum_eq_one hzW
      exact Set.mem_iUnion_of_mem (s := fun W : T ↦ ⋃ p ∈ P W, A p) ⟨W, hWT⟩
        (Set.mem_biUnion hj ⟨⟨hzΓ, hz⟩, rfl⟩)

end TauCeti
