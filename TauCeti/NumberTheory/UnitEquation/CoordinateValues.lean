/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite sets of coordinate values in unit equations

Finiteness of the nondegenerate solutions on each subsystem of a unit equation gives a finite
set of weighted coordinate values meeting every solution, including degenerate ones. Each
solution has a nondegenerate subsum equal to one, and the possible terms of these subsums form
a finite set. Prescribed zero coefficients can be discarded from the subsystems, as in the
induction on arity for the unit equation.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, Corollary 7.4.3.
-/

public section

open Finset

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] {Γ : Set Kˣ} {a : ι → K}

/-- If the nondegenerate solutions of each subsystem avoiding a prescribed set `Z` of zero
coefficients are finite, some indexed coordinate of every solution belongs to a fixed finite
set. The coordinates lie in the fixed set `Γ` of units. -/
theorem exists_finite_forall_exists_apply_mem_of_finite_restrict (Z : Finset ι)
    (hZ : ∀ j ∈ Z, a j = 0)
    (hfin : ∀ I : Finset ι, Disjoint I Z → {z : I → Kˣ | (∀ j, z j ∈ Γ) ∧
      IsNondegenerateSolution (fun j : I ↦ a j) (fun j ↦ (z j : K))}.Finite) :
    ∃ P : Set (ι × Kˣ), P.Finite ∧ ∀ x : ι → Kˣ, (∀ j, x j ∈ Γ) →
      ∑ j, a j * (x j : K) = 1 → ∃ j, (j, x j) ∈ P := by
  classical
  let P (I : {I : Finset ι // Disjoint I Z}) (j : I.val) : Set (ι × Kˣ) :=
    (fun z : I.val → Kˣ ↦ (j.val, z j)) '' {z | (∀ k, z k ∈ Γ) ∧
      IsNondegenerateSolution (fun k : I.val ↦ a k) (fun k ↦ (z k : K))}
  refine ⟨⋃ I, ⋃ j, P I j, Set.finite_iUnion fun I ↦
    Set.finite_iUnion fun j ↦ (hfin I.val I.property).image _, fun x hxΓ hx ↦ ?_⟩
  obtain ⟨I, -, hI⟩ := exists_sum_eq_zero_and_isNondegenerateSolution_compl hx
  have hIZ : Disjoint Iᶜ Z := disjoint_left.mpr fun j hj hjZ ↦
    hI.ne_zero ⟨j, hj⟩ (by simp [hZ j hjZ])
  have hne : Nonempty ↥(Iᶜ) := by
    by_contra h
    have : IsEmpty ↥(Iᶜ) := not_nonempty_iff.mp h
    exact (zero_ne_one (α := K)) (by simpa using hI.sum_eq_one)
  obtain ⟨j⟩ := hne
  exact ⟨j, Set.mem_iUnion_of_mem ⟨Iᶜ, hIZ⟩ (Set.mem_iUnion_of_mem j
    ⟨fun k ↦ x k, ⟨fun k ↦ hxΓ k, hI⟩, rfl⟩)⟩

/-- The coordinate-value step of Bombieri–Gubler, Corollary 7.4.3. If each restriction of
`a` to a subset of the indices has finitely many nondegenerate solutions in `Γ`, there is a
finite set containing some weighted term `a j * x j` of every solution in `Γ`. -/
theorem exists_finite_forall_exists_mul_mem_of_finite_restrict
    (hfin : ∀ I : Finset ι, {z : I → Kˣ | (∀ j, z j ∈ Γ) ∧
      IsNondegenerateSolution (fun j : I ↦ a j) (fun j ↦ (z j : K))}.Finite) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ, (∀ j, x j ∈ Γ) →
      ∑ j, a j * (x j : K) = 1 → ∃ j, a j * (x j : K) ∈ Φ := by
  obtain ⟨P, hP, hmem⟩ := exists_finite_forall_exists_apply_mem_of_finite_restrict
    (a := a) ∅ (by simp) (fun I _ ↦ hfin I)
  let term (p : ι × Kˣ) : K := a p.1 * (p.2 : K)
  refine ⟨term '' P, hP.image term, fun x hxΓ hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmem x hxΓ hx
  exact ⟨j, Set.mem_image_of_mem term hj⟩

end TauCeti
