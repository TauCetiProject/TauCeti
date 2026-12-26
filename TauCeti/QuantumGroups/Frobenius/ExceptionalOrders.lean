/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import TauCeti.QuantumGroups.Frobenius.OrderData

import TauCeti.QuantumGroups.Frobenius.FiniteType

/-!
# The types and orders at which Lusztig's conditions fail

Let `A` be an indecomposable symmetrizable datum of finite type, and let `L` be an order. Lusztig's
conditions for the quantum Frobenius map depend only on the type of `A` and on the reduced order
`L'`, the order for the normalized symmetrizer. This file lists the cases in which they fail: types
`Bₙ`, `Cₙ` and `F₄` with `L' = 2`, and `G₂` with `L' = 2` or `L' = 3`. In all of them except `G₂`
with `L' = 2` the order `L'` is also divisible, so that neither nondivisibility nor Lusztig's
conditions are available as a hypothesis for a quantum Frobenius map.

## Conventions

The type named here is the type `t` of the datum `A` itself, not of the modified datum `A*`, which
belongs to the target of the Frobenius map. At `L' = 2` the modified datum of a datum of type `Bₙ`
has type `Cₙ` and conversely, so a list by targets exchanges the two.

The entry `aᵢⱼ` of `A.cartan` is the value of the root `αⱼ` on the coroot `hᵢ`, whereas
`TauCeti.DynkinType.cartanMatrix` and Mathlib's `CartanMatrix.B` and `CartanMatrix.C` follow
Bourbaki and have the value of `αᵢ` on `hⱼ` in this place. So the matrix of a datum of type `Bₙ` is
`CartanMatrix.C n`, and that of a datum of type `Cₙ` is `CartanMatrix.B n`. The hypothesis that `A`
has type `t` is therefore stated with the transpose of `t.cartanMatrix`. By
`TauCeti.SymmetrizableDatum.exists_dynkinType_of_isFiniteType` every nonempty `A` has a type.

## Main results

* `TauCeti.SymmetrizableDatum.not_lusztigConditions_iff_dynkinType`: the cases in which Lusztig's
  conditions fail.
* `TauCeti.SymmetrizableDatum.not_nondivisible_and_not_lusztigConditions_iff_dynkinType`: the cases
  in which moreover `L'` is divisible.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §35.1.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Theorem 5.4.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} [Fintype I] (A : SymmetrizableDatum I) {t : DynkinType}

/-- The values of the normalized symmetrizer of a datum of type `t`. -/
private theorem exists_normalizeSymmetrizer_eq_iff (ht : t.Valid) (e : I ≃ Fin t.rank)
    (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) (x : ℕ) :
    (∃ i, A.normalizeSymmetrizer.symmetrizer i = x) ↔ x = 1 ∨ (x : ℤ) = t.lacingNumber := by
  have hx : (x : ℤ) ∈ Set.range t.rootLength ↔ x = 1 ∨ (x : ℤ) = t.lacingNumber := by
    rw [DynkinType.range_rootLength ht]
    simp
  rw [← hx, Set.mem_range, ← e.exists_congr_right]
  exact exists_congr fun i ↦ by
    rw [← A.normalizeSymmetrizer_symmetrizer_eq_rootLength ht e he, Nat.cast_inj]

/-- **The cases in which `L'` is divisible and Lusztig's conditions fail.** Let `A` be a datum of
valid Dynkin type `t`: its matrix is the transpose of `t.cartanMatrix` up to a numbering `e` of the
indices. Let `L'` be the reduced order for `L`. Then `L'` is divisible for the normalized
symmetrizer and Lusztig's conditions fail at `L` if and only if `t` is `Bₙ`, `Cₙ` or `F₄` and `L' =
2`, or `t` is `G₂` and `L' = 3`. Here `t` is the type of `A`, not of the modified datum. -/
theorem not_nondivisible_and_not_lusztigConditions_iff_dynkinType (ht : t.Valid)
    (e : I ≃ Fin t.rank) (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) (L : ℕ) :
    ¬ A.normalizeSymmetrizer.Nondivisible (A.reducedOrder L) ∧ ¬ A.LusztigConditions L ↔
      ((∃ n, t = .B n ∨ t = .C n) ∨ t = .F4) ∧ A.reducedOrder L = 2 ∨
        t = .G2 ∧ A.reducedOrder L = 3 := by
  rw [A.not_nondivisible_and_not_lusztigConditions_iff (A.isFiniteType_of_dynkinType e he)
      (A.isIndecomposable_of_dynkinType ht e he),
    A.exists_normalizeSymmetrizer_eq_iff ht e he]
  generalize A.reducedOrder L = L'
  cases t <;> simp <;> omega

/-- **The cases in which Lusztig's conditions fail.** Let `A` be a datum of valid Dynkin type `t`:
its matrix is the transpose of `t.cartanMatrix` up to a numbering `e` of the indices. Let `L'` be
the reduced order for `L`. Lusztig's conditions fail at `L` if and only if `t` is `Bₙ`, `Cₙ` or
`F₄` and `L' = 2`, or `t` is `G₂` and `L'` is `2` or `3`. Here `t` is the type of `A`, not of the
modified datum. -/
theorem not_lusztigConditions_iff_dynkinType (ht : t.Valid)
    (e : I ≃ Fin t.rank) (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) (L : ℕ) :
    ¬ A.LusztigConditions L ↔
      ((∃ n, t = .B n ∨ t = .C n) ∨ t = .F4) ∧ A.reducedOrder L = 2 ∨
        t = .G2 ∧ (A.reducedOrder L = 2 ∨ A.reducedOrder L = 3) := by
  have hft := A.isFiniteType_of_dynkinType e he
  rcases L.eq_zero_or_pos with rfl | hL
  · -- At `L = 0` every `ℓᵢ` is zero, and Lusztig's conditions hold.
    have h : A.LusztigConditions 0 := by
      rw [A.lusztigConditions_iff_of_isFiniteType hft]
      intro i j _ hj
      simp [frobeniusOrder_def] at hj
    simp [h, reducedOrder_def]
  have hL' := A.reducedOrder_pos hL
  have hle : (∃ i, A.reducedOrder L ≤ A.normalizeSymmetrizer.symmetrizer i) ↔
      A.reducedOrder L = 1 ∨ (A.reducedOrder L : ℤ) ≤ t.lacingNumber := by
    have hr : ∃ r : ℕ, (r : ℤ) = t.lacingNumber ∧ 0 < r :=
      ⟨t.lacingNumber.toNat, by cases t <;> simp⟩
    obtain ⟨r, hr, hr0⟩ := hr
    have h := A.exists_normalizeSymmetrizer_eq_iff ht e he
    simp only [← hr, Nat.cast_inj, Nat.cast_le] at h ⊢
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h' ↦ ?_⟩
    · have := (h _).mp ⟨i, rfl⟩
      omega
    · obtain ⟨i, hi⟩ := (h r).mpr (.inr rfl)
      exact ⟨i, by omega⟩
  rw [A.lusztigConditions_iff_reducedOrder hft (A.isIndecomposable_of_dynkinType ht e he) hL]
  push Not
  rw [hle]
  generalize A.reducedOrder L = L' at *
  cases t <;> simp <;> omega

end TauCeti.SymmetrizableDatum
