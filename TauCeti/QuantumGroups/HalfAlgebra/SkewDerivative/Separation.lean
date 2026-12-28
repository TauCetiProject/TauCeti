/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation.Flat

/-!
# Separation of tensors by the skew derivatives of the half algebra

Let `f` be the half algebra of a symmetric braiding over a commutative ring `R`, with left skew
derivatives `Lᵢ` and augmentation `f → R`. An element of `f` that is killed by the augmentation and
by every `Lᵢ` is zero. This file extends the statement to `f ⊗ M` for flat `M`. The number of
generators may be infinite, because only finitely many `Lᵢ` are nonzero on a given element.

## Main results

* `TauCeti.finite_setOf_halfRemove_ne_zero`: `Lᵢ x ≠ 0` for only finitely many `i`.
* `TauCeti.eq_zero_of_forall_rTensor_halfRemove_eq_zero`: the skew derivatives and the augmentation
  of the first factor separate the elements of `f ⊗ M`.
-/

public section

open TensorProduct

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i}

/-- Only finitely many left skew derivatives `Lᵢ` are nonzero on a given element. -/
theorem finite_setOf_halfRemove_ne_zero (x : Half χ hχ) : {i | halfRemove χ hχ i x ≠ 0}.Finite := by
  induction x using half_induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | generator j =>
    refine (Set.finite_singleton j).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, halfRemove_generator, ne_eq, ite_eq_right_iff, not_forall] at hi
    exact hi.1
  | add x y hx hy =>
    refine (hx.union hy).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [map_add, h.1, h.2, add_zero])
  | mul x y hx hy =>
    refine (hx.union hy).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [SigmaDerivation.leibniz, h.1, h.2, mul_zero, zero_mul, add_zero])

/-- **Separation by skew derivatives**: for a flat module `M`, an element of `f ⊗ M` is zero if the
augmentation and every skew derivative `Lᵢ` kill its first factor. -/
theorem eq_zero_of_forall_rTensor_halfRemove_eq_zero {M : Type*} [AddCommMonoid M] [Module R M]
    [Module.Flat R M] {s : Half χ hχ ⊗[R] M}
    (h : ∀ i, (halfRemove χ hχ i).toLinearMap.rTensor M s = 0)
    (h0 : (halfAugmentation χ hχ).toLinearMap.rTensor M s = 0) : s = 0 := by
  refine tensor_eq_zero_of_forall_rTensor_eq_zero_of_flat (P := fun _ => Half χ hχ)
    (fun j : Option I => j.elim (Algebra.linearMap R _ ∘ₗ (halfAugmentation χ hχ).toLinearMap)
      fun i => (halfRemove χ hχ i).toLinearMap) (fun x hx => ?_) (fun x => ?_) s fun j => ?_
  · rw [(forall_halfRemove_eq_zero_iff _ _ x).1 fun i => hx (some i)]
    exact hx none
  · refine (((finite_setOf_halfRemove_ne_zero x).image some).insert none).subset fun j hj => ?_
    cases j with
    | none => exact Set.mem_insert _ _
    | some i => exact Set.mem_insert_of_mem _ ⟨i, hj, rfl⟩
  · cases j with
    | none => simp only [Option.elim, LinearMap.rTensor_comp, LinearMap.comp_apply, h0, map_zero]
    | some i => exact h i

end TauCeti
