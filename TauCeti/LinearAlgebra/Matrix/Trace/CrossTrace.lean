/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The second-order cross term of a list of matrices against a projection

For a square matrix `Q` and a list `L = [A₁, …, Aₘ]` of square matrices over a field,
`Matrix.crossTrace Q L` is `∑_{i < j} tr (Q Aᵢ (1 - Q) Aⱼ) + ½ ∑ᵢ tr (Q Aᵢ (1 - Q) Aᵢ)`. For an
orthogonal projection `Q` it is the second-order term, beyond `tr (Q ∑ Aᵢ)`, of the logarithm of
the determinant `det (1 + Q (exp A₁ ⋯ exp Aₘ - 1))` of the compression of `exp A₁ ⋯ exp Aₘ` to the
range of `Q`; that expansion is in `TauCeti.Analysis.Matrix.Exponential.Compression`. This file
holds the algebra of the cross term, which needs no analysis.

## Main definitions

* `Matrix.crossTrace Q L`: the second-order cross term
  `∑_{i < j} tr (Q Aᵢ (1 - Q) Aⱼ) + ½ ∑ᵢ tr (Q Aᵢ (1 - Q) Aᵢ)` of a list `L = [A₁, …, Aₘ]`.

## Main results

* `Matrix.crossTrace_eq_sum`: the cross term as a sum over the positions `i < j` of the list, plus
  half the diagonal terms; `Matrix.crossTrace_append`: the cross term of a concatenation.
* `Matrix.crossTrace_eq_zero_of_forall_commute`: the cross term vanishes when every matrix of the
  list commutes with the idempotent `Q`.
* `Matrix.crossTrace_map_conj`: the cross term is invariant under conjugation by an invertible
  matrix commuting with `Q`.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜]

/-- The second-order cross term of a list `[A₁, …, Aₘ]` of square matrices against `Q`:
`∑_{i < j} tr (Q Aᵢ (1 - Q) Aⱼ) + ½ ∑ᵢ tr (Q Aᵢ (1 - Q) Aᵢ)`. For an orthogonal projection `Q`
it is the second-order term, beyond `tr (Q ∑ Aᵢ)`, of the analytic logarithm of
`det (1 + Q (exp A₁ ⋯ exp Aₘ - 1))` that vanishes at `A₁ = ⋯ = Aₘ = 0`. -/
def crossTrace (Q : Matrix n n 𝕜) : List (Matrix n n 𝕜) → 𝕜
  | [] => 0
  | A :: L => (Q * A * (1 - Q) * A).trace / 2 + (Q * A * (1 - Q) * L.sum).trace + crossTrace Q L

@[simp]
theorem crossTrace_nil (Q : Matrix n n 𝕜) : crossTrace Q [] = 0 := (rfl)

@[simp]
theorem crossTrace_cons (Q A : Matrix n n 𝕜) (L : List (Matrix n n 𝕜)) :
    crossTrace Q (A :: L) =
      (Q * A * (1 - Q) * A).trace / 2 + (Q * A * (1 - Q) * L.sum).trace + crossTrace Q L :=
  (rfl)

/-- The cross term of a single matrix. The priority makes `simp` use this lemma, rather than
`crossTrace_cons` followed by `crossTrace_nil`, on a list of length one. -/
@[simp high]
theorem crossTrace_singleton (Q A : Matrix n n 𝕜) :
    crossTrace Q [A] = (Q * A * (1 - Q) * A).trace / 2 := by
  simp [crossTrace_cons]

/-- The cross term of a concatenation is the sum of the cross terms of the two lists and of the
cross term `tr (Q (∑ L₁) (1 - Q) (∑ L₂))` between them. -/
@[simp]
theorem crossTrace_append (Q : Matrix n n 𝕜) (L₁ L₂ : List (Matrix n n 𝕜)) :
    crossTrace Q (L₁ ++ L₂) =
      crossTrace Q L₁ + crossTrace Q L₂ + (Q * L₁.sum * (1 - Q) * L₂.sum).trace := by
  induction L₁ with
  | nil => simp
  | cons A L₁ ih =>
    simp only [List.cons_append, crossTrace_cons, ih, List.sum_append, List.sum_cons,
      Matrix.mul_add, Matrix.add_mul, trace_add]
    ring

/-- The cross term as a sum over the positions of the list: for `L = [A₁, …, Aₘ]`,
`crossTrace Q L = ∑_{i < j} tr (Q Aᵢ (1 - Q) Aⱼ) + ½ ∑ᵢ tr (Q Aᵢ (1 - Q) Aᵢ)`. -/
theorem crossTrace_eq_sum (Q : Matrix n n 𝕜) (L : List (Matrix n n 𝕜)) :
    crossTrace Q L =
      ∑ i : Fin L.length, ∑ j ∈ Ioi i, (Q * L[(i : ℕ)] * (1 - Q) * L[(j : ℕ)]).trace +
        (∑ i : Fin L.length, (Q * L[(i : ℕ)] * (1 - Q) * L[(i : ℕ)]).trace) / 2 := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [crossTrace_cons, ih, ← Fin.sum_univ_getElem L, Finset.mul_sum, trace_sum]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    ring

/-- The cross term vanishes when every matrix of the list commutes with the idempotent `Q`. -/
theorem crossTrace_eq_zero_of_forall_commute (Q : Matrix n n 𝕜) (hQ : IsIdempotentElem Q)
    {L : List (Matrix n n 𝕜)} (hL : ∀ A ∈ L, Commute Q A) : crossTrace Q L = 0 := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    have h0 : Q * A * (1 - Q) = 0 := by
      rw [(hL A List.mem_cons_self).eq, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        hQ.eq, sub_self, Matrix.mul_zero]
    simp [h0, ih fun B hB ↦ hL B (List.mem_cons_of_mem _ hB)]

/-- The cross term is invariant under conjugation of every matrix of the list by an invertible
matrix commuting with `Q`. -/
theorem crossTrace_map_conj {Q U : Matrix n n 𝕜} (hU : IsUnit U) (hQU : Commute Q U)
    (L : List (Matrix n n 𝕜)) : crossTrace Q (L.map fun A ↦ U * A * U⁻¹) = crossTrace Q L := by
  have hUU : U⁻¹ * U = 1 := nonsing_inv_mul U ((isUnit_iff_isUnit_det U).mp hU)
  have hQ' : U⁻¹ * (1 - Q) * U = 1 - Q := by
    rw [Matrix.mul_assoc, ((Commute.one_left U).sub_left hQU).eq, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  -- each term of the conjugated list is the conjugate of the original term
  have key (X Y : Matrix n n 𝕜) :
      (Q * (U * X * U⁻¹) * (1 - Q) * (U * Y * U⁻¹)).trace = (Q * X * (1 - Q) * Y).trace := by
    have h : Q * (U * X * U⁻¹) * (1 - Q) * (U * Y * U⁻¹) = U * (Q * X * (1 - Q) * Y) * U⁻¹ :=
      calc _ = Q * U * X * (U⁻¹ * (1 - Q) * U) * Y * U⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ', hQU.eq]; simp only [Matrix.mul_assoc]
    rw [h, trace_mul_cycle, hUU, Matrix.one_mul]
  induction L with
  | nil => rfl
  | cons A L ih => simp only [List.map_cons, crossTrace_cons, ih, list_sum_map_conj, key]

end Matrix
