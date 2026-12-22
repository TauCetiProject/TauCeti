/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde determinants for ordered indices, with blocks

Mathlib's `Matrix.det_vandermonde` is for matrices indexed by `Fin n`. Here the indices form a
finite type ordered by a map `l` to a linear order, and the exponent of the column `b` is the number
of the indices below `b`. The second result has a block for each value of a labelling `ε`: entries
between different labels vanish, and only indices with the label of `b` are counted.

## Main results

* `Matrix.det_of_pow_card_lt`: the Vandermonde determinant for indices ordered by an injective map.
* `Matrix.det_of_ite_pow_card_lt`: the same with a block for each label.
-/

public section

open Finset

namespace Matrix

variable {ι α S R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [CommRing R]

/-- **The Vandermonde determinant for ordered indices.** Let `l` be an injective map from a finite
type to a linear order. The matrix with entry `x a ^ k` at `(a, b)`, where `k` is the number of the
`c` with `l c < l b`, has determinant `∏ (x a - x b)` over the pairs with `l b < l a`. -/
theorem det_of_pow_card_lt {l : ι → α} (hl : l.Injective) (x : ι → R) :
    (of fun a b ↦ x a ^ #{c | l c < l b}).det = ∏ a, ∏ b with l b < l a, (x a - x b) := by
  let : LinearOrder ι := LinearOrder.lift' l hl
  have hlt (a b : ι) : l a < l b ↔ a < b := Iff.rfl
  simp only [hlt]
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hcard (j : Fin (Fintype.card ι)) : #{c | c < e j} = (j : ℕ) := by
    rw [← Fin.card_Iio j, ← card_map e.toEquiv.toEmbedding]
    congr 1
    ext c
    simp [e.symm_apply_lt]
  have hv : (of fun a b ↦ x a ^ #{c | c < b}).submatrix e e = vandermonde (x ∘ e) := by
    ext i j
    simp [vandermonde_apply, hcard]
  rw [← det_submatrix_equiv_self e.toEquiv]
  refine (congrArg det hv).trans ?_
  rw [det_vandermonde, prod_comm' (t' := univ) (s' := fun j ↦ Iio j) (by simp)]
  refine Fintype.prod_equiv e.toEquiv _ _ fun j ↦ ?_
  refine prod_equiv e.toEquiv (fun i ↦ ?_) fun i _ ↦ rfl
  simp

/-- **The Vandermonde determinant with blocks.** Let `ε` be a labelling of a finite type and `l` a
map to a linear order that is injective on each label. The matrix with entry `x a ^ k` at `(a, b)`
if `ε a = ε b`, where `k` is the number of the `c` with `ε c = ε b` and `l c < l b`, and entry `0`
otherwise, has determinant `∏ (x a - x b)` over the pairs with `ε a = ε b` and `l b < l a`. -/
theorem det_of_ite_pow_card_lt [DecidableEq S] {ε : ι → S} {l : ι → α}
    (hl : Function.Injective fun a ↦ (ε a, l a)) (x : ι → R) :
    (of fun a b ↦ if ε a = ε b then x a ^ #{c | ε c = ε b ∧ l c < l b} else 0).det =
      ∏ a, ∏ b with ε a = ε b ∧ l b < l a, (x a - x b) := by
  -- Any linear order of the labels makes the matrix block triangular.
  let : LinearOrder S := by
    classical exact linearOrderOfSTO WellOrderingRel
  set M : Matrix ι ι R :=
    of fun a b ↦ if ε a = ε b then x a ^ #{c | ε c = ε b ∧ l c < l b} else 0 with hM
  have hblock : M.BlockTriangular ε := fun a b hab ↦ by simp [hM, hab.ne']
  rw [hblock.det, ← prod_fiberwise_of_maps_to (g := ε) (t := univ.image ε) (by simp)]
  refine prod_congr rfl fun s _ ↦ ?_
  have hsq : M.toSquareBlock ε s =
      of fun a b : {a // ε a = s} ↦ x a ^ #{c : {a // ε a = s} | l c < l b} := by
    ext ⟨a, rfl⟩ ⟨b, hb⟩
    have hcard : #{c | ε c = ε a ∧ l c < l b} = #{c : {c // ε c = ε a} | l c < l b} := by
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1
      ext c
      simp [and_comm]
    simp [hM, hb, hcard]
  rw [hsq, det_of_pow_card_lt (l := fun a : {a // ε a = s} ↦ l a)
    (fun a b h ↦ Subtype.ext (hl (Prod.ext (a.property.trans b.property.symm) h))) fun a ↦ x a,
    prod_subtype {a | ε a = s} (p := fun a ↦ ε a = s) (by simp)]
  refine prod_congr rfl fun a _ ↦ ?_
  refine (prod_map _ (Function.Embedding.subtype _) fun b ↦ x a - x b).symm.trans ?_
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext b
  simp [a.property, and_comm, eq_comm (a := s)]

end Matrix
