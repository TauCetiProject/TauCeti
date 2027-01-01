/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Elementary substructures

Additions to Mathlib's `Mathlib.ModelTheory.ElementarySubstructures` providing basic first-order
witness-transfer lemmas without depending on infinitary model-existence machinery.

## Main results

* `FirstOrder.Language.ElementarySubstructure.exists_mem_realize`: existential witness transfer
  for bounded formulas with parameters and prior bound variables in an elementary substructure.
* `FirstOrder.Language.ElementarySubstructure.mem_of_unique_realize`: membership of the unique
  witness of a bounded formula with parameters and prior bound variables in an elementary
  substructure.
* `FirstOrder.Language.ElementarySubstructure.mem_of_unique_realize_formula`: membership of the
  unique witness of a parameter-free unary formula in every elementary substructure.
-/

public section

namespace FirstOrder

namespace Language

namespace ElementarySubstructure

open BoundedFormula

variable {L : Language} {M : Type*} [L.Structure M]

/-- If a bounded formula with parameters and prior bound variables in an elementary substructure
`X` has a witness in the ambient structure `M`, then it has a witness in `X`. -/
theorem exists_mem_realize {α : Type*} {n : ℕ} (X : L.ElementarySubstructure M)
    (φ : L.BoundedFormula α (n + 1)) (v : α → X) (xs : Fin n → X)
    (h : ∃ y : M, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y)) :
    ∃ y ∈ X, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y) := by
  have hex : φ.ex.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) := realize_ex.2 h
  have hmap₁ := X.subtype.map_boundedFormula φ.ex v xs
  rw [coe_subtype] at hmap₁
  obtain ⟨z, hz⟩ := realize_ex.1 (hmap₁.1 hex)
  have hzv := (X.subtype.map_boundedFormula φ v (Fin.snoc xs z)).2 hz
  rw [coe_subtype, Fin.comp_snoc] at hzv
  exact ⟨z.val, z.prop, hzv⟩

/-- If a bounded formula with parameters and prior bound variables in an elementary substructure
`X` has a unique witness `y` in `M`, then `y ∈ X`. -/
theorem mem_of_unique_realize {α : Type*} {n : ℕ} (X : L.ElementarySubstructure M)
    (φ : L.BoundedFormula α (n + 1)) (v : α → X) (xs : Fin n → X) {y : M}
    (hy : φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y))
    (huniq : ∀ z : M, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) z) → z = y) :
    y ∈ X := by
  obtain ⟨z, hzX, hz⟩ := X.exists_mem_realize φ v xs ⟨y, hy⟩
  exact huniq z hz ▸ hzX

/-- If a parameter-free unary formula `φ` holds uniquely of `y` in `M`, then `y` belongs to every
elementary substructure `X` of `M`. -/
theorem mem_of_unique_realize_formula (X : L.ElementarySubstructure M)
    (φ : L.Formula (Fin 1)) {y : M} (hφ : ∀ z : M, φ.Realize ![z] ↔ z = y) : y ∈ X := by
  refine X.mem_of_unique_realize (BoundedFormula.relabel (k := 0) Sum.inr φ)
    Empty.elim ![] ?_ ?_
  · rw [Matrix.empty_eq (Subtype.val ∘ (![] : Fin 0 → X)), Matrix.Fin.snoc_vecEmpty,
      Formula.realize_relabel_sumInr]
    exact (hφ y).2 rfl
  · intro z hz
    rw [Matrix.empty_eq (Subtype.val ∘ (![] : Fin 0 → X)), Matrix.Fin.snoc_vecEmpty,
      Formula.realize_relabel_sumInr] at hz
    exact (hφ z).1 hz

end ElementarySubstructure

end Language

end FirstOrder
