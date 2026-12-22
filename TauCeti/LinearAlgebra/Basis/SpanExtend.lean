/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Extracting a basis from a spanning family

For an arbitrary spanning family in a vector space over a division ring, an indexed basis can be
extracted while retaining all indices in a prescribed linearly independent subset. This statement
has no finiteness assumption.

## Main results

* `LinearIndepOn.exists_basis_of_span_range_eq_top`: extends a prescribed linearly independent
  subset of indices of a spanning family to a basis drawn from the same family.
-/

public section

/-- In a vector space over a division ring, extract an indexed basis from a spanning family
while retaining any prescribed linearly independent subset of its indices. -/
theorem LinearIndepOn.exists_basis_of_span_range_eq_top {ι K V : Type*} [DivisionRing K]
    [AddCommMonoid V] [Module K V] {v : ι → V} {s : Set ι}
    (hi : LinearIndepOn K v s) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (t : Set ι) (b : Module.Basis t K V), s ⊆ t ∧ ∀ i : t, v i = b i := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let t := hi.extend (Set.subset_univ s)
  let b : Module.Basis t K V :=
    Module.Basis.mk (hi.linearIndepOn_extend (Set.subset_univ s)).linearIndependent_restrict
      (by rw [Set.range_domRestrict, hi.span_image_extend_eq_span_image, Set.image_univ, hv])
  exact ⟨t, b, hi.subset_extend (Set.subset_univ s), fun i ↦ by simp [b]⟩
