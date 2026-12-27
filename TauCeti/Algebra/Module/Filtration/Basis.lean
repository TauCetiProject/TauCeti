/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.HodgeNumber
public import TauCeti.Algebra.Module.Filtration.Jump
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# The filtration with prescribed jumps on a basis

Let `b` be a basis of a module and let `w` be a family of integers with the same index type. The
decreasing filtration `b.jumpFiltration w` has as its member at `i` the span of the basis
vectors `b j` with `i ≤ w j`. A vector lies in it exactly when its coordinates at the `j` with
`w j < i` vanish. The vector `b j` has the jump `w j`, and over a field the filtration has type
`w`, so its Hodge number is the sum of `w`.

This is the general form of a split filtration of a finite-dimensional space. For the standard basis
of a standard Frobenius block it gives the Hodge filtration of a rank-one filtered isocrystal with
coefficients.

## Main definitions

* `Module.Basis.jumpFiltration b w`: the filtration whose member at `i` is spanned by the `b j`
  with `i ≤ w j`.

## Main results

* `Module.Basis.mem_jumpFiltration_iff`: membership in terms of coordinates.
* `Module.Basis.hasFiltrationJump_jumpFiltration`: `b j` has the jump `w j`.
* `Module.Basis.hasFiltrationType_jumpFiltration`: the type of the filtration is `w`.
* `Module.Basis.jumpFiltration_le_comap_iff`: a linear map is filtered exactly when it is so on the
  basis vectors.
-/

public section

open TauCeti

namespace Module.Basis

section Semiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M)
  (w : ι → ℤ)

/-- The decreasing filtration whose member at `i` is spanned by the basis vectors `b j` with
`i ≤ w j`. -/
noncomputable def jumpFiltration (i : ℤ) : Submodule R M :=
  Submodule.span R (b '' {j | i ≤ w j})

/-- The defining formula of the filtration with prescribed jumps on a basis. -/
theorem jumpFiltration_def (i : ℤ) :
    b.jumpFiltration w i = Submodule.span R (b '' {j | i ≤ w j}) := (rfl)

variable {b w} {i : ℤ}

/-- A vector lies in the member at `i` exactly when its coordinates at the indices `j` with
`w j < i` vanish. -/
@[simp]
theorem mem_jumpFiltration_iff {x : M} :
    x ∈ b.jumpFiltration w i ↔ ∀ j, w j < i → b.repr x j = 0 := by
  simp [jumpFiltration_def, b.mem_span_image_iff_repr_eq_zero]

variable (b w) in
/-- The filtration with prescribed jumps on a basis is decreasing. -/
theorem antitone_jumpFiltration : Antitone (b.jumpFiltration w) := fun _ _ hij ↦
  Submodule.span_mono (Set.image_mono fun _ hj ↦ hij.trans hj)

/-- The basis vector `b j` has the jump `w j`. -/
theorem hasFiltrationJump_jumpFiltration [Nontrivial R] (j : ι) :
    HasFiltrationJump (b.jumpFiltration w) (b j) (w j) where
  mem := Submodule.subset_span ⟨j, le_refl (w j), rfl⟩
  notMem_add_one h := by simpa using mem_jumpFiltration_iff.1 h j (Int.lt_succ _)

/-- The jump of the basis vector `b j` is `w j`. -/
@[simp]
theorem filtrationJump_jumpFiltration [Nontrivial R] (j : ι) :
    filtrationJump (b.jumpFiltration w) (b j) = w j :=
  (hasFiltrationJump_jumpFiltration j).filtrationJump_eq (b.antitone_jumpFiltration w)

/-- A filtration with prescribed jumps on a basis is contained in the pullback of a decreasing
filtration along a linear map exactly when the images of the basis vectors lie in the prescribed
members. -/
theorem jumpFiltration_le_comap_iff {N : Type*} [AddCommMonoid N] [Module R N]
    {F : ℤ → Submodule R N} (hF : Antitone F) (f : M →ₗ[R] N) :
    (∀ i, b.jumpFiltration w i ≤ (F i).comap f) ↔ ∀ j, f (b j) ∈ F (w j) := by
  refine ⟨fun h j ↦ h _ (Submodule.subset_span ⟨j, le_refl (w j), rfl⟩), fun h i ↦ ?_⟩
  rw [jumpFiltration_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact hF hj (h j)

end Semiring

variable {ι K V : Type*} [Fintype ι] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The filtration with prescribed jumps `w` on a basis is of type `w`. -/
theorem hasFiltrationType_jumpFiltration (b : Basis ι K V) (w : ι → ℤ) :
    HasFiltrationType (b.jumpFiltration w) w where
  antitone := b.antitone_jumpFiltration w
  finrank_eq_card := finrank_eq_card_basis b
  finrank_eq i := by
    rw [jumpFiltration_def, b.linearIndependent.finrank_span_image, Set.ncard_eq_toFinset_card']
    simp

/-- The Hodge number of the filtration with prescribed jumps on a basis is the sum of the jumps. -/
@[simp]
theorem hodgeNumber_jumpFiltration (b : Basis ι K V) (w : ι → ℤ) :
    hodgeNumber (b.jumpFiltration w) = ∑ j, w j :=
  have := Module.Finite.of_basis b
  (b.hasFiltrationType_jumpFiltration w).hodgeNumber_eq

end Module.Basis
