/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ToLin

import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Indices of lattices spanned by the columns of a matrix

Let `S` be a commutative ring with an algebra `A`, for instance the integral finite adeles inside
the finite adeles. The `S`-span of the columns of a matrix `M` over `A` is the lattice of `M`. This
file compares indices of such lattices along a matrix `φ` (or `M` itself): if `φ` maps the lattice
of `M₁` into that of `C`, and the lattice of `M₂` onto a set containing the columns of `D`, the
index of the lattice of `C` in that of `D` divides that of `M₁` in `M₂`. Both results are instances
of `AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup`.

## Main results

* `Matrix.relIndex_span_col_dvd_relIndex_comap`: for a subalgebra `S` of `A` and an `A`-submodule
  `V` in the column space of `M`, the index of the lattice of `M` in the vectors of `V` over `S`
  divides the index of `Sᵅ` in the vectors `y` with `M y` over `S`.
* `Matrix.relIndex_span_col_dvd_of_mulVec`: the index of the lattice of `C` in that of `D` divides
  that of `M₁` in `M₂`, if `φ` maps the lattice of `M₁` into that of `C` and that of `M₂` onto a set
  containing the columns of `D`.

## References

Adapted from `New.Filling.submoduleIndex_colLattice_dvd_preimageLattice` and
`New.Filling.submoduleIndex_colLattice_dvd_of_mulVec`
(`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`S` is the ring of integral finite adeles of a CM field, and `V` the `A`-span of the columns of a
product `M G`.
-/

public section

namespace Matrix

section Subalgebra

variable {T A : Type*} [CommRing T] [CommRing A] [Algebra T A] {S : Subalgebra T A}

/-- Let `V` be an `A`-submodule of the column space of `M`. The index of the `S`-span of the
columns of `M` in the vectors of `V` over `S` divides the index of `Sᵅ` in the vectors `y` with
`M y` over `S`. -/
theorem relIndex_span_col_dvd_relIndex_comap {μ α : Type*} [Fintype α] (M : Matrix μ α A)
    {V : Submodule A (μ → A)} (hV : V ≤ LinearMap.range M.mulVecLin) :
    (Submodule.span S (Set.range M.col)).toAddSubgroup.relIndex
        ((AddSubgroup.pi Set.univ fun _ : μ ↦ S.toSubring.toAddSubgroup) ⊓ V.toAddSubgroup) ∣
      (AddSubgroup.pi Set.univ fun _ : α ↦ S.toSubring.toAddSubgroup).relIndex
        ((AddSubgroup.pi Set.univ fun _ : μ ↦ S.toSubring.toAddSubgroup).comap
          M.mulVecLin.toAddMonoidHom) := by
  refine AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup M.mulVecLin.toAddMonoidHom
    (fun y hy ↦ mem_span_col_iff.2 ⟨y, fun i ↦ (AddSubgroup.mem_pi Set.univ).1 hy i trivial,
      rfl⟩) AddSubgroup.le_normalizer_of_normal ?_
  rintro x ⟨hx, hxV⟩
  obtain ⟨c, rfl⟩ := hV hxV
  exact AddSubgroup.mem_sup_left ⟨c, hx, rfl⟩

end Subalgebra

variable {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]

/-- Let `φ` map the columns of `M₁` into the `S`-span of the columns of `C`, and map the `S`-span
of the columns of `M₂` onto a set containing the columns of `D`. Then the index of the `S`-span of
the columns of `C` in that of `D` divides the index of the `S`-span of the columns of `M₁` in that
of `M₂`. -/
theorem relIndex_span_col_dvd_of_mulVec {m n α β γ δ : Type*} [Fintype n]
    (φ : Matrix m n A) {M₁ : Matrix n α A} {M₂ : Matrix n β A} {C : Matrix m γ A}
    {D : Matrix m δ A} (h₁ : ∀ i, φ *ᵥ M₁.col i ∈ Submodule.span S (Set.range C.col))
    (h₂ : ∀ i, ∃ y ∈ Submodule.span S (Set.range M₂.col), φ *ᵥ y = D.col i) :
    (Submodule.span S (Set.range C.col)).toAddSubgroup.relIndex
        (Submodule.span S (Set.range D.col)).toAddSubgroup ∣
      (Submodule.span S (Set.range M₁.col)).toAddSubgroup.relIndex
        (Submodule.span S (Set.range M₂.col)).toAddSubgroup := by
  set L := φ.mulVecLin.restrictScalars S
  -- `L` maps the lattice of `M₁` into that of `C`, and that of `M₂` onto one containing `D`.
  have h_le₁ : Submodule.span S (Set.range M₁.col) ≤
      (Submodule.span S (Set.range C.col)).comap L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h₁)
  have h_le₂ : Submodule.span S (Set.range D.col) ≤
      (Submodule.span S (Set.range M₂.col)).map L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h₂)
  refine AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup L.toAddMonoidHom (fun x hx ↦ h_le₁ hx)
    AddSubgroup.le_normalizer_of_normal fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := h_le₂ hx
  exact AddSubgroup.mem_sup_left ⟨y, hy, hyx⟩

end Matrix
