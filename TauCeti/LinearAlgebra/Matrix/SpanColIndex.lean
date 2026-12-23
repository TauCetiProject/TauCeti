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

Let `S` be a subalgebra of a commutative ring `A`, for instance the integral finite adeles in the
finite adeles. The `S`-span of the columns of a matrix `M` over `A` is the lattice of `M`. This
file compares indices of such lattices along a matrix `φ` (or `M` itself): if `φ` maps the lattice
of `M₁` into that of `C`, and the lattice of `M₂` onto a set containing the columns of `D`, the
index of the lattice of `C` in that of `D` divides that of `M₁` in `M₂`. Both are instances of
`AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup`.

## Main results

* `Matrix.relIndex_span_col_dvd_relIndex_comap`: for `P = M G`, the index of the lattice of `M` in
  the vectors over `S` of the `A`-span of the columns of `P` divides the index of `Sᵅ` in the
  vectors `y` with `M y` over `S`.
* `Matrix.relIndex_span_col_dvd_of_mulVec`: the index of the lattice of `C` in that of `D` divides
  that of `M₁` in `M₂`, if `φ` maps the columns of `M₁` into the lattice of `C` and some column of
  `M₂` onto each column of `D`.

## References

Adapted from `New.Filling.submoduleIndex_colLattice_dvd_preimageLattice` and
`New.Filling.submoduleIndex_colLattice_dvd_of_mulVec`
(`src/New/Spanning/RemainingTerms/OrthogonalLifts.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
`S` is the ring of integral finite adeles of a CM field.
-/

public section

namespace Matrix

variable {T A : Type*} [CommRing T] [CommRing A] [Algebra T A] {S : Subalgebra T A}

/-- Let `P = M G`. The index of the `S`-span of the columns of `M` in the vectors over `S` of the
`A`-span of the columns of `P` divides the index of `Sᵅ` in the vectors `y` with `M y` over
`S`. -/
theorem relIndex_span_col_dvd_relIndex_comap {μ α β : Type*} [Fintype α] [Finite β]
    (M : Matrix μ α A) (G : Matrix α β A) :
    (Submodule.span S (Set.range M.col)).toAddSubgroup.relIndex
        ((AddSubgroup.pi Set.univ fun _ : μ ↦ S.toSubring.toAddSubgroup) ⊓
          (Submodule.span A (Set.range (M * G).col)).toAddSubgroup) ∣
      (AddSubgroup.pi Set.univ fun _ : α ↦ S.toSubring.toAddSubgroup).relIndex
        ((AddSubgroup.pi Set.univ fun _ : μ ↦ S.toSubring.toAddSubgroup).comap
          M.mulVecLin.toAddMonoidHom) := by
  have := Fintype.ofFinite β
  refine AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup M.mulVecLin.toAddMonoidHom
    (fun y hy ↦ mem_span_col_iff.2 ⟨y, fun i ↦ (AddSubgroup.mem_pi Set.univ).1 hy i trivial,
      rfl⟩) (by rw [AddSubgroup.normalizer_eq_top]; exact le_top) ?_
  rintro x ⟨hx, hxs⟩
  -- Membership in the infimum unfolds to membership in each factor.
  have hxs' : x ∈ LinearMap.range (M * G).mulVecLin := by
    rw [range_mulVecLin]
    exact hxs
  obtain ⟨c, rfl⟩ := hxs'
  rw [mulVecLin_apply, ← mulVec_mulVec] at hx ⊢
  exact AddSubgroup.mem_sup_left ⟨G *ᵥ c, hx, rfl⟩

/-- Let `φ` map the columns of `M₁` into the `S`-span of the columns of `C`, and map some column
of `M₂` onto each column of `D`. Then the index of the `S`-span of the columns of `C` in that of
`D` divides the index of the `S`-span of the columns of `M₁` in that of `M₂`. -/
theorem relIndex_span_col_dvd_of_mulVec {m n α β γ δ : Type*} [Fintype n]
    (φ : Matrix m n A) {M₁ : Matrix n α A} {M₂ : Matrix n β A} {C : Matrix m γ A}
    {D : Matrix m δ A} (h₁ : ∀ i, φ *ᵥ M₁.col i ∈ Submodule.span S (Set.range C.col))
    (h₂ : ∀ i, ∃ j, φ *ᵥ M₂.col j = D.col i) :
    (Submodule.span S (Set.range C.col)).toAddSubgroup.relIndex
        (Submodule.span S (Set.range D.col)).toAddSubgroup ∣
      (Submodule.span S (Set.range M₁.col)).toAddSubgroup.relIndex
        (Submodule.span S (Set.range M₂.col)).toAddSubgroup := by
  set L := φ.mulVecLin.restrictScalars S
  -- `L` maps the lattice of `M₁` into that of `C`, and that of `M₂` onto one containing `D`.
  have h_le₁ : Submodule.span S (Set.range M₁.col) ≤
      (Submodule.span S (Set.range C.col)).comap L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h₁)
  choose j hj using h₂
  have h_le₂ : Submodule.span S (Set.range D.col) ≤
      (Submodule.span S (Set.range M₂.col)).map L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
      ⟨M₂.col (j i), Submodule.subset_span ⟨j i, rfl⟩, hj i⟩)
  refine AddSubgroup.relIndex_dvd_of_le_comap_of_le_map_sup L.toAddMonoidHom (fun x hx ↦ h_le₁ hx)
    (by rw [AddSubgroup.normalizer_eq_top]; exact le_top) fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := h_le₂ hx
  exact AddSubgroup.mem_sup_left ⟨y, hy, hyx⟩

end Matrix
