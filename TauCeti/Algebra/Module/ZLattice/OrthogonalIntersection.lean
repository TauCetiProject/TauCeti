/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Projection

/-!
# Intersecting a lattice with the orthogonal complement of a rational subspace

Let `Δ` be a discrete full lattice in a finite-dimensional real inner product space `E` and `W` a
real subspace that is rational for `Δ`, meaning that `Δ ∩ W` spans `W`. Write `π : E → Wᗮ` for the
orthogonal projection. The dual of `π(Δ)` taken inside `Wᗮ` is `Δ^∨ ∩ Wᗮ`
(`ZLattice.dual_map_orthogonalProjectionOnto`), and `π(Δ)` is a full lattice in `Wᗮ` of covolume
`covolume Δ / covolume (Δ ∩ W)` (`ZLattice.covolume_map_orthogonalProjectionOnto`). Taking duals,
`Δ^∨ ∩ Wᗮ` is a full lattice in `Wᗮ` (`ZLattice.isZLattice_comap_dual_orthogonal`) of covolume
`covolume (Δ ∩ W) / covolume Δ` (`ZLattice.covolume_comap_dual_orthogonal`), every covolume being
taken for the volume of the inner product of `E`, `W` or `Wᗮ`.

For a unimodular lattice, `Δ^∨ = Δ` and `covolume Δ = 1`. Then `Wᗮ` is again rational for `Δ`
(`ZLattice.IsUnimodular.span_comap_orthogonal_eq_top`), and the two primitive intersections
`Δ ∩ W` and `Δ ∩ Wᗮ` have the same covolume
(`ZLattice.IsUnimodular.covolume_comap_orthogonal`). In particular this holds for `Δ = ℤⁿ`, the
`ℤ`-span of an orthonormal basis (`ZLattice.isUnimodular_span_orthonormalBasis`): for the line
`W = ℝ (1, 2)` in `ℝ²` both `ℤ (1, 2)` and `ℤ (2, -1)` have covolume `√5`. Self-duality cannot be
weakened to covolume one: for `Δ = ℤ (2, 0) ⊕ ℤ (0, 1/2)` and `W = ℝ (1, 0)` the two
intersections have covolumes `2` and `1/2`.

## Main statements

* `ZLattice.isZLattice_comap_dual_orthogonal`: if `Δ ∩ W` spans `W`, then `Δ^∨ ∩ Wᗮ` is a full
  lattice in `Wᗮ`.
* `ZLattice.covolume_comap_dual_orthogonal`: if `Δ ∩ W` spans `W`, then
  `covolume (Δ^∨ ∩ Wᗮ) = covolume (Δ ∩ W) / covolume Δ`.
* `ZLattice.IsUnimodular.span_comap_orthogonal_eq_top`: for unimodular `Δ`, if `Δ ∩ W` spans `W`,
  then `Δ ∩ Wᗮ` spans `Wᗮ`.
* `ZLattice.IsUnimodular.covolume_comap_orthogonal`: for unimodular `Δ`, if `Δ ∩ W` spans `W`,
  then `covolume (Δ ∩ Wᗮ) = covolume (Δ ∩ W)`.

## References

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in ℝⁿ*, Q. J. Math. 74
  (2023), 1253–1294, Corollary A.2, p. 1285, Proposition B.5 and Corollary B.6, p. 1291.
-/

public section

open MeasureTheory Module Submodule

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Δ : Submodule ℤ E} {W : Submodule ℝ E}

section Dual

variable [DiscreteTopology Δ] [IsZLattice ℝ Δ]

/-- If the intersection of a full lattice `Δ` with a real subspace `W` spans `W`, the dual
lattice `Δ^∨` meets `Wᗮ` in a full lattice of `Wᗮ`: the dual, taken inside `Wᗮ`, of the projection
of `Δ` to `Wᗮ`. -/
theorem isZLattice_comap_dual_orthogonal
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    IsZLattice ℝ (ZLattice.comap ℝ (dual Δ) Wᗮ.subtype) := by
  have := discreteTopology_map_orthogonalProjectionOnto hL
  have := isZLattice_map_orthogonalProjectionOnto hL
  refine ⟨?_⟩
  rw [← dual_map_orthogonalProjectionOnto]
  exact IsZLattice.span_top

variable [MeasurableSpace E] [BorelSpace E]

/-- **The covolume of the dual lattice in the orthogonal complement.** If the intersection of a
full lattice `Δ` with a real subspace `W` spans `W`, then `Δ^∨ ∩ Wᗮ` has covolume
`covolume (Δ ∩ W) / covolume Δ`, each covolume being taken for the volume of the inner product of
`E`, `W` or `Wᗮ`. -/
theorem covolume_comap_dual_orthogonal
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    covolume (ZLattice.comap ℝ (dual Δ) Wᗮ.subtype) =
      covolume (ZLattice.comap ℝ Δ W.subtype) / covolume Δ := by
  have := discreteTopology_map_orthogonalProjectionOnto hL
  have := isZLattice_map_orthogonalProjectionOnto hL
  rw [← dual_map_orthogonalProjectionOnto, covolume_dual, covolume_map_orthogonalProjectionOnto hL,
    inv_div]

end Dual

section Unimodular

/-- For a unimodular lattice `Δ`, if `Δ ∩ W` spans the real subspace `W`, then `Δ ∩ Wᗮ` spans
`Wᗮ`: the primitive intersection `Δ ∩ Wᗮ` is a full lattice in `Wᗮ`. -/
theorem IsUnimodular.span_comap_orthogonal_eq_top (h : IsUnimodular Δ)
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    span ℝ (ZLattice.comap ℝ Δ Wᗮ.subtype : Set Wᗮ) = ⊤ := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ Δ := ⟨h.span_eq_top⟩
  have := isZLattice_comap_dual_orthogonal hL
  rw [← h.dual_eq]
  exact IsZLattice.span_top

variable [MeasurableSpace E] [BorelSpace E]

/-- **The primitive orthogonal intersections have equal covolumes.** For a unimodular lattice
`Δ` and a real subspace `W` such that `Δ ∩ W` spans `W`, the intersections `Δ ∩ Wᗮ` and `Δ ∩ W`
have the same covolume, each for the volume of the inner product of `Wᗮ` or `W`. -/
theorem IsUnimodular.covolume_comap_orthogonal (h : IsUnimodular Δ)
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    covolume (ZLattice.comap ℝ Δ Wᗮ.subtype) = covolume (ZLattice.comap ℝ Δ W.subtype) := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ Δ := ⟨h.span_eq_top⟩
  conv_lhs => rw [← h.dual_eq]
  rw [covolume_comap_dual_orthogonal hL, h.covolume_eq_one, div_one]

end Unimodular

end ZLattice
