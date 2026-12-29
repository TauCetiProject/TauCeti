/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.Separation.Basic

/-!
# Locally closed subsets and locally closed points of a scheme

A locally closed subset of a scheme is closed in an affine open neighbourhood of each of its points.
Hence a locally closed point is a closed point of an affine open subscheme, and every nonempty
locally closed subset contains a locally closed point, although it need not contain a closed point
of the scheme.

## Main results

* `AlgebraicGeometry.Scheme.exists_isAffineOpen_isClosed_preimage`: a locally closed subset is
  closed in an affine open neighbourhood of each of its points.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_isClosed_singleton`: a locally closed point is a
  closed point of an affine open subscheme.
* `AlgebraicGeometry.Scheme.exists_isLocallyClosed_singleton_mem`: every nonempty locally closed
  subset of a scheme contains a locally closed point.
-/

public section

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

/-- Every point of a locally closed subset `S` of a scheme has an affine open neighbourhood in which
`S` is closed. -/
theorem exists_isAffineOpen_isClosed_preimage {S : Set X} (hS : IsLocallyClosed S) {x : X}
    (hx : x ∈ S) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ IsClosed (V.ι ⁻¹' S) := by
  obtain ⟨O, C, hO, hC, rfl⟩ := hS
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, hO⟩) hx.1
  have h : V.ι ⁻¹' O = Set.univ := Set.eq_univ_of_forall fun y ↦ hVO y.property
  refine ⟨V, hV, hxV, ?_⟩
  rw [Set.preimage_inter, h, Set.univ_inter]
  exact hC.preimage V.ι.continuous

/-- A locally closed point of a scheme is a closed point of an affine open subscheme. -/
theorem exists_isAffineOpen_isClosed_singleton {x : X} (hx : IsLocallyClosed {x}) :
    ∃ V : X.Opens, IsAffineOpen V ∧ ∃ y : V.toScheme, V.ι y = x ∧ IsClosed {y} := by
  obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_isClosed_preimage hx rfl
  obtain ⟨y, rfl⟩ : x ∈ Set.range V.ι := V.range_ι.symm ▸ hxV
  refine ⟨V, hV, y, rfl, ?_⟩
  rwa [← V.ι.isOpenEmbedding.injective.preimage_image {y}, Set.image_singleton]

/-- Every nonempty locally closed subset of a scheme contains a locally closed point. -/
theorem exists_isLocallyClosed_singleton_mem {S : Set X} (hS : IsLocallyClosed S)
    (hne : S.Nonempty) : ∃ x ∈ S, IsLocallyClosed {x} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, hxV, h⟩ := exists_isAffineOpen_isClosed_preimage hS hx
  have : IsAffine V := hV
  obtain ⟨y, hyS, hy⟩ := h.exists_closed_singleton ⟨⟨x, hxV⟩, hx⟩
  refine ⟨V.ι y, hyS, ?_⟩
  rw [← Set.image_singleton]
  exact hy.isLocallyClosed.image V.ι.isOpenEmbedding.isInducing
    V.ι.isOpenEmbedding.isOpen_range.isLocallyClosed

end AlgebraicGeometry.Scheme
