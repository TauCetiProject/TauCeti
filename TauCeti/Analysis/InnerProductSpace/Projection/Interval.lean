/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Algebra.Module.Submodule.Finite
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.Projection.Nested
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# A basis for the orthogonal difference of two coordinate subspaces

For finite sets of indices `I ⊆ J` of a basis `b`, the subspace spanned by `J` and orthogonal
to the span of `I` has a basis indexed by `J \ I`. Its basis vectors are the projections of
the corresponding vectors of `b`, and its coordinates are the restrictions of the corresponding
coordinates of `b`. This works for oblique bases in an arbitrary inner product space.

For a simple coroot basis, this gives the relative coroots and their dual weights for
an interval of standard parabolics.
-/

public noncomputable section

open Finset Submodule
open scoped InnerProductSpace

namespace Module.Basis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : Basis ι 𝕜 E) {I J : Finset ι}

/-- The orthogonal complement of the span of `I` inside the span of `J`. -/
abbrev relativeSpan (I J : Finset ι) : Submodule 𝕜 E :=
  (span 𝕜 (b '' (I : Set ι)))ᗮ ⊓ span 𝕜 (b '' (J : Set ι))

/-- A vector lies in the relative span exactly when its pairings with the basis vectors in
`I` vanish and its coordinates outside `J` vanish. -/
-- Apply the coordinate test before `Submodule.mem_inf` splits the intersection.
@[simp high]
theorem mem_relativeSpan_iff {x : E} :
    x ∈ b.relativeSpan I J ↔ (∀ i ∈ I, ⟪b i, x⟫_𝕜 = 0) ∧ ∀ i ∉ J, b.repr x i = 0 := by
  rw [relativeSpan, Submodule.mem_inf, b.mem_span_image_iff_repr_eq_zero, Set.image_eq_range,
    mem_orthogonal_span_range_iff]
  simp only [Subtype.forall, Finset.mem_coe]

/-- Projection onto the relative span is the difference of the two coordinate-span projections. -/
theorem starProjection_relativeSpan_apply (h : I ⊆ J) (x : E) :
    (b.relativeSpan I J).starProjection x =
      (span 𝕜 (b '' (J : Set ι))).starProjection x -
      (span 𝕜 (b '' (I : Set ι))).starProjection x := by
  rw [← sub_apply, starProjection_sub_starProjection_of_le (by gcongr)]

/-- For an index outside `I`, subtracting the projection onto the span of `I` leaves the
coordinate of the projection onto the span of `J` unchanged. -/
theorem repr_starProjection_relativeSpan (h : I ⊆ J) (x : E) {i : ι} (hi : i ∉ I) :
    b.repr ((b.relativeSpan I J).starProjection x) i =
      b.repr ((span 𝕜 (b '' (J : Set ι))).starProjection x) i := by
  rw [b.starProjection_relativeSpan_apply h, map_sub, Finsupp.sub_apply]
  exact sub_eq_self.mpr (b.mem_span_image_iff_repr_eq_zero.mp (starProjection_apply_mem _ _) i hi)

variable [DecidableEq ι]

/-- The dimension of the orthogonal difference is the number of new indices. -/
theorem finrank_relativeSpan (h : I ⊆ J) :
    finrank 𝕜 (b.relativeSpan I J) = #(J \ I) := by
  refine finrank_add_inf_finrank_orthogonal' ?_ ?_
  · gcongr
  simp [b.linearIndependent.finrank_span_image, card_sdiff_of_subset h,
    Nat.add_sub_of_le (card_le_card h)]

/-- The basis of the orthogonal difference given by projecting the new basis vectors. -/
def relativeBasis (h : I ⊆ J) : Basis ↥(J \ I) 𝕜 (b.relativeSpan I J) :=
  let f : b.relativeSpan I J →ₗ[𝕜] (↥(J \ I) → 𝕜) :=
    LinearMap.pi fun i ↦ (b.coord i.val).comp (b.relativeSpan I J).subtype
  .ofEquivFun (f.linearEquivOfInjective (by
    refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ Subtype.ext ?_
    refine Submodule.disjoint_def.mp (orthogonal_disjoint _) x.val ?_ x.property.1
    refine b.mem_span_image_iff_repr_eq_zero.mpr fun i hi ↦ ?_
    by_cases hj : i ∈ J
    · simpa [f] using congrFun hx ⟨i, mem_sdiff.mpr ⟨hj, hi⟩⟩
    · exact (b.mem_relativeSpan_iff.mp x.property).2 i hj)
    (by simp [b.finrank_relativeSpan h]))

/-- Relative coordinates are ambient coordinates restricted to `J \ I`. -/
@[simp]
theorem relativeBasis_repr (h : I ⊆ J) (x : b.relativeSpan I J) (i : ↥(J \ I)) :
    (b.relativeBasis h).repr x i = b.repr (x : E) i.val := by
  simp [relativeBasis, ofEquivFun_repr_apply]

/-- The relative coordinates of the projection of `x` are the new coordinates of its
projection onto the span of `J`. -/
theorem relativeBasis_repr_orthogonalProjectionOnto (h : I ⊆ J) (x : E) (i : ↥(J \ I)) :
    (b.relativeBasis h).repr ((b.relativeSpan I J).orthogonalProjectionOnto x) i =
      b.repr ((span 𝕜 (b '' (J : Set ι))).starProjection x) i.val := by
  rw [relativeBasis_repr, ← starProjection_apply,
    b.repr_starProjection_relativeSpan h _ (mem_sdiff.mp i.property).2]

/-- Each relative basis vector is the projection of the original basis vector. -/
@[simp]
theorem relativeBasis_apply (h : I ⊆ J) (i : ↥(J \ I)) :
    b.relativeBasis h i = (b.relativeSpan I J).orthogonalProjectionOnto (b i.val) := by
  refine (b.relativeBasis h).ext_elem_iff.mpr fun j ↦ ?_
  rw [repr_self_apply, relativeBasis_repr_orthogonalProjectionOnto,
    starProjection_eq_self_iff.mpr (b.self_mem_span_image.mpr (sdiff_subset i.property)),
    repr_self_apply]
  simp only [Subtype.val_inj]

/-- Pairing with a relative basis vector first removes the component in the smaller span.
Only indices in `J` are tested, so no projection onto the larger span is needed. -/
theorem inner_orthogonalProjectionOnto_relativeBasis (h : I ⊆ J) (x : E) (i : ↥(J \ I)) :
    ⟪(b.relativeSpan I J).orthogonalProjectionOnto x, b.relativeBasis h i⟫_𝕜 =
      ⟪x - (span 𝕜 (b '' (I : Set ι))).starProjection x, b i.val⟫_𝕜 := by
  rw [relativeBasis_apply, inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← starProjection_apply, b.starProjection_relativeSpan_apply h,
    inner_sub_left, inner_sub_left, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (b.self_mem_span_image.mpr (sdiff_subset i.property))]

/-- In the ambient space, a relative basis vector depends only on the lower endpoint. -/
theorem coe_relativeBasis_apply (h : I ⊆ J) (i : ↥(J \ I)) :
    (b.relativeBasis h i : E) = (span 𝕜 (b '' (I : Set ι)))ᗮ.starProjection (b i.val) := by
  rw [relativeBasis_apply, ← starProjection_apply, b.starProjection_relativeSpan_apply h,
    starProjection_eq_self_iff.mpr (b.self_mem_span_image.mpr (sdiff_subset i.property)),
    starProjection_orthogonal_val]

/-- In the ambient space, a vector of the inner-product dual basis depends only on the
upper endpoint. Indeed, its pairing with any vector is a coordinate of the projection
onto the span of `J`. -/
theorem coe_dualBasis_relativeBasis_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : Basis ι ℝ F)
    {M : Finset ι} (h : I ⊆ J) (h' : M ⊆ J) {i : ι} (hi : i ∈ J \ I) (hi' : i ∈ J \ M) :
    (LinearMap.BilinForm.dualBasis (innerₗ _) TauCeti.nondegenerate_inner
      (c.relativeBasis h) ⟨i, hi⟩ : F) =
    (LinearMap.BilinForm.dualBasis (innerₗ _) TauCeti.nondegenerate_inner
      (c.relativeBasis h') ⟨i, hi'⟩ : F) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [← inner_orthogonalProjectionOnto_eq_of_mem_left, inner_dualBasis_left,
    relativeBasis_repr_orthogonalProjectionOnto, ← inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_dualBasis_left, relativeBasis_repr_orthogonalProjectionOnto]

end Module.Basis
