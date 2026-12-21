/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Algebra.Module.Submodule.Finite
public import TauCeti.Data.Finset.Equiv
public import TauCeti.LinearAlgebra.Span.Range
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.Projection.DualNorm

/-!
# Projection onto a common kernel of inner products

A finite family of vectors defines coordinates by pairing with each vector. For a set
`t` of free coordinates, `TauCeti.faceProjection` projects onto the subspace where all
other coordinates vanish. It depends only on the span of the omitted vectors.
-/

public noncomputable section

open Finset Submodule

attribute [local instance] Module.Finite.span_range

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι] [DecidableEq ι]

namespace TauCeti

/-- Orthogonal projection to the subspace on which the coordinates outside `t` vanish. -/
def faceProjection (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (v : ι → E) (t : Finset ι) :
    E →L[𝕜] E :=
  (span 𝕜 (Set.range (v ∘ (Subtype.val : ↥(tᶜ) → ι))))ᗮ.starProjection

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]

theorem faceProjection_def (v : ι → E) (t : Finset ι) :
    faceProjection 𝕜 v t =
      (span 𝕜 (Set.range (v ∘ (Subtype.val : ↥(tᶜ) → ι))))ᗮ.starProjection := (rfl)

/-- Specifying the omitted coordinates projects off the span of their vectors. -/
theorem faceProjection_compl_eq (v : ι → E) (t : Finset ι) :
    faceProjection 𝕜 v tᶜ = (span 𝕜 (v '' (t : Set ι)))ᗮ.starProjection := by
  simp only [faceProjection_def, Set.range_comp v, Subtype.range_val_subtype,
    compl_compl, Finset.setOfPred_mem]

/-- Projecting first to a larger face does not change the projection to a smaller one. -/
theorem faceProjection_comp_of_subset (v : ι → E) {s t : Finset ι} (h : s ⊆ t) :
    faceProjection 𝕜 v s ∘L faceProjection 𝕜 v t = faceProjection 𝕜 v s := by
  rw [← compl_compl s, ← compl_compl t, faceProjection_compl_eq, faceProjection_compl_eq]
  exact starProjection_comp_starProjection_of_le
    (orthogonal_le (span_mono (Set.image_mono (coe_subset.mpr (compl_subset_compl.mpr h)))))

/-- Projecting a vector to a larger face first leaves its smaller face projection unchanged. -/
@[simp] theorem faceProjection_faceProjection_of_subset (v : ι → E) {s t : Finset ι}
    (h : s ⊆ t) (x : E) :
    faceProjection 𝕜 v s (faceProjection 𝕜 v t x) = faceProjection 𝕜 v s x := by
  rw [← ContinuousLinearMap.comp_apply, faceProjection_comp_of_subset v h]

/-- Projection fixes exactly the vectors orthogonal to the omitted vectors. -/
@[simp] theorem faceProjection_eq_self_iff (v : ι → E) (t : Finset ι) (x : E) :
    faceProjection 𝕜 v t x = x ↔ ∀ i ∉ t, inner 𝕜 (v i) x = 0 := by
  rw [faceProjection_def, starProjection_eq_self_iff, mem_orthogonal_span_range_iff]
  simp

end TauCeti

open TauCeti

namespace LinearIndependent

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]

/-- For an independent family exactly the omitted coordinates vanish after projection. -/
theorem innerSL_comp_faceProjection_eq_zero_iff {v : ι → E} (hv : LinearIndependent 𝕜 v)
    (t : Finset ι) (i : ι) :
    (_root_.innerSL 𝕜 (v i)).comp (faceProjection 𝕜 v t) = 0 ↔ i ∉ t := by
  simp only [faceProjection_def, innerSL_comp_starProjection_eq_zero_iff, orthogonal_orthogonal]
  rw [Set.range_comp, Subtype.range_coe, ← mem_compl]
  exact ⟨fun h ↦ of_not_not fun hi ↦ hv.notMem_span_image hi h,
    fun hi ↦ subset_span (Set.mem_image_of_mem v hi)⟩

/-- If the omitted vectors of the second family are independent and lie in the span of
the omitted vectors of the first, the projections coincide after relabelling. -/
theorem faceProjection_eq_of_mem_span_image {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : ι → E} {v : κ → E} {e : ι ≃ κ} {t : Finset ι}
    (hv : LinearIndependent 𝕜 ((v ∘ e) ∘ (Subtype.val : ↥(tᶜ) → ι)))
    (h : ∀ i ∈ tᶜ, v (e i) ∈ span 𝕜 (u '' (↑(tᶜ) : Set ι))) :
    faceProjection 𝕜 u t = faceProjection 𝕜 v (e.finsetCongr t) := by
  rw [faceProjection_def, faceProjection_def]
  congr! 2
  rw [e.compl_finsetCongr, Set.range_comp v, Subtype.range_coe,
    image_coe_map _ e.toEmbedding, Equiv.coe_toEmbedding]
  refine (hv.span_range_eq_of_mem_span ?_).symm
  rw [Set.range_comp, Subtype.range_coe]
  simpa only [Function.comp_apply, Subtype.forall] using h

end LinearIndependent
