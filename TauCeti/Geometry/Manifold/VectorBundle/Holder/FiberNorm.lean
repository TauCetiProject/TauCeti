/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.FiberNorm

/-!
# Fibre norms of Hölder sections

Let `V → M` be a real vector bundle with finite-dimensional model fibre and a continuous fibre
norm. The norm of the Hölder space `C^{k,α}(V)` (`TauCeti.HolderSection`) is defined through the
charts of a finite bundle atlas, where the readings of a section are comparable with its values
(`TauCeti.FiniteBundleAtlas.exists_norm_coord_chart_le_and_norm_le`). So the fibre norms of the
values of an element of `C^{k,α}(V)` are bounded by a multiple of its norm.

## Main results

* `TauCeti.HolderSection.exists_forall_norm_toSection_le`: the bound on the values of the elements
  of `C^{k,α}(V)`.
-/

public section

open Bundle
open scoped Manifold NNReal

namespace TauCeti.HolderSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0}

/-- The fibre norms of the values of an element of `C^{k,α}(V)` are bounded by a multiple of its
norm. -/
theorem exists_forall_norm_toSection_le :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A k α) (x : M), ‖toSection w x‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_coord_chart_le_and_norm_le
  refine ⟨C, fun w x ↦ ?_⟩
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  exact ((hC _ i x hi).2).trans (by
    gcongr
    exact norm_coord_toSection_le w i ⟨_, A.mem_image.2 ⟨x, hi, rfl⟩⟩)

end TauCeti.HolderSection
