/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Fibre norms in the charts of a finite bundle atlas

Let `V → M` be a real vector bundle with finite-dimensional model fibre `F` and a continuous fibre
norm, and `A` a finite bundle atlas of `V`. The domains of the charts of `A` have compact closure
inside the base sets of the trivializations, so the norm of the value of a section at a point and
the norm in `F` of its reading in a chart around that point are comparable, with one constant for
all charts, points and sections. In particular the fibre norms of the values of an element of the
Hölder space `C^{k,α}(V)` are bounded by a multiple of its norm.

## Main results

* `TauCeti.FiniteBundleAtlas.exists_norm_coord_chart_le_and_norm_le`: the comparison.
* `TauCeti.HolderSection.exists_forall_norm_toSection_le`: the bound on the values of the elements
  of `C^{k,α}(V)`.
-/

public section

open Bundle
open scoped Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [TauCeti.ContinuousFiberNorm F V]

namespace TauCeti.FiniteBundleAtlas

omit [NormedSpace ℝ E] in
/-- **Chart readings and fibre norms are comparable.** For a continuous fibre norm there is a
constant `C` with `‖sᵢ(φᵢ x)‖ ≤ C ‖s x‖` and `‖s x‖ ≤ C ‖sᵢ(φᵢ x)‖` for every section `s` and every
point `x` of the domain of a chart `φᵢ`, where `sᵢ` is the reading of `s` in that chart. -/
theorem exists_norm_coord_chart_le_and_norm_le (A : FiniteBundleAtlas E M F V) :
    ∃ C : ℝ≥0, ∀ (s : ∀ x, V x) (i : Fin A.n), ∀ x ∈ A.dom i,
      ‖A.coord i s (A.chart i x)‖ ≤ C * ‖s x‖ ∧ ‖s x‖ ≤ C * ‖A.coord i s (A.chart i x)‖ := by
  have := A.compactSpace
  choose C C' h using fun i ↦ (A.triv i).exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    isClosed_closure.isCompact (A.closure_dom_subset_baseSet i)
  obtain ⟨D, hD⟩ := Finite.exists_le C
  obtain ⟨D', hD'⟩ := Finite.exists_le C'
  refine ⟨max D D', fun s i x hx ↦ ?_⟩
  have hb := A.dom_subset_baseSet i hx
  have hxi := h i x (subset_closure hx) (A.coord i s (A.chart i x))
  rw [A.coord_chart_eq_continuousLinearMapAt s hx, ← (A.triv i).symmL_apply (R := ℝ) hb,
    (A.triv i).symmL_continuousLinearMapAt hb] at hxi
  rw [A.coord_chart_eq_continuousLinearMapAt s hx]
  exact ⟨hxi.2.trans (by gcongr; exact (hD' i).trans (le_max_right D D')),
    hxi.1.trans (by gcongr; exact (hD i).trans (le_max_left D D'))⟩

end TauCeti.FiniteBundleAtlas

namespace TauCeti.HolderSection

variable {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0}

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
