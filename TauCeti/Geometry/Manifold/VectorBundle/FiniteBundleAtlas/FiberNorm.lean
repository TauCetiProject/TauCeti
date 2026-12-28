/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Fibre norms and the readings of a finite bundle atlas

Let `V → M` be a real vector bundle with finite-dimensional model fibre `F` and a continuous fibre
norm, and let `A` be a finite bundle atlas of `V`. The closures of the chart domains of `A` are
compact subsets of the base sets of its trivializations, over which the fibre norms are uniformly
comparable to the norm of `F`. So for every section `u` of `V`, a bound on the fibre norms of `u`
gives a bound on its readings in the charts of `A`, and conversely, with one constant for all
sections (`TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_le_and_norm_le`).
-/

public section

open Bundle
open scoped NNReal

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [NormedAddCommGroup E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]

/-- **The fibre norms and the readings of a section bound each other.** -/
theorem exists_forall_norm_coord_le_and_norm_le (A : FiniteBundleAtlas E M F V) :
    ∃ C : ℝ≥0, (∀ (u : ∀ x, V x) (B : ℝ), (∀ x, ‖u x‖ ≤ B) →
        ∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ C * B) ∧
      ∀ (u : ∀ x, V x) (B : ℝ), (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
        ∀ x, ‖u x‖ ≤ C * B := by
  choose C₁ C₂ h using fun i ↦ (A.triv i).exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₁', hC₁⟩ := Finite.exists_le C₁
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  -- The value of a section is read back from its reading by the inverse trivialization.
  have hu (u : ∀ x, V x) {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
      (A.triv i).symm x (A.coord i u (A.chart i x)) = u x := by
    have hb := A.dom_subset_baseSet i hx
    rw [← (A.triv i).symmL_apply (R := ℝ) hb, A.symmL_coord_chart (A.dom_subset_chart_source i hx)
      hb u]
  refine ⟨max C₁' C₂', fun u B hB i y hy ↦ ?_, fun u B hB x ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    have h2 := (h i x (subset_closure hx) (A.coord i u (A.chart i x))).2
    rw [hu u hx] at h2
    refine h2.trans (mul_le_mul ?_ (hB x) (norm_nonneg _) (by positivity))
    exact_mod_cast (hC₂ i).trans (le_max_right _ _)
  · obtain ⟨i, hx⟩ := A.exists_mem_dom x
    have h1 := (h i x (subset_closure hx) (A.coord i u (A.chart i x))).1
    rw [hu u hx] at h1
    refine h1.trans (mul_le_mul ?_ (hB i _ (A.mem_image.2 ⟨x, hx, rfl⟩)) (norm_nonneg _)
      (by positivity))
    exact_mod_cast (hC₁ i).trans (le_max_left _ _)

end TauCeti.FiniteBundleAtlas
