/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Restricting locally Hölder differentiable maps to a relatively compact open set

A map between real normed spaces that is locally `C^{k,α}` near the closure of a relatively
compact open set restricts to an element of its bounded Hölder space. Compactness gives a single
Hölder constant for the highest derivative and bounds for all the lower derivatives.
-/

public noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} {f : E → F}

/-- In model vector spaces, local Hölder differentiability gives a Hölder estimate on the
ordinary iterated derivative throughout an open ball. -/
theorem ContMDiffHolderAt.exists_holderOnWith_iteratedFDeriv_ball {x : E}
    (h : ContMDiffHolderAt 𝓘(ℝ, E) 𝓘(ℝ, F) k α f x) :
    ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) (ball x r) := by
  obtain ⟨-, r, hr, C, -, -, hC⟩ := contMDiffHolderAt_iff.1 h
  simp only [modelWithCornersSelf_coe, range_id, univ_inter, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, writtenInExtChartAt_model_space] at hC
  exact ⟨r, hr, C, hC.congr fun y hy ↦
    iteratedFDerivWithin_of_isOpen k isOpen_ball hy⟩

namespace CkHolderSpaceOn

variable {Ω : Opens E}

/-- Restrict a locally `C^{k,α}` map near the compact closure of an open set to its bounded
Hölder space. -/
def ofContMDiffHolderOnClosure (hΩ : IsCompact (closure (Ω : Set E)))
    (hf : ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) k α f (closure (Ω : Set E))) :
    CkHolderSpaceOn k α Ω F := by
  have hd (x : E) (hx : x ∈ closure (Ω : Set E)) : ContDiffAt ℝ k f x :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffHolderOn_iff.1 hf x hx).contMDiffAt
  refine ofContDiffOn f (fun x hx ↦ (hd x (subset_closure hx)).contDiffWithinAt) ?_ ?_
  · intro j hj
    obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn (f := _root_.iteratedFDeriv ℝ j f)
      (fun x hx ↦ ((hd x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt)
    exact ⟨C, fun x ↦ hC x (subset_closure x.property)⟩
  · obtain ⟨C, hC⟩ := hΩ.exists_holderOnWith_of_forall_mem_nhds_inter
      (s := (Ω : Set E)) subset_closure (f := _root_.iteratedFDeriv ℝ k f) (α := α) (by
        intro x hx
        obtain ⟨r, hr, L, hL⟩ :=
          (contMDiffHolderOn_iff.1 hf x hx).exists_holderOnWith_iteratedFDeriv_ball
        exact ⟨ball x r, ball_mem_nhds x hr, L, hL.mono inter_subset_left⟩)
    exact ⟨C, (HolderWith.restrict_iff (s := (Ω : Set E))).2 hC⟩

@[simp]
theorem ofContMDiffHolderOnClosure_apply (hΩ : IsCompact (closure (Ω : Set E)))
    (hf : ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) k α f (closure (Ω : Set E))) (x : Ω) :
    ofContMDiffHolderOnClosure hΩ hf x = f x :=
  ofContDiffOn_apply ..

end CkHolderSpaceOn

end TauCeti
