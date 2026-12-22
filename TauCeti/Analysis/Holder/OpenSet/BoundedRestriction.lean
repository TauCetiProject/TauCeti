/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Topology.MetricSpace.Holder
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

namespace CkHolderSpaceOn

variable {Ω : Opens E}

/-- Restrict a locally `C^{k,α}` map near the compact closure of an open set to its bounded
Hölder space. `IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter` supplies the uniform
Hölder estimate, and `CkHolderSpaceOn.ofContDiffOn` bundles the restriction from this estimate
and the derivative bounds. -/
def ofContMDiffHolderOnClosure (hΩ : IsCompact (closure (Ω : Set E)))
    (hf : ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) k α f (closure (Ω : Set E))) :
    CkHolderSpaceOn k α Ω F := by
  have hc := contMDiffOn_iff_contDiffOn.1 hf.contMDiffOn
  refine ofContDiffOn f (hc.mono subset_closure) ?_ ?_
  · intro j hj
    have hcj : ContDiffOn ℝ j f (closure (Ω : Set E)) := hc.of_le (by exact_mod_cast hj)
    obtain ⟨C, hC⟩ := hcj.exists_bound_norm_iteratedFDeriv_of_isCompact_closure Ω.isOpen hΩ
    exact ⟨C, fun x ↦ hC x x.property⟩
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
