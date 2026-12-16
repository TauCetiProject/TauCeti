/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint

/-!
# Nondegeneracy of a return branch

A closed return gives a fixed point of the transition map.
* `TauCeti.isNondegenerateFixedPt_flowTransition_iff` characterizes nondegeneracy of this fixed
  point by the absence of eigenvalue one in the return derivative.
* `TauCeti.transverse_of_not_hasEigenvalue_returnDerivative` shows that at a nonstationary
  return this condition also makes the level function transverse.

These criteria work on Banach manifolds and apply to each field in a family before
constructing the continuation of the closed orbit.
-/

public section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T₀ : ℝ} {p : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
include hv

variable (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
include hP hp

/-- **Nondegenerate return branches.** If `p` returns to itself at time `T₀`, the transition for
any level function has a nondegenerate fixed point at `p` exactly when `1` is not an eigenvalue
of its derivative. -/
theorem isNondegenerateFixedPt_flowTransition_iff [CompleteSpace E] :
    IsNondegenerateFixedPt I (flowTransition v g T₀ p) p ↔
      ¬(returnDerivative v g T₀ p).HasEigenvalue 1 := by
  have hfix : IsFixedPt (flowTransition v g T₀ p) p := by
    rw [IsFixedPt, flowTransition_self, hp]
  have hdiff : MDifferentiableAt I I (flowTransition v g T₀ p) p :=
    mdifferentiableAt_flowTransition hv hP
  rw [isNondegenerateFixedPt_iff]
  constructor
  · rintro ⟨-, -, h⟩ h1
    obtain ⟨w, hw⟩ := h1.exists_hasEigenvector
    have hw1 := hw.apply_eq_smul
    rw [one_smul, returnDerivative_apply] at hw1
    exact hw.2 (h w hw1)
  · refine fun h1 ↦ ⟨hfix, hdiff, fun w hw ↦ by_contra fun hw0 ↦ h1 ?_⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hw0⟩
    rw [one_smul, returnDerivative_apply]
    exact hw

/-- At a nonstationary return, absence of the eigenvalue one forces a transverse hit.
In the constant-time case the return derivative fixes the nonzero velocity. -/
theorem transverse_of_not_hasEigenvalue_returnDerivative [CompleteSpace E] (hvp : v p ≠ 0)
    (hnd : ¬(returnDerivative v g T₀ p).HasEigenvalue 1) :
    ContMDiffAt I 𝓘(ℝ) 1 g p ∧ mvfderiv I g p (v p) ≠ 0 := by
  rcases flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T₀) (p := p) with
    ht | ⟨-, -, hg⟩
  · have he : flowTransition v g T₀ p = flowOf v T₀ := by
      ext z
      rw [flowTransition_apply, ht]
    refine False.elim (hnd (Module.End.hasEigenvalue_of_hasEigenvector (x := v p)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hvp⟩))
    rw [returnDerivative_apply, he, one_smul]
    exact (mfderiv_flowOf_apply_self hv hP).trans (congrArg v hp)
  rwa [hp] at hg

end TauCeti
