/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing local solutions of linear equations over smooth functions

A linear map out of a finite free module over smooth functions has a global solution
for a given right hand side if each point admits a solution after multiplying that
right hand side by a function equal to one near the point. A smooth partition of
unity glues the local coefficient vectors because each solution set is convex.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace ContMDiffMap

variable {E H X M N ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

local notation "R" => C^∞⟮I, X; ℝ⟯

variable [AddCommGroup M] [Module C^∞⟮I, X; ℝ⟯ M] [AddCommGroup N] [Module C^∞⟮I, X; ℝ⟯ N]
  (b : Module.Basis ι C^∞⟮I, X; ℝ⟯ M) (c : Module.Basis κ C^∞⟮I, X; ℝ⟯ N)
  (T : M →ₗ[C^∞⟮I, X; ℝ⟯] N)

private theorem coord_sum_apply [Fintype ι] (a : ι → R) (j : κ) (y : X) :
    c.coord j (T (∑ i, a i • b i)) y = ∑ i, a i y * c.coord j (T (b i)) y := by
  simp only [map_sum, map_smul, smul_eq_mul, coe_sum, Finset.sum_apply, coe_mul, Pi.mul_apply]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

include b c in
/-- A right hand side in the image after multiplication by functions that are
locally one around each point is already in the image. -/
theorem mem_range_of_locally_one_smul_mem_range [Finite ι] (z : N)
    (h : ∀ x : X, ∃ σ : R, (∀ᶠ y in 𝓝 x, σ y = 1) ∧ σ • z ∈ LinearMap.range T) :
    z ∈ LinearMap.range T := by
  let _ := Fintype.ofFinite ι
  let t (y : X) := {u : ι → ℝ | ∀ j, ∑ i, u i * c.coord j (T (b i)) y = c.coord j z y}
  have hc : ∀ y, Convex ℝ (t y) := by
    intro y u hu v hv a d _ _ had j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu j, hv j, ← add_mul, had, one_mul]
  have hl : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ g : X → (ι → ℝ),
      ContMDiffOn I 𝓘(ℝ, ι → ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    obtain ⟨σ, hσ, w, hw⟩ := h x
    refine ⟨{y | σ y = 1}, hσ, fun y i ↦ b.repr w i y, ?_, ?_⟩
    · exact (contMDiff_pi_module_iff.mpr fun i ↦ (b.repr w i).contMDiff).contMDiffOn
    · intro y hy j
      rw [← coord_sum_apply b c T (fun i ↦ b.repr w i) j y, b.sum_repr, hw, map_smul,
        smul_eq_mul, coe_mul, Pi.mul_apply, show σ y = 1 from hy, one_mul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local I hc hl
  let a : ι → R := fun i ↦ ⟨fun y ↦ g y i, contMDiff_pi_module_iff.mp g.contMDiff i⟩
  refine ⟨∑ i, a i • b i, c.ext_elem fun j ↦ ?_⟩
  apply ContMDiffMap.ext
  intro y
  exact (coord_sum_apply b c T a j y).trans (hg y j)

end ContMDiffMap
