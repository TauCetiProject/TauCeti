/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
import TauCeti.Geometry.Manifold.Complex.HessianEquation.Uniqueness
import Mathlib.Topology.Separation.Connected

/-!
# The kernel of the complex Laplacian

Let `κ` be a Hermitian metric on a complex manifold `X`, given by its fundamental form, and let
`Δ_κ u = tr_κ(i ∂∂bar u)` be its complex Laplacian (`TauCeti.complexLaplacian`).

On a compact connected `X` the kernel of `Δ_κ` is the constants. This holds for every Hermitian
metric, closed or not: if `Δ_κ u = 0`, then `u` and `0` are both admissible solutions of
`Σ_j λ_j(κ + i ∂∂bar u) = n`, and the strong maximum principle makes such solutions differ by a
constant.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.exists_eq_const_of_complexLaplacian_eq_zero`: a `C²` function
  with zero complex Laplacian is constant.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_eq_zero_iff_exists_eq_const`: the kernel of
  `Δ_κ` on a compact connected manifold is the constants.
-/

public section

open Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {u : X → ℝ}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E X

namespace SmoothTwoForm.Compatible

/-- **A function with zero complex Laplacian is constant**, on a compact connected complex manifold
with any Hermitian metric `κ`, closed or not. -/
theorem exists_eq_const_of_complexLaplacian_eq_zero
    (hκ : κ.Compatible J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (h : ∀ x, complexLaplacian E κ u x = 0) : ∃ a : ℝ, u = fun _ ↦ a := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : DiscreteTopology X := ChartedSpace.discreteTopology E X
    have : Subsingleton X := PreconnectedSpace.trivial_of_discrete
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
    · exact ⟨u x₀, funext fun x ↦ congrArg u (Subsingleton.elim x x₀)⟩
  have hn : 0 < finrank ℂ E := finrank_pos
  have : Nonempty (Fin (finrank ℂ E)) := ⟨⟨0, hn⟩⟩
  have hsum {w : X → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w)
      (h : ∀ x, complexLaplacian E κ w x = 0) (x : X) :
      ∑ i, relEigenvalueFunction E κ κ.val w x i = finrank ℂ E := by
    have hs := hκ.relEigenvalueFunction_add_smul_self (α := 0) (x := x) (fun _ _ ↦ by simp)
      (hw x) 1
    rw [zero_add, one_smul] at hs
    have h0 := h x
    rw [complexLaplacian_def] at h0
    simp [hs, Finset.sum_add_distrib, h0]
  have hadm {w : X → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w)
      (h : ∀ x, complexLaplacian E κ w x = 0) :
      IsAdmissiblePotential κ κ.val {μ | 0 < ∑ i, μ i} w :=
    ⟨hw, fun x ↦ by rw [Set.mem_ofPred_eq, hsum hw h x]; exact_mod_cast hn⟩
  have h0 (x : X) : complexLaplacian E κ (fun _ ↦ (0 : ℝ)) x = 0 := complexLaplacian_const κ 0 x
  obtain ⟨a, ha⟩ := (hadm contMDiff_const h0).exists_sub_eq_const (hadm hu h)
    (fun x ↦ (hsum hu h x).trans (hsum contMDiff_const h0 x).symm) isAdmissiblePair_sum
    (convex_halfSpace_gt (by constructor <;> simp [Finset.sum_add_distrib, Finset.mul_sum]) 0) hκ
    (κ.isSmoothForm.of_le (by simp)) fun x ↦ hκ.invariant.apply_I_smul_I_smul x
  exact ⟨a, funext fun x ↦ by simpa using congrFun ha x⟩

/-- **The kernel of the complex Laplacian is the constants**, on a compact connected complex
manifold with any Hermitian metric `κ`, closed or not. -/
theorem complexLaplacian_eq_zero_iff_exists_eq_const
    (hκ : κ.Compatible J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    (∀ x, complexLaplacian E κ u x = 0) ↔ ∃ a : ℝ, u = fun _ ↦ a :=
  ⟨hκ.exists_eq_const_of_complexLaplacian_eq_zero hu, by
    rintro ⟨a, rfl⟩ x
    exact complexLaplacian_const κ a x⟩

end SmoothTwoForm.Compatible

end TauCeti
