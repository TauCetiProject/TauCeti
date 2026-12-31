/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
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
* `TauCeti.SmoothTwoForm.Compatible.eq_of_complexLaplacian_eq_of_formPowIntegral_eq`:
  the complex Laplacian is injective at a fixed integral against a reference top power
  of nonzero volume.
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

variable {κ₀ : SmoothTwoForm 𝓘(ℝ, E) X} {v : X → ℝ}

/-- On a compact connected Hermitian manifold, two twice continuously differentiable functions
with the same complex Laplacian and the same integral against a fixed reference top power of
nonzero volume coincide. -/
theorem eq_of_complexLaplacian_eq_of_formPowIntegral_eq (hκ : κ.Compatible J)
    (hκ₀vol : formPowIntegral κ₀ 1 ≠ 0) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (hΔ : ∀ x, complexLaplacian E κ u x =
      complexLaplacian E κ v x) (hmean : formPowIntegral κ₀ u = formPowIntegral κ₀ v) : u = v := by
  obtain ⟨c, hc⟩ := hκ.exists_eq_const_of_complexLaplacian_eq_zero (u := u - v) (hu.sub hv)
    fun x ↦ by rw [hκ.complexLaplacian_sub (hu x) (hv x), hΔ x, sub_self]
  have hi := formPowIntegral_sub κ₀ hu.continuous hv.continuous
  rw [hmean, sub_self] at hi
  have hconst : formPowIntegral κ₀ (u - v) = 0 := hi
  rw [hc] at hconst
  have hc₀ := (div_formPowIntegral_const κ₀ hκ₀vol c).symm
  rw [hconst, zero_div] at hc₀
  exact sub_eq_zero.mp (funext fun x ↦ (congrFun hc x).trans hc₀)

end SmoothTwoForm.Compatible

end TauCeti
