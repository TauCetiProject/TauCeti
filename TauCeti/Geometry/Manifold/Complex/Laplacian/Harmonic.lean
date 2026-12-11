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
# Harmonic functions for a Hermitian metric

On a compact preconnected complex manifold, the kernel of the scalar complex Laplacian consists
of the constants. This follows from the strong maximum principle through
`TauCeti.IsAdmissiblePotential.exists_sub_eq_const`, applied to the sum of the eigenvalues of
the metric perturbed by the complex Hessian.
-/

public section

open Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M] {κ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The only scalar harmonic functions on a preconnected compact Hermitian manifold are the
constants. -/
theorem complexLaplacian_eq_zero_iff_exists_eq_const
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E M))
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    (∀ x, complexLaplacian E κ u x = 0) ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  refine ⟨fun hΔ ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, funext isEmptyElim⟩
    by_cases hn : finrank ℂ E = 0
    · let _ : Subsingleton E := finrank_zero_iff.mp hn
      let _ : DiscreteTopology M := ChartedSpace.discreteTopology E M
      have _ : Subsingleton M := PreconnectedSpace.trivial_of_discrete
      obtain ⟨x⟩ := hM
      exact ⟨u x, funext fun y ↦ congrArg u (Subsingleton.elim y x)⟩
    have hn' : 0 < finrank ℂ E := Nat.pos_of_ne_zero hn
    let _ : Nonempty (Fin (finrank ℂ E)) := ⟨⟨0, hn'⟩⟩
    let Γ : Set (Fin (finrank ℂ E) → ℝ) := {μ | 0 < ∑ i, μ i}
    let trace : (Fin (finrank ℂ E) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hΓ_eq : Γ = trace ⁻¹' Set.Ioi 0 := by
      ext μ
      simp [Γ, trace]
    have hΓ : Convex ℝ Γ := hΓ_eq ▸ (convex_Ioi (0 : ℝ)).linear_preimage trace
    have h₀ (x : M) : ∑ i, relEigenvalueFunction E κ κ.val 0 x i = (finrank ℂ E : ℝ) := by
      rw [hκ.relEigenvalueFunction_self]
      simp
    have htrace (x : M) : ∑ i, relEigenvalueFunction E κ κ.val u x i = (finrank ℂ E : ℝ) := by
      have hs := hκ.relEigenvalueFunction_add_smul_self (α := 0) (fun _ _ ↦ by simp)
        (hu.contMDiffAt (x := x)) 1
      simp only [one_smul, zero_add] at hs
      rw [hs]
      simp [Finset.sum_add_distrib, ← complexLaplacian_def, hΔ]
    have hpos : (0 : ℝ) < finrank ℂ E := Nat.cast_pos.mpr hn'
    have hadm₀ : IsAdmissiblePotential κ κ.val Γ 0 :=
      ⟨contMDiff_const, fun x ↦ by simpa only [Γ, Set.mem_ofPred_eq, h₀] using hpos⟩
    have hadm : IsAdmissiblePotential κ κ.val Γ u :=
      ⟨hu, fun x ↦ by simpa only [Γ, Set.mem_ofPred_eq, htrace] using hpos⟩
    obtain ⟨c, hc⟩ := hadm₀.exists_sub_eq_const hadm (fun x ↦ (htrace x).trans (h₀ x).symm)
      isAdmissiblePair_sum hΓ hκ (κ.isSmoothForm.of_le (by simp)) hκ.invariant.apply_I_smul_I_smul
    exact ⟨c, by simpa only [sub_zero] using hc⟩
  · rintro ⟨c, rfl⟩ x
    exact complexLaplacian_const κ c x

end TauCeti.SmoothTwoForm.Compatible
