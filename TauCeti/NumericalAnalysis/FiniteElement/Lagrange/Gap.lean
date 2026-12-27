/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Normed.Module.FiniteDimension.BoundedLift
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# The gap from a space of regular functions to the Lagrange space

Let `E` be a finite-dimensional subspace of `W^{1,p}_0(Ω)`, `1 ≤ p < ∞`, whose elements lie in
`W^{s+1,p}(Ω)`, for instance an eigenspace of an elliptic operator with regular eigenfunctions. On
meshes of `Ω` with a shape bound and connected stars, the conforming Lagrange space of degree
`k ≥ s` with zero boundary values approximates the unit sphere of `E` uniformly, to the order `h^s`
in the norm of `W^{1,p}`. In terms of the directed gap this reads `δ(E, V_h) ≤ C h^s`. Error bounds
for Galerkin eigenvalues and eigenvectors are stated with this gap.

The estimate for one function has the seminorm `|w|_{s+1,p}` on the right. On `E` it is bounded by
the norm of `W^{1,p}`, because `E` has finite dimension.

## Main results

* `TauCeti.exists_directedGap_lagrangeSubmoduleW1p0_le`: the bound `δ(E, V_h) ≤ C h^s`.
-/

public section

open Metric MeasureTheory Submodule TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a finite-dimensional space `E` of functions of `W^{1,p}_0(Ω)` that lie in `W^{s+1,p}(Ω)`,
the `W^{s+1,p}` seminorm is bounded by the norm of `W^{1,p}`. -/
private theorem exists_seminorm_le_mul_norm {s : ℕ} {E : Submodule ℝ (W1p0 volume Ω p)}
    [FiniteDimensional ℝ E]
    (hreg : ∀ u ∈ E, ∃ w : Wkp volume Ω p (s + 1), Wkp.firstOrder s w = (u : W1p volume Ω p)) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ E, ∃ w : Wkp volume Ω p (s + 1),
      Wkp.firstOrder s w = (u : W1p volume Ω p) ∧
        Wkp.seminorm (s + 1) (s + 1) le_rfl w ≤ C * ‖u‖ := by
  simp only [← Wkp.firstOrderL_apply] at hreg ⊢
  obtain ⟨C, hC, h⟩ := LinearMap.exists_apply_eq_and_norm_le_of_finiteDimensional
    (V := W1p0 volume Ω p) (Wkp.firstOrderL s).toLinearMap (W1p0 volume Ω p).subtype E hreg
  exact ⟨C, hC, fun u hu ↦ (h u hu).imp fun w hw ↦
    ⟨hw.1, (Wkp.seminorm_le_norm _ _).trans hw.2⟩⟩

/-- **The gap from regular functions to the Lagrange space.** Let `E` be a finite-dimensional
subspace of `W^{1,p}_0(Ω)`, `1 ≤ p < ∞`, in positive dimension, whose elements lie in
`W^{s+1,p}(Ω)`, and let `s ≤ k`. There is one constant `C` such that the directed gap in
`W^{1,p}(Ω)` from `E` to the Lagrange space of degree `k` with zero boundary values is at most
`C h^s`, for every mesh of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell. -/
theorem exists_directedGap_lagrangeSubmoduleW1p0_le [NeZero d] (hp : p ≠ ∞) {k s : ℕ}
    (hsk : s ≤ k) (σ : ℝ) {E : Submodule ℝ (W1p0 volume Ω p)} [FiniteDimensional ℝ E]
    (hreg : ∀ u ∈ E, ∃ w : Wkp volume Ω p (s + 1), Wkp.firstOrder s w = (u : W1p volume Ω p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
        directedGap E (M.lagrangeSubmoduleW1p0 k Ω p) ≤ C * M.meshSize ^ s := by
  -- If `Ω` is not bounded, it has no mesh.
  by_cases hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))
  swap
  · refine ⟨0, le_rfl, fun M hM ↦ (hb ?_).elim⟩
    rw [← hM]
    exact M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 0
  obtain ⟨B, hB, hreg'⟩ := exists_seminorm_le_mul_norm hreg
  obtain ⟨C, hC, happ⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le (d := n + 1) hp k σ
  refine ⟨(2 * R + 1) * (C * B), by positivity, fun M hM hσ hstar ↦ ?_⟩
  have hmesh := M.meshSize_nonneg
  refine directedGap_le (by positivity) fun u hu hu₁ ↦ ?_
  obtain ⟨w, hwu, hw⟩ := hreg' u hu
  obtain ⟨v, hv, huv⟩ := happ M hM hσ hstar s hsk w u hwu
  rw [hu₁, mul_one] at hw
  -- The Poincaré inequality bounds the `W^{1,p}` norm of `u - v` by the norm of its gradient.
  calc infDist u (M.lagrangeSubmoduleW1p0 k Ω p) ≤ ‖u - v‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem hv
    _ ≤ ‖W1p.value (u - v : W1p volume Ω p)‖ + ‖W1p.gradient (u - v : W1p volume Ω p)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ (2 * R + 1) * ‖W1p.gradient (u - v : W1p volume Ω p)‖ := by
        rw [add_one_mul]
        gcongr
        exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball (u - v).property
    _ ≤ (2 * R + 1) * (C * M.meshSize ^ s * B) := by
        gcongr
        exact huv.trans (by gcongr)
    _ = _ := by ring

end TauCeti
