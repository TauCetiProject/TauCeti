/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Holder.MeanValue

/-!
# Graph charts of a domain with `C^{2,α}` boundary

A set `Ω` with `C^{2,α}` boundary (`Set.HasC2HolderBoundary`) is, near each frontier point `x`,
the region above the graph of a `C²` function over a hyperplane of the ambient space. The global
Schauder theory for divergence-form equations
(`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_graph` and its quasilinear form
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq`) takes its
boundary instead in coordinates: an affine isometry `e` onto `ℝ × ℝⁿ` sending `x` to `0`, and a
function `γ` on `ℝⁿ` with `γ 0 = 0`, `C¹` with `β`-Hölder derivative on the whole of `ℝⁿ`, such that
on a cylinder around `0` the image of `Ω` is the region `{(t, y) | γ y < t}` above its graph.

This file supplies these charts for every `β ≤ 1`
(`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`). The coordinates are those of the graph
patch (`TauCeti.exists_chart_of_ball_inter_eq_of_differentiable`), and the graph is the given `C²`
function read along the hyperplane, whose derivative is bounded and Lipschitz, hence `β`-Hölder
(`TauCeti.holderWith_of_norm_le_of_norm_fderiv_le`). The exponent of the boundary plays no role:
the bound on the second derivative is what is used.
-/

public section

open Metric Module TauCeti
open scoped InnerProductSpace NNReal

namespace Set

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Graph charts of a domain with `C^{2,α}` boundary.** Let `F` be a real inner product space of
dimension `n + 1` and let `Ω ⊆ F` have `C^{2,α}` boundary. For every `β ≤ 1` and every frontier
point `x` there are an affine isometry `e : F ≃ ℝ × ℝⁿ` with `e x = 0`, a function `γ` on `ℝⁿ` with
`γ 0 = 0` which is `C¹` with `β`-Hölder derivative, and a cylinder of half-height `h₀ > 0` and
radius `r₀ > 0` around `0` on which `e` maps `Ω` onto the region above the graph of `γ`. These are
the boundary charts of the global Schauder estimates for divergence-form equations. -/
theorem HasC2HolderBoundary.exists_chart_of_mem_frontier {n : ℕ} (hF : finrank ℝ F = n + 1)
    {Ω : Set F} {α β : ℝ≥0} (h : Ω.HasC2HolderBoundary α) (hβ : β ≤ 1) {x : F}
    (hx : x ∈ frontier Ω) :
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (γ : EuclideanSpace ℝ (Fin n) → ℝ) (h₀ r₀ : ℝ) (K : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧
        γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧ HolderWith K β (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst) := by
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG1, hG2, -, hr, hpatch⟩ := hasC2HolderBoundary_iff.1 h x hx
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγL : LipschitzWith G γ := lipschitzWith_of_nnNorm_fderiv_le hγd fun y => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hG1 y
  have hball : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
    rw [inter_comm, hpatch, inter_comm]
  obtain ⟨e, L, hex, hx0, hTL, hφ, hmem⟩ :=
    exists_chart_of_ball_inter_eq_of_differentiable hF hx hν hγd hγL hγν hr hball
  -- `Dγ` is bounded by `G` and `G`-Lipschitz, hence `β`-Hölder.
  have hDγ : HolderWith (G + 2 * G) β (fderiv ℝ γ) :=
    holderWith_of_norm_le_of_norm_fderiv_le hβ
      ((hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
      (fun y => by exact_mod_cast hG1 y) (fun y => by exact_mod_cast hG2 y)
  have hH : HolderWith (‖(ContinuousLinearMap.compL ℝ _ F ℝ).flip L‖₊ * (G + 2 * G)) β
      (fderiv ℝ fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) := by
    rw [show fderiv ℝ (fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) =
        (fun M : F →L[ℝ] ℝ => M.comp L) ∘ (fderiv ℝ γ ∘ fun w => x + L w) from
      funext fun w => (hφ w).fderiv]
    exact ((ContinuousLinearMap.compL ℝ _ F ℝ).flip L).lipschitzWith.comp_holderWith
      (by simpa using hDγ.comp (holderWith_one.2 hTL))
  exact ⟨e, fun w => γ (x + L w) - ⟪x, ν⟫_ℝ, r / 2, r / 2, _, hex, half_pos hr, half_pos hr,
    by simp [hx0], ((hγ.of_le (by norm_num)).comp (contDiff_const.add L.contDiff)).sub
      contDiff_const, hH, hmem⟩

end Set
