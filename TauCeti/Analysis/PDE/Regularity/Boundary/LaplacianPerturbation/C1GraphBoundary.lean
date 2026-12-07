/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The Laplacian is `W^{1,q}`-regular on a bounded `C¹` domain

Meyers' perturbation argument
(`TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation`) proves the `W^{1,p}` theory of
`-div (a ∇u) = div F` near `p = 2`, for measurable uniformly elliptic `a`, on every domain `Ω` of
finite measure on which the Laplacian is `W^{1,q}`-regular for some `q > 2`: every `w ∈ H¹₀(Ω)`
solving `-Δw = -div H` with `H ∈ L^q(Ω)` has `‖∇w‖_q ≤ K ‖H‖_q`
(`TauCeti.PDE.LaplacianW1qRegular`). The range of exponents and the constants are explicit in `K`
and the ellipticity ratio. For the solutions of the Dirichlet problem below `2` in the usual weak
sense, the argument also asks that such a `w` have the gradient of an element of `W^{1,q}_0(Ω)`
(`TauCeti.PDE.LaplacianW1q0Regular`).

This file proves that both hypotheses hold on every bounded open set `Ω ⊆ ℝ^{n+1}` with `C¹` graph
boundary (`Set.HasC1GraphBoundary`), for every finite `q > 2`:

* `TauCeti.PDE.exists_laplacianW1qRegular_of_hasC1GraphBoundary`: there is `K` with
  `LaplacianW1qRegular volume Ω q K`. This is the global `W^{1,q}` estimate up to a `C¹` boundary
  (`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`) for
  the identity coefficient field.
* `TauCeti.PDE.exists_laplacianW1q0Regular_of_hasC1GraphBoundary`: there is `K` with
  `LaplacianW1q0Regular volume Ω q K`. A bounded `C¹` domain is a Lipschitz domain, so its
  complement has positive density at its points up to a fixed scale
  (`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`), and on such a
  set an element of `H¹₀(Ω)` whose gradient lies in `L^q(Ω)` lies in `W^{1,q}_0(Ω)`
  (`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`).

So the explicit-constant form of Meyers' Theorem 1 applies on bounded `C¹` domains. Some regularity
of the boundary is needed for the second hypothesis: on the punctured disc it fails (see
`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular`).

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The global `W^{1,q}` estimate for the Laplacian on a bounded `C¹` domain, with the
integrability of the gradient as a conclusion: the case `a = 1` of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`. -/
private theorem exists_memLp_gradient_and_eLpNorm_le_laplacian_of_hasC1GraphBoundary
    {q : ℝ≥0∞} (hq : 2 < q) (hq_top : q ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, ∀ (w : W1p volume Ω 2) (H : E → E), w ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun _ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 w
          (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp H q (volume.restrict Ω) →
      MemLp (W1p.gradient w) q (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient w) q (volume.restrict Ω) ≤ K * eLpNorm H q (volume.restrict Ω) :=
  exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph hq hq_top hΩ hbdry
    aestronglyMeasurable_const (fun _ _ => continuousWithinAt_const)
    (uniformlyEllipticOn_const_one_one _)

/-- **The Laplacian is `W^{1,q}`-regular on a bounded `C¹` domain.** Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`) and let `2 < q < ∞`. There
is a constant `K` such that every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions, with
`H ∈ L^q(Ω; ℝ^{n+1})`, has `‖∇w‖_{L^q(Ω)} ≤ K ‖H‖_{L^q(Ω)}`
(`TauCeti.PDE.LaplacianW1qRegular`). So Meyers' perturbation theorems, such as
`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`, hold on `Ω`. -/
theorem exists_laplacianW1qRegular_of_hasC1GraphBoundary {q : ℝ≥0∞} (hq : 2 < q)
    (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1qRegular volume Ω q K := by
  obtain ⟨K, hK⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_laplacian_of_hasC1GraphBoundary hq hq_top hΩ hbdry
  exact ⟨K, laplacianW1qRegular_iff.2 fun w hw H hwH hH => (hK w H hw hwH hH).2⟩

/-- **The Laplacian is `W^{1,q}_0`-regular on a bounded `C¹` domain.** Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`) and let `2 < q < ∞`. There
is a constant `K` such that every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions,
with `H ∈ L^q(Ω; ℝ^{n+1})`, has `‖∇w‖_{L^q(Ω)} ≤ K ‖H‖_{L^q(Ω)}` and the gradient of an element of
`W^{1,q}_0(Ω)` (`TauCeti.PDE.LaplacianW1q0Regular`). So Meyers' well-posedness below `2` for the
usual weak solutions,
`existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular` in the
`TauCeti.PDE` namespace, holds on `Ω`. -/
theorem exists_laplacianW1q0Regular_of_hasC1GraphBoundary {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1q0Regular volume Ω q K := by
  obtain ⟨K, hK⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_laplacian_of_hasC1GraphBoundary hq hq_top hΩ hbdry
  -- The complement of the Lipschitz domain `Ω` has positive density up to the scale `1`.
  have hLip := hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)
  obtain ⟨θ, hθ, hdens⟩ := hLip.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff
    (μ := volume) hΩ.isCompact_frontier one_pos
  refine ⟨K, laplacianW1q0Regular_iff.2
    ⟨laplacianW1qRegular_iff.2 fun w hw H hwH hH => (hK w H hw hwH hH).2, fun w hw H hwH hH => ?_⟩⟩
  obtain ⟨u, hu0, -, hug⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq_top hΩ hθ
      one_pos hdens hw (hK w H hw hwH hH).1
  exact ⟨⟨u, hu0⟩, hug⟩

end PDE

end TauCeti
