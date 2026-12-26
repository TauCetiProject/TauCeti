/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseNorm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# First-order approximation of `W^{2,p} ∩ W^{1,p}_0` by Lagrange elements

Let `1 ≤ p < ∞` and `d < 2 p`. On shape-regular meshes of a Lipschitz domain, a function
`w ∈ W^{2,p}(Ω)` with zero boundary values is approximated by Lagrange finite element functions `v`
of positive degree with zero boundary values, with the error

`‖∇(w - v)‖_{Lᵖ} ≤ C h |w|_{2,p}`,

where `h` is the mesh size and `C` does not depend on the mesh. The approximant is the nodal
interpolant: `w` has a representative that is continuous up to the boundary and vanishes there, so
the interpolant vanishes at the boundary nodes, hence on the boundary. For `p = 2` the condition
`d < 2 p` means `d ≤ 3`; this is the approximation hypothesis of the Aubin–Nitsche duality argument.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 4.4.20, p. 108.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Corollary 19.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **First-order approximation with zero boundary values.** Let `1 ≤ p < ∞`, `0 < d < 2 p` and
`k ≥ 1`. For every real `σ` there is `C ≥ 0` such that, for every mesh whose cells satisfy
`h_K ≤ σ ρ_K` and whose open domain `Ω` is a Lipschitz domain, every `w ∈ W^{2,p}(Ω)` whose
first-order part is an element `z` of `W^{1,p}_0(Ω)` has a Lagrange finite element function
`v ∈ W^{1,p}_0(Ω)` of degree `k` with `‖∇(z - v)‖_{Lᵖ} ≤ C h |w|_{2,p}`, where `h` is the mesh
size. -/
theorem exists_mem_lagrangeSubmoduleW1p0_norm_gradient_sub_le (hp : p ≠ ∞)
    (hdp : (d : ℝ≥0∞) < 2 * p) (σ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain E →
      ∀ (w : Wkp volume M.domainOpens p 2) (z : W1p0 volume M.domainOpens p),
        Wkp.firstOrder 1 w = z → ∃ v ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens p,
          ‖W1p.gradient ((z : W1p volume M.domainOpens p) - (v : W1p volume M.domainOpens p))‖ ≤
            C * M.meshSize * Wkp.seminorm 2 2 le_rfl w := by
  obtain ⟨C, hC, hCM⟩ := exists_globalInterpolation_norm_value_add_mul_norm_gradient_le (d := d)
    (p := p) σ (s := 1) hk hk (.inl (by exact_mod_cast hdp))
  refine ⟨C, hC, fun M hM E _ _ hΩ w z hz ↦ ?_⟩
  -- The representative of `w` that is continuous up to the boundary and vanishes there.
  obtain ⟨f, hf, hwf, hf0⟩ :=
    Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp
      (by simpa using hdp) hΩ (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain)
      (u := w) (hz ▸ z.property)
  rw [M.closure_domainOpens] at hf
  rw [M.coe_domainOpens, M.frontier_interior_domain] at hf0
  -- Its nodal interpolant vanishes at the boundary nodes, hence on the boundary.
  obtain ⟨g, hg, hgf⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk f
  have hg0 : EqOn g 0 (frontier M.domain) :=
    (M.eqOn_frontier_iff_eqOn_globalNodes hk hg (zero_mem _)).2 fun x hx ↦
      (hgf hx.1).trans (hf0 hx.2)
  obtain ⟨v, hv, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace hp hg hg0
  refine ⟨v, M.mem_lagrangeSubmoduleW1p0_iff.2 (M.mem_lagrangeSubmoduleW1p_iff.2 ⟨g, hg, hv⟩),
    M.norm_gradient_le_mul_seminorm_of_forall_cell le_rfl _ w fun i ↦ ?_⟩
  -- On each cell this is the interpolation estimate in the scaled `W^{1,p}` norm, divided by the
  -- cell diameter.
  have hcell := hCM M w hf hwf ⟨g, hg⟩ hgf i (hM i)
  rw [hz, (M.coe_lagrangeEquivW1p_eq_iff ⟨g, hg⟩ _).2 hv] at hcell
  have hpos := (M.cell i).cellDiam_pos
  have hdiam : (M.cell i).cellDiam ≤ M.meshSize := by
    simpa only [Affine.Simplex.cellDiam_def] using M.diam_le_meshSize i
  refine (le_of_mul_le_mul_left ?_ hpos).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiam hC) (apply_nonneg _ _))
  refine ((le_add_of_nonneg_left (norm_nonneg _)).trans hcell).trans_eq ?_
  ring

end TauCeti
