/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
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

namespace SimplicialMesh

/-- If the gradient of `u ∈ W^{1,p}` of the open mesh domain is bounded on every open cell by `c`
times the second-order seminorm of `w ∈ W^{2,p}` on that cell, then it is bounded on the whole
domain by `c` times the second-order seminorm of `w`. -/
private theorem norm_gradient_le_of_forall_cell (M : SimplicialMesh d) {c : ℝ} (hc : 0 ≤ c)
    (u : W1p volume M.domainOpens p) (w : Wkp volume M.domainOpens p 2)
    (h : ∀ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ≤
      c * Wkp.seminorm 2 2 le_rfl (Wkp.restrictL (M.cellOpen_le_domainOpens i) 2 w)) :
    ‖W1p.gradient u‖ ≤ c * Wkp.seminorm 2 2 le_rfl w := by
  have hbound : eLpNorm (W1p.gradient u) p (volume.restrict M.domainOpens) ≤
      ENNReal.ofReal c *
        eLpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict M.domainOpens) := by
    have hm := M.restrict_domainOpens.trans M.restrict_domain
    -- Rewrite only the measure of each seminorm, keeping the Sobolev representatives fixed.
    simp only [hm]
    refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun i ↦ ?_
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← (M.cell i).coe_cellOpen]
    have hi := h i
    rw [Wkp.seminorm_succ_self_apply, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (W1p.gradient_restrictL_ae _ u),
      eLpNorm_congr_ae (Wkp.iteratedGradient_restrictL_ae _ 1 w),
      ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul] at hi
    have hsub : volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ≤
        volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) :=
      Measure.restrict_mono_set _ (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i))
    exact (ENNReal.toReal_le_toReal
      (((eLpNorm_mono_measure _ hsub).trans_lt (Lp.eLpNorm_lt_top _)).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((eLpNorm_mono_measure _ hsub).trans_lt (Lp.eLpNorm_lt_top _)).ne)).1 hi
  rw [Wkp.seminorm_succ_self_apply, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hbound

end SimplicialMesh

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
  obtain ⟨C, hC, hCM⟩ := exists_globalInterpolation_error_le (d := d) (p := p) σ
    (k := k) (r := 2) (m := 1) hk (by omega) one_le_two (.inl (by exact_mod_cast hdp))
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
    M.norm_gradient_le_of_forall_cell (mul_nonneg hC M.meshSize_nonneg) _ w fun i ↦ ?_⟩
  obtain ⟨e, he, heb⟩ := hCM M hM w f g hf hwf hg hgf i
  -- On each cell, the first-order part of the local interpolation error is the error itself.
  have hle := M.cellOpen_le_domainOpens i
  have hae : ae (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ae (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    ae_mono (Measure.restrict_mono_set _ (SetLike.coe_subset_coe.2 hle))
  have hfirst : W1p.restrictL hle
      ((z : W1p volume M.domainOpens p) - (v : W1p volume M.domainOpens p)) =
      Wkp.firstOrder 1 e := by
    refine W1p.ext_value_ae ?_
    rw [Wkp.value_firstOrder]
    filter_upwards [W1p.value_restrictL_ae hle
        ((z : W1p volume M.domainOpens p) - (v : W1p volume M.domainOpens p)), he,
      hae (W1p.value_sub_ae (z : W1p volume M.domainOpens p) v), hae hwf, hae hv]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, Pi.sub_apply, Pi.sub_apply, h₅, ← h₄, ← hz, Wkp.value_firstOrder]
  rw [hfirst, ← Wkp.seminorm_one_apply 1 one_le_two e]
  refine heb.trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  rw [show 2 - 1 = 1 from rfl, pow_one, Affine.Simplex.cellDiam_def]
  exact mul_le_mul_of_nonneg_left (M.diam_le_meshSize i) hC

end TauCeti
