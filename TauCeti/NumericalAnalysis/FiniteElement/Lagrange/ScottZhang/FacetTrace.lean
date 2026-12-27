/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.TraceEstimate

/-!
# Scott–Zhang interpolation of `W^{1,p}` functions on cells and facets

Let `I` be Scott–Zhang interpolation of positive degree on a mesh of `ℝᵈ` with connected stars
whose cells satisfy `h_K ≤ σ ρ_K`, and let `1 ≤ p < ∞`. This file bounds the error `u - I u` of a
function `u` that is only in `W^{1,p}`, on every cell `K` and on every facet `F` of `K`:

`‖u - I u‖_{Lᵖ(K)} ≤ C h_K ∑_{K' ∩ K ≠ ∅} ‖∇u‖_{Lᵖ(K')}` and
`‖u - I u‖_{Lᵖ(F)} ≤ C h_K^(1 - 1/p) ∑_{K' ∩ K ≠ ∅} ‖∇u‖_{Lᵖ(K')}`.

The weights are those of the diameter of `K` itself, not of the cells of its patch. In this form the
estimates bound residuals of finite element solutions, which consist of a part in the cells and a
part on the facets, by the gradient of the test function; residual a posteriori error estimates
rest on this.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Proposition 1.3.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- **Scott–Zhang interpolation of `W^{1,p}` functions on cells and facets.** Let `1 ≤ p < ∞`,
`0 < k` and `σ` be given. There is `C ≥ 0` such that on every mesh with connected stars whose cells
satisfy `h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals at the global nodes, `u ∈ W^{1,p}`
and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then on every cell `K`
`‖u - v‖_{Lᵖ(K)} ≤ C h_K ∑_{K' ∩ K ≠ ∅} ‖∇u‖_{Lᵖ(K')}`, and on every facet `F` of `K` the trace of
`u - v` from `K` satisfies `‖u - v‖_{Lᵖ(F)} ≤ C h_K ^ (1 - 1/p) ∑_{K' ∩ K ≠ ∅} ‖∇u‖_{Lᵖ(K')}`. -/
theorem exists_norm_value_sub_le_and_norm_facetTrace_sub_le (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) → ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        let G := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖
        ‖W1p.value w‖ ≤ C * (M.cell i).cellDiam * G ∧
          ∀ a, ‖(M.cell i).facetTrace finrank_euclideanSpace_fin hp a w‖ ≤
            C * (M.cell i).cellDiam ^ (1 - (1 / p).toReal) * G := by
  obtain ⟨C₁, hC₁, hcell⟩ := exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow
    (n := n) (k := k) (s := 0) hp hk k.zero_le σ
  obtain ⟨C₂, hC₂, htrace⟩ := exists_norm_facetTrace_le (n := n) hp σ
  refine ⟨C₁ + C₂ * C₁, by positivity, fun M hσ hM L hL u v hv i ↦ ?_⟩
  intro w G
  set h := (M.cell i).cellDiam
  have hpos : 0 < h := (M.cell i).cellDiam_pos
  have _ : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- `W^{1,p}` is by definition the space `Wkp` of order one.
  let u' : Wkp volume M.domainOpens p (0 + 1) := u
  have hu' : Wkp.firstOrder 0 u' = u := Wkp.firstOrder_zero u
  have hE (j : Fin M.numCells) : Wkp.seminorm (0 + 1) (0 + 1) le_rfl
      (Wkp.restrictL (M.cellOpen_le_domainOpens j) (0 + 1) u') =
        ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ := by
    rw [Wkp.seminorm_one_apply, Wkp.firstOrder_zero, Wkp.restrictL_one]
    rfl
  have hw := hcell M hσ hM L hL u' v (by rwa [hu']) i
  simp only [hE, hu', zero_add, pow_one] at hw
  constructor
  · calc ‖W1p.value w‖ ≤ C₁ * h * G := (le_add_of_nonneg_right (by positivity)).trans hw
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · intro a
    calc _ ≤ C₂ * h ^ (-(1 / p).toReal) * (‖W1p.value w‖ + h * ‖W1p.gradient w‖) :=
          htrace (M.cell i) (hσ i) a w
      _ ≤ C₂ * h ^ (-(1 / p).toReal) * (C₁ * h * G) := by gcongr
      _ = C₂ * C₁ * h ^ (1 - (1 / p).toReal) * G := by
          rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hC₁

end TauCeti.SimplicialMesh
