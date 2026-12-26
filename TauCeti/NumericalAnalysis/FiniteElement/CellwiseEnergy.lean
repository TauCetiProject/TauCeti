/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cellwise sums of energies on a simplicial mesh

On a simplicial mesh of positive dimension, the squared `L²` norm of a function on the open mesh
domain is the sum of the squared `L²` norms of its restrictions to the open cells. This file proves
this for a family of local representatives (`TauCeti.SimplicialMesh.norm_sq_eq_sum_of_ae_eq`) and
for the value and the weak gradient of a function in `W^{1,2}`
(`TauCeti.SimplicialMesh.norm_value_sq_eq_sum`, `TauCeti.SimplicialMesh.norm_gradient_sq_eq_sum`).
In dimension zero a mesh may repeat a cell, and the first two identities fail. The identity for the
gradient holds in every dimension, because in dimension zero all gradients are zero.

The same decomposition for the `p`-th power of an `Lᵖ` seminorm is
`TauCeti.SimplicialMesh.eLpNorm_rpow_toReal_restrict_domain_eq_sum`.

As a consequence, the energy of a sum of functions `u_j`, of which at most `N` have a nonzero
gradient on each cell, satisfies `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²`
(`TauCeti.SimplicialMesh.norm_gradient_sum_sq_le`). For functions supported in overlapping
subdomains this is the colouring estimate of domain decomposition methods.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 3.1–3.3.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- On a mesh of positive dimension, the `p`-th power of the `Lᵖ` seminorm of a function on the mesh
region is the sum of those on the closed cells, for `0 < p < ∞`. -/
theorem eLpNorm_rpow_toReal_restrict_domain_eq_sum [NeZero d] {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : EuclideanSpace ℝ (Fin d) → F) :
    eLpNorm f p (volume.restrict M.domain) ^ p.toReal =
      ∑ i, eLpNorm f p (volume.restrict (M.cell i).closedInterior) ^ p.toReal := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  by_cases hf : AEStronglyMeasurable f (volume.restrict M.domain)
  · simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hf,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
        (hf.mono_measure (Measure.restrict_mono (M.closedInterior_subset_domain _) le_rfl)),
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one,
      M.lintegral_domain_eq_sum]
  · -- If `f` is not measurable on the region, then it is not measurable on some cell.
    obtain ⟨i, hi⟩ : ∃ i, ¬AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior) := by
      by_contra! h
      exact hf (by rw [M.restrict_domain]; exact aestronglyMeasurable_sum_measure_iff.2 h)
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos hr, eq_comm,
      ENNReal.sum_eq_top]
    exact ⟨i, Finset.mem_univ i, by
      rw [eLpNorm_of_not_aestronglyMeasurable hi, ENNReal.top_rpow_of_pos hr]⟩

/-- On a mesh of positive dimension, the squared norm of an `L²` function on the open mesh domain
is the sum of the squared norms of any `L²` functions on the open cells that agree with it almost
everywhere there. In dimension zero this fails, because a mesh may repeat a cell. -/
theorem norm_sq_eq_sum_of_ae_eq [NeZero d] {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (g : ∀ i, Lp F 2 (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f) :
    ‖f‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  have hμ := M.restrict_domainOpens.trans M.restrict_domain
  have hi := (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  simp only [hμ] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((hg i).symm.fun_comp fun y ↦ ‖y‖ ^ 2)

/-- On a mesh of positive dimension, the squared `L²` norm of the value of a function in
`W^{1,2}` of the open mesh domain is the sum of those of its restrictions to the open cells. -/
theorem norm_value_sq_eq_sum [NeZero d] (u : W1p volume M.domainOpens 2) :
    ‖W1p.value u‖ ^ 2 = ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 :=
  M.norm_sq_eq_sum_of_ae_eq _ _ fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u

/-- The squared `L²` norm of the weak gradient of a function in `W^{1,2}` of the open mesh domain
is the sum of those of its restrictions to the open cells. -/
theorem norm_gradient_sq_eq_sum (u : W1p volume M.domainOpens 2) :
    ‖W1p.gradient u‖ ^ 2 =
      ∑ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 := by
  rcases eq_zero_or_neZero d with rfl | _
  · -- In dimension zero every gradient is zero.
    have h0 {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0))} (w : W1p volume Ω 2) :
        W1p.gradient w = 0 := Lp.ext (ae_of_all _ fun _ ↦ Subsingleton.elim _ _)
    simp [h0]
  · exact M.norm_sq_eq_sum_of_ae_eq _ _
      fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u

/-- **Energy of a sum of locally supported functions.** Let `u_j ∈ W^{1,2}` of the open mesh
domain have zero weak gradient on the cells outside `S j`, where every cell belongs to at most `N`
of the sets `S j`. Then `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²`. -/
theorem norm_gradient_sum_sq_le {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) {u : ι → W1p volume M.domainOpens 2}
    (hu : ∀ j, ∀ i ∉ S j,
      W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u j)) = 0) :
    ‖W1p.gradient (∑ j, u j)‖ ^ 2 ≤ N * ∑ j, ‖W1p.gradient (u j)‖ ^ 2 := by
  classical
  simp only [M.norm_gradient_sq_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set g : ι → _ := fun j ↦ W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u j))
  have h0 (j : ι) (hj : j ∉ Finset.univ.filter fun j ↦ i ∈ S j) : g j = 0 :=
    hu j i (by simpa using hj)
  have hcard : ((Finset.univ.filter fun j ↦ i ∈ S j).card : ℝ) ≤ N := by
    exact_mod_cast (ncard_coe_finset _).symm.trans_le (by simpa using hN i)
  calc ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (∑ j, u j))‖ ^ 2
      = ‖∑ j with i ∈ S j, g j‖ ^ 2 := by
        rw [map_sum, map_sum, Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h0 j hj]
    _ ≤ (∑ j with i ∈ S j, ‖g j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ (Finset.univ.filter fun j ↦ i ∈ S j).card * ∑ j with i ∈ S j, ‖g j‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ j, ‖g j‖ ^ 2 := by
        gcongr
        exact Finset.subset_univ _

end SimplicialMesh

end TauCeti
