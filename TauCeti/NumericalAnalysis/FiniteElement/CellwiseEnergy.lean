/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.L2Space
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

If a Sobolev function agrees on a closed cell with a function that is `C¹` on the open cell, its
weak gradient there is the classical one
(`TauCeti.SimplicialMesh.gradient_ae_eq_of_value_ae_eq`). So the squared `L²` norm of the weak
gradient of a piecewise polynomial is its broken energy
(`TauCeti.SimplicialMesh.norm_gradient_sq_eq_sum_of_ae_eq_polynomialEvalₗ`).

As a consequence, the energy of a sum of functions `u_j`, of which at most `N` have a nonzero
gradient on each cell, satisfies `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²`
(`TauCeti.SimplicialMesh.norm_gradient_sum_sq_le`). For functions supported in overlapping
subdomains this is the colouring estimate of domain decomposition methods.

If a coefficient matrix field `A` is the constant matrix `D_i` on each open cell `K_i`, the energy
form `a(w, v) = ∫_Ω ⟪A ∇w, ∇v⟫` is the sum over the cells of `∫_{K_i} ⟪D_i ∇w, ∇v⟫`
(`TauCeti.SimplicialMesh.energyFormH1_zero_zero_eq_sum_setIntegral`), and it is then subtractive
in its left argument (`TauCeti.SimplicialMesh.energyFormH1_zero_zero_sub_left`).

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 3.1–3.3.
-/

public section

open Set MeasureTheory
open scoped ENNReal Gradient RealInnerProductSpace Matrix
open TauCeti.PDE

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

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

/-- If a function in `W^{1,p}` of the open mesh domain agrees almost everywhere on a closed cell
with a function `g` that is `C¹` on the open cell, then its weak gradient on the cell is `∇g`. -/
theorem gradient_ae_eq_of_value_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin M.numCells)
    {u : W1p volume M.domainOpens p} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 1 g (M.cell i).cellOpen)
    (hu : W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] g) :
    W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ g := by
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen] at hu ⊢
  have hle := M.cellOpen_le_domainOpens i
  exact (W1p.gradient_restrictL_ae hle u).symm.trans
    (W1p.gradient_ae_eq_of_contDiffOn _ hg ((W1p.value_restrictL_ae hle u).trans hu))

/-- If a function in `W^{1,2}` of the open mesh domain is the polynomial `r i` on each closed cell,
then the squared `L²` norm of its weak gradient is the broken energy of the family `r`. -/
theorem norm_gradient_sq_eq_sum_of_ae_eq_polynomialEvalₗ {u : W1p volume M.domainOpens 2}
    {r : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hu : ∀ i, W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (r i)) :
    ‖W1p.gradient u‖ ^ 2 =
      ∑ i, ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r i)) x‖ ^ 2 := by
  rw [M.norm_gradient_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := M.gradient_ae_eq_of_value_ae_eq i (r i).contDiff_polynomialEvalₗ.contDiffOn (hu i)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen] at h ⊢
  exact Lp.norm_sq_eq_integral_of_ae_eq
    ((W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u).trans h)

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

section ConstantCoefficients

variable {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ}

/-- On a closed cell, the pairing of a constant matrix applied to one weak gradient with another
weak gradient is integrable. -/
private theorem integrable_inner_toEuclideanCLM_gradient (i : Fin M.numCells)
    (B : Matrix (Fin d) (Fin d) ℝ) (w v : W1p volume M.domainOpens 2) :
    Integrable (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (W1p.gradient w x),
      W1p.gradient v x⟫) (volume.restrict (M.cell i).closedInterior) := by
  have hmem (u : W1p volume M.domainOpens 2) :
      MemLp (W1p.gradient u) 2 (volume.restrict ((M.cell i).cellOpen : Set _)) :=
    (Lp.memLp _).ae_eq (W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).comp_memLp' (hmem w)).integrable_inner (hmem v)

/-- **The energy form cell by cell.** If the coefficient field `A` is the constant matrix `D i`
on each open cell `i` of a mesh, then the energy form `∫_Ω ⟪A ∇w, ∇v⟫` on the open mesh domain is
the sum over the cells of `∫_{K_i} ⟪D_i ∇w, ∇v⟫`. In dimension zero, where a mesh may repeat a
cell, both sides vanish. -/
theorem energyFormH1_zero_zero_eq_sum_setIntegral
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) (w v : W1p volume M.domainOpens 2) :
    energyFormH1 A 0 0 w v = ∑ i, ∫ x in (M.cell i).closedInterior,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (W1p.gradient w x), W1p.gradient v x⟫ := by
  rcases eq_zero_or_neZero d with rfl | _
  · -- In dimension zero all inner products vanish.
    have h0 (x y : EuclideanSpace ℝ (Fin 0)) : ⟪x, y⟫ = 0 := by simp [PiLp.inner_apply]
    simp only [energyFormH1_zero_zero_eq_setIntegral_inner, h0, integral_zero,
      Finset.sum_const_zero]
  -- On each closed cell the integrand agrees almost everywhere with that of `D i`.
  have hae (i : Fin M.numCells) :
      (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (W1p.gradient w x), W1p.gradient v x⟫) =ᵐ[
        volume.restrict (M.cell i).closedInterior]
        fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (W1p.gradient w x),
          W1p.gradient v x⟫ := by
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← Affine.Simplex.coe_cellOpen]
    filter_upwards [ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx
    rw [hAD i x hx]
  have hint : Integrable
      (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (W1p.gradient w x), W1p.gradient v x⟫)
      (Measure.sum fun i ↦ volume.restrict (M.cell i).closedInterior) :=
    M.restrict_domain ▸ M.integrableOn_domain_iff.2 fun i ↦
      (M.integrable_inner_toEuclideanCLM_gradient i (D i) w v).congr (hae i).symm
  have hμ := congrArg (fun μ ↦ ∫ x,
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (W1p.gradient w x), W1p.gradient v x⟫ ∂μ)
    (M.restrict_domainOpens.trans M.restrict_domain)
  rw [energyFormH1_zero_zero_eq_setIntegral_inner]
  refine hμ.trans ?_
  rw [integral_sum_measure hint, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hae i)

/-- The energy form of a cellwise constant coefficient field is subtractive in its left
argument. -/
theorem energyFormH1_zero_zero_sub_left
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) (u w v : W1p volume M.domainOpens 2) :
    energyFormH1 A 0 0 (u - w) v = energyFormH1 A 0 0 u v - energyFormH1 A 0 0 w v := by
  simp only [M.energyFormH1_zero_zero_eq_sum_setIntegral hAD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_sub (M.integrable_inner_toEuclideanCLM_gradient i (D i) u v)
    (M.integrable_inner_toEuclideanCLM_gradient i (D i) w v)]
  refine integral_congr_ae ?_
  have hsub := Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
  rw [← map_sub] at hsub
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hsub] with x hx
  rw [hx, Pi.sub_apply, map_sub, inner_sub_left]

end ConstantCoefficients

end SimplicialMesh

end TauCeti
